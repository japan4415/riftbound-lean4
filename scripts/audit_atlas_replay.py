"""Inspect a local RiftAtlas replay or extract observations at aligned checkpoints."""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import permutations
import json
import re
from pathlib import Path


CARD_CODE = re.compile(r"[A-Za-z][A-Za-z0-9]{1,7}-[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*")
DECK_LIST_FIELDS = ("deck", "submittedDeck", "registeredDeck")
OPENING_ZONES = {"hand": "hand", "mainDeck": "deck", "runeDeck": "runeDeck"}
PUBLIC_ZONES = ("base", "trash")
ATLAS_BATTLEFIELD_ZONES = ("battlefieldA", "battlefieldB", "battlefieldC")
TIMELINE_ACTIONS = {"rewind_last_action": "rewind", "forward_last_rewind": "forward"}
LOGICAL_CARDS = Path(__file__).resolve().parents[1] / "data/cards/logical.json"


class ReplayGraph:
    """Read plain version-1 frames or resolve graph-packed frames one node at a time."""

    def __init__(self, raw: object):
        if not isinstance(raw, dict) or raw.get("format") != "riftatlas-replay":
            raise ValueError("expected a RiftAtlas replay JSON")
        self.version = raw.get("version")
        if (type(self.version) is int and self.version == 1 and "replay" in raw
                and not {"nodes", "root"} & raw.keys()):
            replay = raw.get("replay")
            if not isinstance(replay, dict):
                raise ValueError("the version-1 replay must contain a replay object")
            self.nodes = None
            self.root = replay
            return
        self.nodes = raw.get("nodes")
        root = raw.get("root")
        if not isinstance(self.nodes, list) or not isinstance(root, dict) or set(root) != {"r"}:
            raise ValueError("expected nodes and root or a plain version-1 replay")
        self.root = self.object(root)
        if self.root is None:
            raise ValueError("the replay root must be an object")

    def resolve(self, value: object) -> object:
        if self.nodes is None or not isinstance(value, dict) or set(value) != {"r"}:
            return value
        index = value["r"]
        if type(index) is not int or not 0 <= index < len(self.nodes):
            raise ValueError("an inspected field has an invalid replay node reference")
        node = self.nodes[index]
        if not isinstance(node, list) or len(node) != 2 or not isinstance(node[1], list):
            raise ValueError(f"invalid replay node {index}")
        tag, contents = node
        if tag == "a":
            return contents
        if tag == "o":
            fields = {}
            for pair in contents:
                if not isinstance(pair, list) or len(pair) != 2 or not isinstance(pair[0], str):
                    raise ValueError(f"invalid field in replay node {index}")
                key, field = pair
                if key in fields:
                    raise ValueError(f"duplicate field in replay node {index}")
                fields[key] = field
            return fields
        raise ValueError(f"invalid replay node type at {index}")

    def object(self, value: object) -> dict | None:
        result = self.resolve(value)
        return result if isinstance(result, dict) else None

    def array(self, value: object) -> list | None:
        result = self.resolve(value)
        return result if isinstance(result, list) else None

    def frames(self) -> list:
        frames = self.array(self.root.get("frames"))
        if not frames:
            raise ValueError("the replay has no source frames")
        return frames


class TimelineKeys:
    """Compare JSON values by their contents, even if a packed snapshot uses different node references."""

    def __init__(self, graph: ReplayGraph):
        self.graph = graph
        self.values: dict[tuple, int] = {}
        self.nodes: dict[int, int] = {}
        self.visit: set[int] = set()

    def key(self, value: object) -> int:
        if self.graph.nodes is not None and isinstance(value, dict) and set(value) == {"r"}:
            index = value["r"]
            resolved = self.graph.resolve(value)
            if index in self.visit:
                raise ValueError("a timeline snapshot contains a cyclic replay reference")
            if index not in self.nodes:
                self.visit.add(index)
                self.nodes[index] = self.key(resolved)
                self.visit.remove(index)
            return self.nodes[index]
        if isinstance(value, dict):
            shape = ("object", tuple((name, self.key(field)) for name, field in sorted(value.items())))
        elif isinstance(value, list):
            shape = ("array", tuple(self.key(field) for field in value))
        else:
            shape = ("value", json.dumps(value))
        return self.values.setdefault(shape, len(self.values))

    def snapshot(self, state: dict) -> tuple[int, tuple[int, ...]]:
        board = self.key({name: value for name, value in state.items() if name not in ("log", "updatedAt")})
        logs = tuple(self.key(ref) for ref in self.graph.array(state.get("log")) or []
                     if (self.graph.object(ref) or {}).get("actionKind") not in ("rewind", "forward"))
        return board, logs


def matches_restored_snapshot(earlier: tuple[int, tuple[int, ...]], restored: tuple[int, tuple[int, ...]]) -> bool:
    first, second = earlier[1], restored[1]
    length = min(len(first), len(second))
    return earlier[0] == restored[0] and first[:length] == second[:length]


def audit_timeline(graph: ReplayGraph) -> dict:
    frames = graph.frames()
    keys = TimelineKeys(graph)
    snapshots, active, ordinary, pending_forward, transitions = [], [], [], [], []
    unresolved = None
    for index, ref in enumerate(frames):
        frame = graph.object(ref) or {}
        action = frame.get("actionType")
        operation = TIMELINE_ACTIONS.get(action) if isinstance(action, str) else None
        snapshots.append(keys.snapshot(frame_state(graph, frames, index)))
        if operation is None:
            active.append(index)
            ordinary.append(index)
            pending_forward.clear()
            continue

        previous = active[-1] if active else None
        if operation == "rewind":
            candidates = [step for step in active[:-1] if matches_restored_snapshot(snapshots[step], snapshots[index])]
            if len(candidates) != 1:
                unresolved = {"sourceFrame": index, "operation": operation, "candidates": candidates}
                break
            [restored] = candidates
            split = active.index(restored) + 1
            affected = active[split:]
            del active[split:]
            pending_forward.append(affected)
        else:
            if not pending_forward or not matches_restored_snapshot(snapshots[pending_forward[-1][-1]], snapshots[index]):
                unresolved = {"sourceFrame": index, "operation": operation, "candidates": []}
                break
            affected = pending_forward.pop()
            active.extend(affected)
            restored = active[-1]
        transitions.append({"sourceFrame": index, "operation": operation, "previousFrame": previous,
                            "restoredFrame": restored, "affectedFrames": affected})

    retained = set(active)
    return {"sourceFrames": len(frames), "resolvedThrough": len(snapshots) - (2 if unresolved else 1),
            "retainedFrames": active, "discardedFrames": [index for index in ordinary if index not in retained],
            "transitions": transitions, "unresolved": unresolved}


def apply_manual_restorations(graph: ReplayGraph, timeline: dict, anchors: object) -> dict:
    if timeline["unresolved"] is not None:
        raise ValueError("resolve the source Rewind and Forward history before applying manual restorations")
    requests = anchors.get("restorations") if isinstance(anchors, dict) else None
    if not isinstance(requests, list) or not requests:
        raise ValueError("the alignment needs at least one manual restoration")
    frames = graph.frames()
    keys = TimelineKeys(graph)
    retained = set(timeline["retainedFrames"])
    removed, reports, discarded_logs = set(), [], {}
    allowed = ("move_card", "toggle_exhausted", "create_token", "move_cards_to_trash_batch",
               "adjust_card_counter", "clear_card_counter")
    public_zones = {"base", *ATLAS_BATTLEFIELD_ZONES}
    for row in requests:
        first, last = (row.get("firstFrame"), row.get("lastFrame")) if isinstance(row, dict) else (None, None)
        if not all(natural(index) for index in (first, last)) or not 0 < first < last < len(frames):
            raise ValueError("each manual restoration needs firstFrame and lastFrame and a preceding frame")
        span = set(range(first, last + 1))
        if not (span | {first - 1}) <= retained or removed & (span | {first - 1}):
            raise ValueError("a manual restoration needs disjoint, retained frames and a retained starting snapshot")
        label = f"RiftAtlas manual restoration at frames {first}–{last}"
        start = frame_state(graph, frames, first - 1)
        actor = start.get("activeTurnPlayerId")
        players = seat_players(graph, start)
        owners = [seat for seat, player in players.items() if player.get("id") == actor]
        first_move = graph.object(frames[first]) or {}
        if (not isinstance(actor, str) or len(owners) != 1 or start.get("phase") != "in_game"
                or start.get("activeTurnStep") != "main" or graph.array(start.get("chainEntries")) != []
                or first_move.get("actionType") != "move_card"):
            raise ValueError(f"{label}: start with a recorded Move during the actor's Main and an empty Chain")
        [owner] = owners

        def stable_state(state: dict) -> int:
            return keys.key({name: value for name, value in state.items() if name not in ("players", "log", "updatedAt")})

        def stable_player(player: dict) -> int:
            board = graph.object(player.get("board")) or {}
            hidden = {zone: {identity: card for identity, card in source_zone(graph, board, zone, label).items()
                             if card.get("hidden") is True} for zone in public_zones}
            return keys.key([{**player, "board": {zone: value for zone, value in board.items() if zone not in public_zones}},
                             hidden])

        def normalized_board(player: dict) -> int:
            board = graph.object(player.get("board")) or {}
            return keys.key({**board, "base": source_zone(graph, board, "base", label)})

        def read_log(state: dict) -> dict[str, dict]:
            log = graph.array(state.get("log"))
            entries = [graph.object(ref) or {} for ref in log or []]
            if log is None or any(not isinstance(entry.get("id"), str) or not entry["id"] for entry in entries):
                raise ValueError(f"{label}: the restoration needs identified log entries")
            result = {entry["id"]: entry for entry in entries}
            if len(result) != len(entries):
                raise ValueError(f"{label}: the restoration log repeats an entry")
            return result

        known_log = read_log(start)
        locked_state, locked_player = stable_state(start), stable_player(players[owner])
        new_logs = set()
        for index in range(first, last + 1):
            frame = graph.object(frames[index]) or {}
            action = frame.get("actionType")
            author = frame.get("actorPlayerId", actor if action in ("adjust_card_counter", "clear_card_counter") else None)
            if action not in allowed or author != actor:
                raise ValueError(f"{label}: frame {index} is not a supported Board operation by the same actor")
            state = frame_state(graph, frames, index)
            later = seat_players(graph, state)
            if (stable_state(state) != locked_state or later.keys() != players.keys()
                    or stable_player(later[owner]) != locked_player
                    or any(keys.key(later[seat]) != keys.key(player) for seat, player in players.items() if seat != owner)):
                raise ValueError(f"{label}: frame {index} changes something outside the actor's public Board")
            log = read_log(state)
            for identity, entry in log.items():
                if identity in known_log:
                    if keys.key(entry) != keys.key(known_log[identity]):
                        raise ValueError(f"{label}: an existing log entry changed")
                else:
                    kind = "trash" if action == "move_cards_to_trash_batch" else "board"
                    if entry.get("actionKind") != kind or entry.get("authorPlayerId") != actor:
                        raise ValueError(f"{label}: the restoration contains an unrelated log entry")
                    new_logs.add(identity)
                    known_log[identity] = entry
                    if identity in discarded_logs:
                        raise ValueError(f"{label}: two restorations introduce the same log identity")
                    discarded_logs[identity] = keys.key(entry)
        if normalized_board(later[owner]) != normalized_board(players[owner]):
            raise ValueError(f"{label}: the ending Board must restore the same occupants and state")
        if not new_logs:
            raise ValueError(f"{label}: the restoration must identify the abandoned log entries")
        removed.update(span)
        reports.append({"firstFrame": first, "lastFrame": last, "restoredFrame": first - 1, "discardedLogIds": sorted(new_logs)})
    if any(report["restoredFrame"] in removed for report in reports):
        raise ValueError("a manual restoration cannot discard the starting snapshot of another")
    for index in retained - removed:
        state = frame_state(graph, frames, index)
        for ref in graph.array(state.get("log")) or []:
            entry = graph.object(ref) or {}
            identity = entry.get("id")
            if isinstance(identity, str) and identity in discarded_logs and keys.key(entry) != discarded_logs[identity]:
                raise ValueError(f"retained frame {index} reuses a discarded log identity")
    return {**timeline, "retainedFrames": [index for index in timeline["retainedFrames"] if index not in removed],
            "discardedFrames": sorted(removed | set(timeline["discardedFrames"])), "manualRestorations": reports}


def retained_replay(graph: ReplayGraph, timeline: dict) -> dict:
    if (missing := timeline["unresolved"]) is not None:
        raise ValueError(f"timeline frame {missing['sourceFrame']} has no uniquely supported restoration")
    frames = graph.frames()
    kept = [frames[index] for index in timeline["retainedFrames"]]
    discarded_logs = {identity for report in timeline.get("manualRestorations", []) for identity in report["discardedLogIds"]}
    if discarded_logs:
        for offset, ref in enumerate(kept):
            frame = graph.object(ref) or {}
            state = graph.object(frame.get("state")) or {}
            log = graph.array(state.get("log"))
            if log is not None:
                visible = [row for row in log if (graph.object(row) or {}).get("id") not in discarded_logs]
                if len(log) != len(visible):
                    kept[offset] = {**frame, "state": {**state, "log": visible}}
    if graph.nodes is None:
        return {"format": "riftatlas-replay", "version": graph.version, "replay": {**graph.root, "frames": kept}}

    nodes, remapped, visiting = [], {}, set()

    def emit(node: list) -> dict:
        ref = {"r": len(nodes)}
        nodes.append(node)
        return ref

    def copy(value):
        if isinstance(value, dict) and set(value) == {"r"}:
            index = value["r"]
            resolved = graph.resolve(value)
            if index in visiting:
                raise ValueError("the retained replay contains a cyclic replay reference")
            if index not in remapped:
                visiting.add(index)
                node = ["a", [copy(item) for item in resolved]] if isinstance(resolved, list) else [
                    "o", [[name, copy(field)] for name, field in resolved.items()],
                ]
                remapped[index] = emit(node)
                visiting.remove(index)
            return remapped[index]
        if isinstance(value, dict):
            return {name: copy(field) for name, field in value.items()}
        if isinstance(value, list):
            return [copy(item) for item in value]
        return value

    kept_frames = emit(["a", [copy(ref) for ref in kept]])
    root = emit(["o", [[name, kept_frames if name == "frames" else copy(value)] for name, value in graph.root.items()]])
    return {"format": "riftatlas-replay", "version": graph.version, "nodes": nodes, "root": root}


def has_list_text(player: dict, graph: ReplayGraph) -> bool:
    deck_lists = [player.get("decklistRaw")]
    for field in DECK_LIST_FIELDS:
        deck_lists.append((graph.object(player.get(field)) or {}).get("raw"))
    return any(isinstance(value, str) and value.strip() for value in deck_lists)


def zone_entries(graph: ReplayGraph, zone: object) -> list | None:
    value = graph.resolve(zone)
    if isinstance(value, dict) and "id" in value:
        return [value]
    return value if isinstance(value, list) else None


def has_card_code(card: dict) -> bool:
    code = card.get("cardCode")
    return isinstance(code, str) and CARD_CODE.fullmatch(code) is not None


def zone_summary(graph: ReplayGraph, zone: object) -> dict | None:
    entries = zone_entries(graph, zone)
    if entries is None:
        return None
    coded = sum(has_card_code(graph.object(entry) or {}) for entry in entries)
    return {"entries": len(entries), "withCardCode": coded}


def natural(value: object) -> bool:
    return type(value) is int and value >= 0


def seat_players(graph: ReplayGraph, state: dict) -> dict[int, dict]:
    result = {}
    for entry in graph.array(state.get("players")) or []:
        player = graph.object(entry) or {}
        seat = player.get("seat")
        if not natural(seat) or seat in result:
            raise ValueError("an inspected state has missing or duplicate seat numbers")
        result[seat] = player
    return result


def audit(raw: object) -> dict:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    opening = None
    first_play = None
    final = None
    with_state = 0
    for index, entry in enumerate(frames):
        frame = graph.object(entry) or {}
        state = graph.object(frame.get("state"))
        if state is None:
            continue
        with_state += 1
        final = state
        if state.get("phase") == "mulligan" and opening is None and first_play is None:
            opening = (index, state)
        if state.get("phase") == "in_game" and first_play is None:
            first_play = index
    if final is None:
        raise ValueError("the replay has no source frames with state")

    opening_players = seat_players(graph, opening[1]) if opening else {}
    final_players = seat_players(graph, final)
    seats = []
    for seat in sorted(opening_players.keys() | final_players.keys()):
        first = opening_players.get(seat, {})
        latest = final_players.get(seat, {})
        board = graph.object(first.get("board")) or {}
        seats.append({
            "seat": seat,
            "hasDeckListText": has_list_text(first, graph) or has_list_text(latest, graph),
            "mulliganZones": {name: zone_summary(graph, board.get(key)) for name, key in OPENING_ZONES.items()},
        })
    version = graph.version if type(graph.version) is int else None
    return {
        "sourceVersion": version,
        "sourceFrames": len(frames),
        "sourceFramesWithState": with_state,
        "firstMulliganFrame": opening[0] if opening else None,
        "firstInGameFrame": first_play,
        "hasFinalOutcome": bool(graph.object(final.get("gameOutcome"))),
        "seats": seats,
    }


def known_zone_count(graph: ReplayGraph, zone: object) -> int | None:
    """Empty and masked values are ambiguous in external snapshots."""
    entries = zone_entries(graph, zone)
    if not entries:
        return None
    seen = set()
    for entry in entries:
        card = graph.object(entry) or {}
        identity = card.get("id")
        if (not isinstance(identity, str) or not identity or identity.startswith("__")
                or identity in seen or not has_card_code(card)):
            return None
        seen.add(identity)
    return len(seen)


def source_seats(anchors: dict) -> dict[int, int]:
    entries = anchors.get("seats")
    if not isinstance(entries, list) or not entries:
        raise ValueError("the alignment needs at least one seat mapping")
    result = {}
    targets = set()
    for entry in entries:
        if not isinstance(entry, dict):
            raise ValueError("seat mappings need source and target seat numbers")
        source, target = entry.get("source"), entry.get("target")
        if not natural(source) or not natural(target):
            raise ValueError("seat mappings need nonnegative source and target seat numbers")
        if source in result or target in targets:
            raise ValueError("the seat mapping must be one-to-one")
        result[source] = target
        targets.add(target)
    return result


@dataclass(frozen=True)
class ObservationCardCatalog:
    printings: dict[str, set[str]]
    names: dict[tuple[str, str], set[str]]
    runes: set[str]
    rune_domains: dict[str, str]

    def identify(self, card: dict) -> str | None:
        code = card.get("cardCode")
        if not isinstance(code, str):
            return None
        matches = self.printings.get(code.casefold())
        if matches is None and CARD_CODE.fullmatch(code):
            name, kind = card.get("name"), card.get("type")
            if isinstance(name, str) and isinstance(kind, str):
                matches = self.names.get((name.replace("’", "'").casefold(), kind.casefold()))
        return next(iter(matches)) if matches and len(matches) == 1 else None


def observation_card_catalog() -> ObservationCardCatalog:
    """Use logical card IDs from registered printings or an unambiguous full title and type."""
    aliases: dict[str, set[str]] = {}
    names: dict[tuple[str, str], set[str]] = {}
    runes = set()
    rune_domains = {}
    cards = json.loads(LOGICAL_CARDS.read_text(encoding="utf-8"))["cards"]
    for card in cards:
        logical = card["cardId"]
        if "rune" in card["types"]:
            runes.add(logical)
            if len(card["domains"]) == 1:
                rune_domains[logical] = card["domains"][0]
        printings = {code.split("/", 1)[0] for code in card["printings"]}
        for code in printings | {logical} | set(card["printings"]):
            aliases.setdefault(code.casefold(), set()).add(logical)
        name, subtitle = card["name"], card.get("subtitle")
        titles = [f"{name}, {subtitle}" if subtitle else name]
        if "legend" in card["types"]:
            titles.extend(f"{tag}, {name}" for tag in card["tags"])
        for title in titles:
            for kind in card["types"]:
                names.setdefault((title.replace("’", "'").casefold(), kind), set()).add(logical)
    return ObservationCardCatalog(aliases, names, runes, rune_domains)


def identified_card_slots(graph: ReplayGraph, entries: list,
                          catalog: ObservationCardCatalog) -> list[tuple[str, dict] | None]:
    """Keep the source slot of each independently identified, unmasked card face."""
    cards = [graph.object(entry) or {} for entry in entries]
    ids = Counter(card["id"] for card in cards if isinstance(card.get("id"), str))
    found = []
    for card in cards:
        identity = card.get("id")
        if (isinstance(identity, str) and identity and not identity.startswith("__") and ids[identity] == 1
                and card.get("hidden", False) is False and (code := catalog.identify(card)) is not None):
            found.append((code, card))
        else:
            found.append(None)
    return found


def identified_cards(graph: ReplayGraph, entries: list, catalog: ObservationCardCatalog) -> list[tuple[str, dict]]:
    return [slot for slot in identified_card_slots(graph, entries, catalog) if slot is not None]


def mapped_player_ids(players: dict[int, dict], seats: dict[int, int]) -> dict[str, int]:
    identities = Counter(player["id"] for player in players.values() if isinstance(player.get("id"), str))
    return {player["id"]: seats[seat] for seat, player in players.items()
            if seat in seats and isinstance(player.get("id"), str) and player["id"]
            and identities[player["id"]] == 1}


def deck_order_facts(graph: ReplayGraph, players: dict[int, dict], seats: dict[int, int],
                     requests: object, catalog: ObservationCardCatalog) -> list[dict]:
    if not isinstance(requests, list):
        raise ValueError("deckOrders must be a list")
    facts, used = [], set()
    for request in requests:
        if not isinstance(request, dict):
            raise ValueError("deck order mappings need source, zone and top")
        source, zone, top = request.get("source"), request.get("zone"), request.get("top")
        if not natural(source) or source not in seats or zone not in ("mainDeck", "runeDeck"):
            raise ValueError("a deck order needs a mapped source seat and a Main Deck or Rune Deck")
        if top not in ("first", "last"):
            raise ValueError("a deck order needs an explicit top of first or last")
        key = (source, zone)
        if key in used:
            raise ValueError("a deck order was requested more than once for the same source seat and zone")
        used.add(key)
        partial = request.get("partial", False)
        if type(partial) is not bool:
            raise ValueError("a deck order's partial flag must be a boolean")
        board = graph.object(players[source].get("board")) or {}
        entries = zone_entries(graph, board.get(OPENING_ZONES[zone]))
        slots = identified_card_slots(graph, entries or [], catalog)
        ordered = slots if top == "first" else slots[::-1]
        slices: list[tuple[int | None, list[str]]]
        if partial:
            segments: list[tuple[int, list[str]]] = []
            for position, slot in enumerate(ordered):
                if slot is None:
                    continue
                if not segments or segments[-1][0] + len(segments[-1][1]) != position:
                    segments.append((position, []))
                segments[-1][1].append(slot[0])
            if not segments:
                raise ValueError(f"source seat {source} {zone} has no identified visible deck slots")
            slices = list(segments)
        elif not ordered or any(slot is None for slot in ordered):
            raise ValueError(f"source seat {source} {zone} has no fully identified visible deck order")
        else:
            slices = [(None, [slot[0] for slot in ordered if slot is not None])]
        facts.extend({"recordedDeckOrder": {
            "zone": {"player": {"p": {"n": seats[source]}, "k": zone}},
            "cards": [{"code": code} for code in cards], "offset": offset,
        }} for offset, cards in slices)
    return facts


def frame_facts(graph: ReplayGraph, state: dict, seats: dict[int, int],
                catalog: ObservationCardCatalog, deck_orders: object) -> list[dict]:
    players = seat_players(graph, state)
    if seats.keys() - players.keys():
        raise ValueError("a mapped source seat is absent from the selected state")
    facts = []
    for source, target in seats.items():
        board = graph.object(players[source].get("board")) or {}
        seat = {"n": target}
        score = board.get("score")
        if len(players) == len(seats) == 2 and natural(score):
            facts.append({"score": {"seat": seat, "points": score}})
        xp = board.get("legendXp")
        if natural(xp):
            facts.append({"xp": {"seat": seat, "amount": xp}})
        for name, key in OPENING_ZONES.items():
            count = known_zone_count(graph, board.get(key))
            if count is not None:
                facts.append({"zoneCount": {"zone": {"player": {"p": seat, "k": name}}, "count": count}})
        for zone in PUBLIC_ZONES:
            seen = identified_cards(graph, zone_entries(graph, board.get(zone)) or [], catalog)
            if seen:
                facts.append({"zoneContains": {"zone": {"player": {"p": seat, "k": zone}},
                                               "cards": [{"code": code} for code, _ in seen]}})
        entries = zone_entries(graph, board.get("runeArea")) or []
        runes = identified_cards(graph, entries, catalog)
        if runes and len(runes) == len(entries) and all(
                code in catalog.runes and type(rune.get("exhausted")) is bool for code, rune in runes):
            facts.append({"runeStates": {"seat": seat, "runes": [
                {"card": {"code": code}, "exhausted": rune["exhausted"]} for code, rune in runes]}})
    identities = mapped_player_ids(players, seats)
    active = state.get("activeTurnPlayerId")
    if state.get("phase") == "in_game" and isinstance(active, str) and active in identities:
        facts.append({"active": {"seat": {"n": identities[active]}}})
    outcome = graph.object(state.get("gameOutcome")) or {}
    winners = graph.array(outcome.get("winnerPlayerIds"))
    if (winners and all(isinstance(winner, str) and winner in identities for winner in winners)
            and len(set(winners)) == len(winners)):
        facts.append({"result": {"result": {"won": {"winners": [{"n": identities[winner]} for winner in winners]}}}})
    return facts + deck_order_facts(graph, players, seats, deck_orders, catalog)


def frame_state(graph: ReplayGraph, frames: list, index: int) -> dict:
    frame = graph.object(frames[index]) or {}
    state = graph.object(frame.get("state"))
    if state is None:
        raise ValueError(f"source frame {index} has no state")
    return state


def extract_observations(raw: object, anchors: object) -> dict:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats = source_seats(anchors)
    pairs = anchors.get("frames")
    if not isinstance(pairs, list) or not pairs:
        raise ValueError("the alignment needs at least one source frame")
    stream = anchors.get("stream", "RiftAtlas")
    if not isinstance(stream, str) or not stream.strip():
        raise ValueError("the alignment stream must be a nonempty string")
    ordered = len(pairs) > 1 or "stream" in anchors
    catalog = observation_card_catalog()
    observations = []
    used_frames = set()
    for pair in pairs:
        if not isinstance(pair, dict):
            raise ValueError("frame mappings need a frame and a checkpoint")
        index, checkpoint, through = pair.get("frame"), pair.get("checkpoint"), pair.get("through")
        if not natural(index) or index >= len(frames):
            raise ValueError("a source frame number is outside the replay")
        if not natural(checkpoint) or (through is not None and (not natural(through) or through < checkpoint)):
            raise ValueError(f"source frame {index} needs a valid checkpoint or checkpoint range")
        if index in used_frames:
            raise ValueError(f"source frame {index} was mapped more than once")
        used_frames.add(index)
        state = frame_state(graph, frames, index)
        try:
            facts = frame_facts(graph, state, seats, catalog, pair.get("deckOrders", []))
        except ValueError as error:
            raise ValueError(f"source frame {index}: {error}") from error
        if not facts:
            raise ValueError(f"source frame {index} has no supported observations for the mapped seats")
        observation = {"checkpoint": checkpoint, "source": f"RiftAtlas frame {index}", "facts": facts}
        if ordered:
            observation["order"] = {"stream": stream, "position": index}
        if through is not None:
            observation["through"] = through
        observations.append(observation)
    return {"observations": observations}


def opening_deck_candidates(deck: list, hand: list, answer: int, index: int, zone: dict, limit: int) -> dict:
    if any(slot is None for slot in deck + hand):
        raise ValueError(f"answer {answer} has an unidentified card in the opening hand or deck")
    identities = {card["id"] for _, card in deck + hand}
    if len(identities) != len(deck) + len(hand):
        raise ValueError(f"answer {answer} repeats a card identity across the opening hand and deck")
    top_orders = sorted(set(permutations(code for code, _ in hand)))
    if len(top_orders) > limit:
        raise ValueError(f"answer {answer} has more than {limit} possible orders for the opening draw")
    evidence = f"order inferred from the deck and opening draw in RiftAtlas frame {index}"
    if not hand:
        evidence = f"order inferred from the Rune Deck in RiftAtlas frame {index}"
    remaining = [code for code, _ in deck]
    return {"answer": answer, "candidates": [{"inferredChance": {
        "outcome": {"deckOrder": {"zone": zone, "cards": [
            {"code": code} for code in (*prefix, *remaining)
        ]}}, "evidence": evidence,
    }} for prefix in top_orders]}


def extract_shuffle_candidates(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats = source_seats(anchors)
    shuffles = anchors.get("shuffles")
    if not isinstance(shuffles, list) or not shuffles:
        raise ValueError("the alignment needs at least one shuffle")
    catalog = observation_card_catalog()
    used, table = set(), []

    def read_board(index: int, seat: int) -> tuple[object, dict]:
        player = seat_players(graph, frame_state(graph, frames, index)).get(seat)
        if player is None:
            raise ValueError(f"source frame {index} is missing the mapped seat")
        return player.get("id"), graph.object(player.get("board")) or {}

    def read_deck(index: int, board: dict, zone: str, top: str) -> list:
        entries = zone_entries(graph, board.get(OPENING_ZONES[zone]))
        if not entries:
            raise ValueError(f"source frame {index} has no slots for the selected deck")
        slots = identified_card_slots(graph, entries, catalog)
        return slots if top == "first" else slots[::-1]

    for shuffle in shuffles:
        if not isinstance(shuffle, dict):
            raise ValueError("shuffle alignments must be JSON objects")
        answer = shuffle.get("answer")
        if not natural(answer) or answer == 0 or answer in used:
            raise ValueError("shuffle alignments need distinct positive answer numbers")
        used.add(answer)
        source, zone, top = shuffle.get("source"), shuffle.get("zone"), shuffle.get("top")
        if not natural(source) or source not in seats or zone not in ("mainDeck", "runeDeck"):
            raise ValueError(f"answer {answer} needs a mapped source seat and a Main Deck or Rune Deck")
        if top not in ("first", "last"):
            raise ValueError(f"answer {answer} needs an explicit top of first or last")
        max_candidates = shuffle.get("maxCandidates")
        if "maxCandidates" in shuffle and (not natural(max_candidates) or max_candidates == 0):
            raise ValueError(f"answer {answer} needs a positive maxCandidates")
        target_zone = {"player": {"p": {"n": seats[source]}, "k": zone}}
        if "openingFrame" in shuffle:
            index = shuffle["openingFrame"]
            if "beforeFrame" in shuffle or "afterFrame" in shuffle or not natural(index) or not 0 < index < len(frames):
                raise ValueError(f"answer {answer} needs a valid openingFrame and its preceding setup state")
            initial = frame_state(graph, frames, index - 1)
            opening = frame_state(graph, frames, index)
            if initial.get("phase") != "first_player_choice" or opening.get("phase") != "mulligan":
                raise ValueError(f"answer {answer} must name the opening draw after the first player choice")
            _, board = read_board(index, source)
            deck = read_deck(index, board, zone, top)
            hand = []
            if zone == "mainDeck":
                entries = zone_entries(graph, board.get("hand")) or []
                if len(entries) != 4:
                    raise ValueError(f"answer {answer} needs all four opening hand slots")
                hand = identified_card_slots(graph, entries, catalog)
            table.append(opening_deck_candidates(deck, hand, answer, index, target_zone, max_candidates or 64))
            continue
        before_index, after_index = shuffle.get("beforeFrame"), shuffle.get("afterFrame")
        if not all(natural(index) for index in (before_index, after_index)) or not before_index < after_index < len(frames):
            raise ValueError(f"answer {answer} needs a beforeFrame earlier than an afterFrame within the replay")
        left_player, left_board = read_board(before_index, source)
        right_player, right_board = read_board(after_index, source)
        before, after = read_deck(before_index, left_board, zone, top), read_deck(after_index, right_board, zone, top)
        if left_player and right_player and left_player != right_player:
            raise ValueError(f"answer {answer} changes the source player at the mapped seat")
        if len(before) != len(after):
            raise ValueError(f"answer {answer} changes the deck slot count")
        previous = {slot[1]["id"]: (position, slot[0]) for position, slot in enumerate(before) if slot is not None}
        positions = []
        for position, slot in enumerate(after):
            if slot is None:
                continue
            code, card = slot
            clue = {"position": position, "card": {"code": code}}
            if card["id"] in previous:
                origin, original_code = previous[card["id"]]
                if original_code != code:
                    raise ValueError(f"answer {answer} changes the card code for the same source identity")
                clue["before"] = origin
            positions.append(clue)
        if not positions:
            raise ValueError(f"answer {answer} has no identified output slots")
        order = {"positions": positions, "size": len(before), "source": f"RiftAtlas frames {before_index} and {after_index}",
                 "zone": target_zone}
        if max_candidates is not None:
            order["maxCandidates"] = max_candidates
        table.append({"answer": answer, "cardOrder": order})
    return table


def mulligan_seat(graph: ReplayGraph, before: dict, after: dict, playback: dict, catalog: ObservationCardCatalog,
                  target: int, submit_frame: int, play_frame: int, top: str, active: bool) -> dict:
    def read(player: dict, name: str) -> list[tuple[str, str]]:
        board = graph.object(player.get("board")) or {}
        entries = zone_entries(graph, board.get(name))
        slots = identified_card_slots(graph, entries or [], catalog)
        if not slots or any(slot is None for slot in slots):
            raise ValueError(f"seat {target} needs all {name} cards and their source identities")
        return [(slot[1]["id"], slot[0]) for slot in slots if slot is not None]

    initial_hand, final_hand = read(before, "hand"), read(after, "hand")
    initial_deck, final_deck = read(before, "deck"), read(after, "deck")
    if top == "last":
        initial_deck, final_deck = initial_deck[::-1], final_deck[::-1]
    if len(initial_hand) != 4 or any(
        len(dict(hand + deck)) != len(hand) + len(deck)
        for hand, deck in ((initial_hand, initial_deck), (final_hand, final_deck))
    ):
        raise ValueError(f"seat {target} needs four opening cards and distinct hand and deck identities")

    count = playback.get("redrawCount")
    draws = graph.array(playback.get("draws"))
    if not natural(count) or count > 2 or draws is None or len(draws) not in (count, count + int(active)):
        raise ValueError(f"seat {target} has inconsistent mulligan draw counts")
    final_ids = dict(final_hand)
    retained = [card for card in initial_hand if card[0] in final_ids]
    returned = [card for card in initial_hand if card[0] not in final_ids]
    if len(returned) != count:
        raise ValueError(f"seat {target} must return the number of cards stated in the record")

    drawn = initial_deck[:len(draws)]
    for index, draw in enumerate(map(graph.object, draws)):
        kind = "refill" if index < count else "opening"
        expected = (drawn[index][0], kind, len(retained) + index) if index < len(drawn) else None
        if draw is None or (draw.get("cardId"), draw.get("kind"), draw.get("handCountBeforeDraw")) != expected:
            raise ValueError(f"seat {target} draw {index + 1} disagrees with its recorded kind, hand count or deck position")
    recycle = final_deck[-count:] if count else []
    if (Counter(recycle) != Counter(returned) or final_deck != initial_deck[len(draws):] + recycle
            or Counter(final_hand) != Counter(retained + drawn)):
        raise ValueError(f"seat {target} final hand or deck does not match the recorded mulligan")

    seat = {"n": target}
    evidence = f"mulligan reconstructed from RiftAtlas frames {submit_frame} and {play_frame}"
    answers = [{"inferredCardPick": {"choice": {"seat": seat, "kind": "mulligan", "card": {"code": code}},
                                     "evidence": evidence}} for _, code in recycle]
    answers.append({"observed": {"action": {"actor": {"player": {"p": seat}}, "kind": "mulliganDone"}}})
    if recycle:
        answers.append({"inferredChance": {"outcome": {"mulliganRecycle": {
            "seat": seat, "cards": [{"code": code} for _, code in recycle],
        }}, "evidence": evidence}})
    return {
        "seat": seat, "submitFrame": submit_frame, "answers": answers,
        "replacementDraws": [{"code": code} for _, code in drawn[:count]],
        "turnStartDraws": [{"code": code} for _, code in drawn[count:]],
        "handAfterMulligan": [{"code": code} for _, code in retained + drawn[:count]],
        "deckAfterMulligan": [{"code": code} for _, code in initial_deck[count:] + recycle],
    }


def extract_mulligan_answers(raw: object, anchors: object) -> dict:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats = source_seats(anchors)
    opening, play, top = anchors.get("openingFrame"), anchors.get("playFrame"), anchors.get("top")
    if not all(natural(index) for index in (opening, play)) or not 0 < opening < play < len(frames):
        raise ValueError("mulligan alignment needs an openingFrame and a later playFrame within the replay")
    if top not in ("first", "last"):
        raise ValueError("mulligan alignment needs an explicit top of first or last")
    initial, after = frame_state(graph, frames, opening), frame_state(graph, frames, play)
    middle = range(opening, play)
    if (frame_state(graph, frames, opening - 1).get("phase") != "first_player_choice"
            or any(frame_state(graph, frames, index).get("phase") != "mulligan" for index in middle)
            or after.get("phase") != "in_game" or after.get("turnNumber") != 1):
        raise ValueError("the selected frames must cover the opening mulligan through entry to the first turn")
    start_players, finish_players = seat_players(graph, initial), seat_players(graph, after)
    identities = mapped_player_ids(start_players, seats)
    if len(identities) != len(seats) or identities != mapped_player_ids(finish_players, seats):
        raise ValueError("the mapped player identities must be present across the mulligan")
    submits = {}
    for index in range(opening + 1, play + 1):
        frame = graph.object(frames[index]) or {}
        who = frame.get("actorPlayerId")
        if frame.get("actionType") == "submit_mulligan" and isinstance(who, str) and who in identities:
            if who in submits:
                raise ValueError("the replay records a mapped seat submitting its mulligan more than once")
            submits[who] = index
    if len(submits) != len(seats):
        raise ValueError("a mapped seat has no recorded mulligan submission")
    playback = graph.object(after.get("mulliganPlaybackByPlayerId")) or {}
    catalog = observation_card_catalog()
    rows = []
    for source, target in seats.items():
        before, final = start_players[source], finish_players[source]
        who = before["id"]
        report = graph.object(playback.get(who)) or {}
        rows.append(mulligan_seat(graph, before, final, report, catalog, target, submits[who], play, top,
                                   after.get("activeTurnPlayerId") == who))
    return {"openingFrame": opening, "playFrame": play, "players": sorted(rows, key=lambda row: row["submitFrame"])}


def source_zone(graph: ReplayGraph, board: dict, name: str, label: str) -> dict[str, dict]:
    entries = zone_entries(graph, board.get(name))
    if board.get(name) is not None and entries is None:
        raise ValueError(f"{label}: {name} has an invalid zone representation")
    cards = [graph.object(entry) for entry in entries or []]
    if any(not card or not isinstance(card.get("id"), str) or not card["id"] for card in cards):
        raise ValueError(f"{label}: {name} does not identify its occupants")
    rows = {card["id"]: card for card in cards}
    if len(rows) != len(cards):
        raise ValueError(f"{label}: {name} repeats an object identity")
    return rows


def extract_observed_opening(raw: object, anchors: object) -> dict:
    mulligan = extract_mulligan_answers(raw, anchors)
    graph = ReplayGraph(raw)
    frames = graph.frames()
    opening, play = mulligan["openingFrame"], mulligan["playFrame"]
    seats = source_seats(anchors)
    if sorted(seats.values()) != [0, 1]:
        raise ValueError("an observed Duel opening requires both seats")
    rune_top = anchors.get("runeTop")
    if rune_top not in ("first", "last"):
        raise ValueError("an observed opening needs an explicit runeTop of first or last")
    state, entered = (frame_state(graph, frames, i) for i in (opening, play))
    players = seat_players(graph, state)
    label = f"RiftAtlas Duel opening at frame {opening}"
    source_first = state.get("firstPlayerId")
    first = mapped_player_ids(players, seats).get(source_first) if isinstance(source_first, str) else None
    if (set(players) != set(seats) or first is None or source_first != entered.get("activeTurnPlayerId")
            or (graph.object(frames[opening]) or {}).get("actionType") != "choose_first_player"):
        raise ValueError(f"{label}: the choice of first seat must agree with the first turn")
    catalog = observation_card_catalog()
    observed = []
    physical = set()
    for source, target in sorted(seats.items(), key=lambda item: item[1]):
        board = graph.object(players[source].get("board")) or {}
        if any(board.get(key) != 0 for key in ("score", "legendXp", "floatingEnergy", "floatingPower")):
            raise ValueError(f"{label}: seat {source} already has points, XP or resources")
        if any(source_zone(graph, board, zone, label) for zone in ("base", "trash", "banished", "runeArea", *ATLAS_BATTLEFIELD_ZONES)):
            raise ValueError(f"{label}: seat {source} already has cards in play, Trash or Banish")
        cards = {}
        for zone in ("hand", "deck", "runeDeck", "legend", "champion"):
            occupants = source_zone(graph, board, zone, label)
            codes = [catalog.identify(card) for card in occupants.values()]
            if None in codes or any(card.get("hidden", False) for card in occupants.values()) or physical.intersection(occupants):
                raise ValueError(f"{label}: seat {source} needs identified distinct cards in {zone}")
            physical.update(occupants)
            cards[zone] = [{"code": code} for code in codes]
        if len(cards["legend"]) != 1 or len(cards["champion"]) != 1 or len(cards["runeDeck"]) != 12:
            raise ValueError(f"{label}: seat {source} needs its Legend, Chosen Champion and twelve Runes")
        field, _ = selected_field(graph, players, seats, source, catalog, label)
        observed.append({
            "hand": cards["hand"], "mainDeck": cards["deck"][::-1] if anchors["top"] == "last" else cards["deck"],
            "runeDeck": cards["runeDeck"][::-1] if rune_top == "last" else cards["runeDeck"],
            "legend": cards["legend"][0], "champion": cards["champion"][0], "battlefield": field["field"],
        })
    order = [first, 1 - first]
    answers = {report["seat"]["n"]: report["answers"] for report in mulligan["players"]}
    return {"decks": {"observedDuel": {"opening": {
                "source": label, "turnOrder": [{"n": seat} for seat in order], "players": observed,
            }}},
            "answers": [answer for seat in order for answer in answers[seat]]}


def check_payment_zones(graph: ReplayGraph, boards: list[dict], label: str, unchanged: tuple[str, ...],
                        unused: tuple[str, ...] = (), *, energy_balance: list[int] | None = None) -> None:
    balances = {key: [boards[0].get(key) if key in unused else 0] * len(boards)
                for key in ("floatingEnergy", "floatingPower")}
    if energy_balance is not None:
        balances["floatingEnergy"] = energy_balance
    if any(not natural(board.get(key)) or board[key] != expected for key, balance in balances.items()
           for board, expected in zip(boards, balance, strict=True)):
        raise ValueError(f"{label}: a floating resource pool makes the payment ambiguous")
    for name in unchanged:
        prior, *later = (source_zone(graph, board, name, label) for board in boards)
        if any(prior != zone or (name in ("deck", "runeDeck") and list(prior) != list(zone)) for zone in later):
            raise ValueError(f"{label}: another zone changes during the payment or placement")


def unit_exhaustions(graph: ReplayGraph, boards: list[dict], seat: dict, catalog: ObservationCardCatalog,
                     label: str) -> tuple[list[dict], list[dict], int]:
    check_payment_zones(graph, boards, label, ("runeDeck",))
    old_runes, paid_runes, placed_runes = [source_zone(graph, board, "runeArea", label) for board in boards]
    if old_runes.keys() != paid_runes.keys() or paid_runes != placed_runes:
        raise ValueError(f"{label}: the payment is not limited to exhausting Runes")
    exhausted, rune_states = [], []
    for identity, rune in old_runes.items():
        current = paid_runes[identity]
        code = catalog.identify(rune)
        was_exhausted, now_exhausted = rune.get("exhausted"), current.get("exhausted")
        if (code not in catalog.runes or rune.get("hidden", False) or type(was_exhausted) is not bool
                or type(now_exhausted) is not bool or (was_exhausted and not now_exhausted)
                or current != {**rune, "exhausted": now_exhausted}):
            raise ValueError(f"{label}: a Rune face or exhaustion state is inconsistent")
        if now_exhausted and not was_exhausted:
            exhausted.append(code)
        rune_states.append({"card": {"code": code}, "exhausted": now_exhausted})
    if not exhausted:
        raise ValueError(f"{label}: no newly exhausted Runes were recorded")
    answers = [{"inferredCardPick": {"choice": {"seat": seat, "kind": "runeExhaust", "card": {"code": rune}},
                                     "evidence": f"payment and Unit placement inferred from {label}"}} for rune in exhausted]
    return answers, [{"runeStates": {"seat": seat, "runes": rune_states}}], len(exhausted)


def paid_unit_by_runes(graph: ReplayGraph, boards: list[dict], target: int, payment: int, placement: int,
                       catalog: ObservationCardCatalog, recorded_cost: tuple[int, Counter] | None,
                       top: str, destination: str, field: dict | None,
                       correction: tuple[int, list[dict], list[dict]] | None, gold_domain: str | None) -> dict:
    label = f"RiftAtlas frames {payment} and {placement}"

    def read(board: dict, name: str) -> dict[str, dict]:
        return source_zone(graph, board, name, label)

    before, paid, placed = boards
    unused = ()
    if recorded_cost is not None:
        energy, domains = recorded_cost
        spent = (("floatingEnergy", energy), ("floatingPower", domains or gold_domain))
        unused = tuple(key for key, amount in spent if not amount)
    stable = ("legend", "deck", "trash", "banished", "base", *ATLAS_BATTLEFIELD_ZONES)
    changing = {destination} if gold_domain is None else {destination, "base"}
    check_payment_zones(graph, boards, label, tuple(zone for zone in stable if zone not in changing), unused)
    seat = {"n": target}
    gold = None
    if gold_domain is not None:
        check_gold_removal(graph, before, paid, catalog, label)
        gold = gold_add_answer(seat, payment, gold_domain)
        if destination != "base":
            check_payment_zones(graph, boards[1:], label, ("base",), unused)

    prior, after = read(paid, destination), read(placed, destination)
    additions = after.keys() - prior.keys()
    if ((destination != "base" or gold is None) and read(before, destination) != prior
            or len(additions) != 1 or any(after.get(identity) != value for identity, value in prior.items())):
        raise ValueError(f"{label}: existing destination occupants must stay unchanged while one Unit arrives")
    [arrived] = additions
    destinations = []
    for source, kind in (("hand", "hand"), ("champion", "championZone")):
        available, later = read(paid, source), read(placed, source)
        if read(before, source) != available or {k: v for k, v in available.items() if k != arrived} != later:
            raise ValueError(f"{label}: the placement is not a single move from hand or Champion Zone")
        if arrived in available:
            destinations.append((kind, available[arrived]))
    if len(destinations) != 1:
        raise ValueError(f"{label}: the Unit is not identified in one source zone")
    (kind, origin), = destinations
    unit = after[arrived]
    code = catalog.identify(unit)
    if (code is None or catalog.identify(origin) != code or unit.get("type") != "unit"
            or origin.get("hidden", False) or unit.get("hidden", False)):
        raise ValueError(f"{label}: the originating and placed Unit faces must match")

    base_zone = {"player": {"p": seat, "k": "base"}}
    zone = {"player": {"p": seat, "k": kind}}
    evidence = f"payment and Unit placement inferred from {label}"
    if recorded_cost is None:
        answers, facts, energy = unit_exhaustions(graph, boards, seat, catalog, label)
        domains = Counter()
    else:
        energy, domains = recorded_cost
        answers, facts = rune_payment_from_zones(graph, boards, top, catalog, energy, domains, seat, label)
    if gold is not None:
        answers.append(gold)
        domains = domains + Counter({gold_domain: 1})
    if correction is not None:
        settled, answers, facts = correction
        evidence += f" with the Rune payment corrected through frame {settled}"
    targets = [] if field is None else [{"card": field["field"], "location": {"battlefield": field}}]
    play = {
        "seat": seat, "source": {"card": {"code": code}, "location": {"zone": {"zone": zone}}},
        "targets": targets, "payment": {"energy": energy, "power": sorted(domains.elements())}, "choice": "plain",
    }
    if domains:
        play["unorderedPower"] = True
    answers.append({"inferredCardPlay": {"play": play, "evidence": evidence}})
    if field is None:
        facts.append({"zoneContains": {"zone": base_zone, "cards": [{"code": code}]}})
    else:
        units = [catalog.identify(card) or token_code(catalog, card) for card in after.values()
                 if str(card.get("type")).lower() == "unit" and not card.get("hidden", False)]
        if None in units:
            raise ValueError(f"{label}: the destination has an unidentified visible Unit")
        facts.append({"battlefieldUnits": {**field, "controller": seat, "cards": [{"code": code} for code in units]}})
    report = {"paymentFrame": payment, "placementFrame": placement, "answers": answers, "source": label, "facts": facts}
    if correction is not None:
        report["settledFrame"] = settled
    return report


def extract_paid_units(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats = source_seats(anchors)
    lanes = source_battlefield_zones(anchors, seats)
    plays = anchors.get("plays")
    if not isinstance(plays, list) or not plays:
        raise ValueError("the alignment needs at least one paid Unit placement")
    catalog = observation_card_catalog()
    used, report = set(), []
    for row in plays:
        if not isinstance(row, dict):
            raise ValueError("paid Unit alignments must be JSON objects")
        payment, placement = row.get("paymentFrame"), row.get("placementFrame")
        if not natural(payment) or not natural(placement) or not 0 < payment < placement < len(frames) or placement != payment + 1:
            raise ValueError("the alignment needs adjacent paymentFrame and placementFrame values and a preceding state")
        if payment in used:
            raise ValueError("a payment frame was aligned more than once")
        used.add(payment)
        top = row.get("top")
        if "top" in row and top not in ("first", "last"):
            raise ValueError("a paid Unit's Rune Deck orientation must be first or last")
        actor, states, boards, target = payment_sequence(graph, frames, seats, payment, placement, "move_card", "placement")
        label = f"RiftAtlas frames {payment} and {placement}"
        gold_domain = row.get("goldDomain")
        if "goldDomain" in row and (not top or gold_domain not in catalog.rune_domains.values()):
            raise ValueError(f"{label}: a batched Gold payment needs a goldDomain and Rune Deck orientation")
        destination = row.get("destination", "base")
        field = None
        if destination != "base":
            if not isinstance(destination, str) or destination not in lanes:
                raise ValueError(f"{label}: a Unit destination needs a mapped Battlefield column")
            field, name = selected_field(graph, seat_players(graph, states[2]), seats, lanes[destination], catalog, label)
            log = actor_log_entry(graph, actor, states[1], states[2], label, "board")
            if not log.endswith(f" to {name}."):
                raise ValueError(f"{label}: the placement log must name the mapped destination")
        cost = logged_rune_payment(actor_log_entry(graph, actor, states[0], states[1], label), label,
                                   gold=gold_domain is not None) if top else None
        correction = None
        if "settledPaymentFrame" in row:
            settled = row["settledPaymentFrame"]
            if not natural(settled) or not placement < settled < len(frames) or not cost or cost[1] or not cost[0] or gold_domain is not None:
                raise ValueError(f"{label}: settledPaymentFrame needs an Exhaust-only payment log and a later frame")
            answers, facts = corrected_unit_payment(graph, frames, seats, states, boards, actor, target,
                                                     placement, settled, cost[0], top, catalog)
            correction = settled, answers, facts
        report.append(paid_unit_by_runes(graph, boards, target, payment, placement, catalog,
                                         cost, top or "first", destination, field, correction, gold_domain))
    return report


def payment_sequence(graph: ReplayGraph, frames: list, seats: dict[int, int], payment: int, play: int,
                     action: str, description: str, funding: str = "payment_batch", *, allow_off_turn: bool = False
                     ) -> tuple[str, list[dict], list[dict], int]:
    pay_frames = [graph.object(frames[index]) or {} for index in range(payment, play)]
    play_frame = graph.object(frames[play]) or {}
    actor = pay_frames[0].get("actorPlayerId")
    if (play_frame.get("actionType") != action or not isinstance(actor, str) or play_frame.get("actorPlayerId") != actor
            or any((frame.get("actionType"), frame.get("actorPlayerId")) != (funding, actor) for frame in pay_frames)):
        raise ValueError(f"the selected frames must record one actor's payment and {description}")
    states = [frame_state(graph, frames, index) for index in range(payment - 1, play + 1)]
    active = states[0].get("activeTurnPlayerId") if allow_off_turn else actor
    boards, target = actor_main_boards(graph, states, actor, seats, description, active=active)
    return actor, states, boards, target


def actor_main_boards(graph: ReplayGraph, states: list[dict], actor: str, seats: dict[int, int],
                      description: str, *, active: str | None = None) -> tuple[list[dict], int]:
    active = actor if active is None else active
    turn = states[0].get("turnNumber")
    if not natural(turn) or any((s.get("phase"), s.get("activeTurnStep"), s.get("activeTurnPlayerId"), s.get("turnNumber"))
                                != ("in_game", "main", active, turn) for s in states):
        raise ValueError(f"the payment and {description} must belong to the same player's Main phase")
    players = [seat_players(graph, state) for state in states]
    targets = [mapped_player_ids(states_players, seats).get(actor) for states_players in players]
    target = targets[0]
    if target is None or any(mapped != target for mapped in targets):
        raise ValueError(f"the actor must map to the same seat across the {description}")
    source = next(seat for seat in seats if seats[seat] == target)
    boards = [graph.object(known[source].get("board")) or {} for known in players]
    return boards, target


def actor_log_entry(graph: ReplayGraph, actor: str, before: dict, after: dict, label: str,
                    kind: str = "resource", *, ending: str | None = None) -> str:
    records = actor_log_messages(graph, actor, before, after, kind)
    if ending is not None:
        records = [text for text in records if isinstance(text, str) and text.endswith(ending)]
    if len(records) != 1 or not isinstance(records[0], str):
        raise ValueError(f"{label}: expected one new {kind} log entry from the actor")
    return records[0]


def actor_log_messages(graph: ReplayGraph, actor: str, before: dict, after: dict, kind: str) -> list:
    previous = {entry.get("id") for row in graph.array(before.get("log")) or []
                if (entry := graph.object(row)) and isinstance(entry.get("id"), str)}
    return [entry.get("text") for row in graph.array(after.get("log")) or []
            if (entry := graph.object(row)) and isinstance(entry.get("id"), str) and entry["id"] not in previous
            and entry.get("authorPlayerId") == actor and entry.get("actionKind") == kind]


def logged_rune_payment(record: str, label: str, surplus: int = 0, *, gold: bool = False) -> tuple[int, Counter]:
    match = re.fullmatch(r".+ paid (?:(\d+)E(?: / (\d+)P)?|(\d+)P) — (.+?)(?: \(\+([1-9]\d*)E\))?\.", record)
    if not match:
        raise ValueError(f"{label}: the resource log does not state a supported Rune payment")
    energy, power, detail = int(match[1] or 0), int(match[2] or match[3] or 0), match[4]
    exhaustion = 0
    gold_count = 0
    domains: Counter[str] = Counter()
    for component in detail.split(" · "):
        if exhausted := re.fullmatch(r"Exhaust (\d+)", component):
            exhaustion += int(exhausted[1])
        elif recycled := re.fullmatch(r"Recycle (\d+) (Fury|Calm|Mind|Body|Chaos|Order) runes?", component):
            domains[recycled[2].lower()] += int(recycled[1])
        elif component == "Gold":
            gold_count += 1
        else:
            raise ValueError(f"{label}: the resource log includes an unsupported payment source")
    if int(match[5] or 0) != surplus:
        raise ValueError(f"{label}: the logged Energy surplus disagrees with the floating pool")
    if gold_count != int(gold):
        raise ValueError(f"{label}: one logged Gold payment needs a goldDomain")
    if energy != exhaustion or power != domains.total() + gold_count or energy + power == 0:
        raise ValueError(f"{label}: resource totals disagree with the logged Exhaust and Recycle actions")
    return energy, domains


def rune_payment_from_zones(graph: ReplayGraph, boards: list[dict], top: str, catalog: ObservationCardCatalog,
                       energy: int, domains: Counter, seat: dict, label: str) -> tuple[list[dict], list[dict]]:
    read = lambda name: [source_zone(graph, board, name, label) for board in boards]
    earlier, funded, later = read("runeArea")
    decks = [list(row.items()) for row in read("runeDeck")]
    if top == "last":
        decks = [deck[::-1] for deck in decks]
    before_deck, paid_deck, after_deck = decks
    if not funded.keys() <= earlier.keys() or funded != later or paid_deck != after_deck or paid_deck[:len(before_deck)] != before_deck:
        raise ValueError(f"{label}: Rune payment changed unrelated cards or deck positions")
    bottom = paid_deck[len(before_deck):]
    if {identity for identity, _ in bottom} != earlier.keys() - funded.keys():
        raise ValueError(f"{label}: each Rune that leaves Base must appear at the bottom of the Rune Deck")

    exhausted, recycled, runes = [], [], []
    for identity, raw in earlier.items():
        code = catalog.identify(raw)
        was = raw.get("exhausted")
        if code not in catalog.rune_domains or type(was) is not bool or raw.get("hidden", False):
            raise ValueError(f"{label}: a Rune face or exhaustion state is unknown")
        if identity not in funded:
            continue
        now = funded[identity].get("exhausted")
        if type(now) is not bool or (was and not now) or funded[identity] != {**raw, "exhausted": now}:
            raise ValueError(f"{label}: a Rune changes unexpectedly during payment")
        runes.append({"card": {"code": code}, "exhausted": now})
        if now and not was:
            exhausted.append(code)
    for identity, card in bottom:
        original = earlier[identity]
        code = catalog.identify(original)
        if catalog.identify(card) != code or card.get("hidden", False):
            raise ValueError(f"{label}: the recycled Rune does not keep its recorded face")
        recycled.append((code, original["exhausted"]))
    if Counter(catalog.rune_domains[code] for code, _ in recycled) != domains:
        raise ValueError(f"{label}: recycled Rune domains disagree with the payment log")
    hidden_exhaustions = energy - len(exhausted)
    ready_recycled = sum(not was for _, was in recycled)
    if hidden_exhaustions not in (0, ready_recycled):
        raise ValueError(f"{label}: the log and snapshots do not identify which recycled Runes were also exhausted")

    evidence = f"Rune payment inferred from {label}"

    def answer(kind, code, was=False):
        return {"inferredCardPick": {"choice": {
            "seat": seat, "kind": kind, "card": {"code": code}, "exhausted": was,
        }, "evidence": evidence}}

    answers = [answer("runeExhaust", code) for code in exhausted]
    for code, was in recycled:
        used_twice = not was and hidden_exhaustions > 0
        if used_twice:
            answers.append(answer("runeExhaust", code))
        answers.append(answer("runeRecycle", code, was or used_twice))
    facts = [{"runeStates": {"seat": seat, "runes": runes}}]
    if recycled:
        deck = [catalog.identify(card) for _, card in after_deck]
        if None in deck:
            raise ValueError(f"{label}: the reordered Rune Deck has unidentified cards")
        facts.append({"recordedDeckOrder": {"zone": {"player": {"p": seat, "k": "runeDeck"}},
                                             "cards": [{"code": code} for code in deck], "offset": None}})
    return answers, facts


def check_display_counter(graph: ReplayGraph, before: dict, after: dict, label: str) -> None:
    changed = 0
    for zone in ("base", *ATLAS_BATTLEFIELD_ZONES):
        prior, later = (source_zone(graph, row, zone, label) for row in (before, after))
        if prior.keys() != later.keys():
            raise ValueError(f"{label}: a counter adjustment must keep Board occupants unchanged")
        for key, card in prior.items():
            updated = later[key]
            if card == updated:
                continue
            old_card, new_card = dict(card), dict(updated)
            counts = (old_card.pop("whiteCounter", None), new_card.pop("whiteCounter", None))
            if old_card != new_card or any(value is not None and not natural(value) for value in counts):
                raise ValueError(f"{label}: a counter adjustment may only change the displayed counter")
            changed += 1
    if changed > 1:
        raise ValueError(f"{label}: a counter adjustment may describe at most one card")


def corrected_unit_payment(graph: ReplayGraph, frames: list, seats: dict[int, int], original: list[dict],
                           boards: list[dict], actor: str, target: int, place: int, settled: int, energy: int,
                           top: str, catalog: ObservationCardCatalog) -> tuple[list[dict], list[dict]]:
    states = [original[-1], *(frame_state(graph, frames, index) for index in range(place + 1, settled + 1))]
    correction_boards, _ = actor_main_boards(graph, states, actor, seats, "Unit payment correction")
    label = f"RiftAtlas payment correction through frame {settled}"
    check_payment_zones(graph, [boards[0], *correction_boards], label, ("runeDeck",), ("floatingPower",))
    check_payment_zones(graph, correction_boards, label,
                        ("hand", "champion", "legend", "deck", "trash", "banished"),
                        ("floatingPower",))
    seat = {"n": target}
    start = source_zone(graph, boards[0], "runeArea", label)
    ready, exhausted = 0, 0
    answers, facts = [], []
    for offset, (before, after) in enumerate(zip(correction_boards[:-1], correction_boards[1:], strict=True), 1):
        index = place + offset
        step_label = f"RiftAtlas frame {index}"
        row = graph.object(frames[index]) or {}
        phase = row.get("actionType")
        if phase == "adjust_card_counter" and row.get("actorPlayerId", actor) == actor:
            check_payment_zones(graph, [before, after], step_label, ("runeArea",), ("floatingPower",))
            check_display_counter(graph, before, after, step_label)
            continue
        if phase != "rune_batch" or row.get("actorPlayerId") != actor:
            raise ValueError(f"{step_label}: only Rune correction operations may follow the Unit placement")
        check_payment_zones(graph, [before, after], step_label, ("base", *ATLAS_BATTLEFIELD_ZONES), ("floatingPower",))
        log = actor_log_entry(graph, actor, states[offset - 1], states[offset], step_label)
        match = re.fullmatch(r".+ (readied|exhausted) ([1-9]\d*) (Fury|Calm|Mind|Body|Chaos|Order) runes?\.", log)
        if not match:
            raise ValueError(f"{step_label}: expected a recorded Rune ready or Exhaust operation")
        operation, count, domain = match[1], int(match[2]), match[3].lower()
        if operation == "readied":
            if exhausted or ready + count > energy:
                raise ValueError(f"{step_label}: the original payment must be readied first and exactly once")
            movement = [after, before, before]
            ready += count
        else:
            if ready != energy or (not exhausted and source_zone(graph, before, "runeArea", label) != start):
                raise ValueError(f"{step_label}: the correction must first restore the original Rune area")
            if exhausted + count > energy:
                raise ValueError(f"{step_label}: the corrected payment exceeds the original Energy")
            movement = [before, after, after]
            exhausted += count
        operation_answers, operation_facts = rune_payment_from_zones(graph, movement, top, catalog,
                                                                      count, Counter(), seat, step_label)
        if any(catalog.rune_domains[pick["inferredCardPick"]["choice"]["card"]["code"]] != domain for pick in operation_answers):
            raise ValueError(f"{step_label}: the changed Rune domains disagree with the correction log")
        if operation == "exhausted":
            answers.extend(operation_answers)
            facts = operation_facts
    if exhausted != energy or ready != energy:
        raise ValueError(f"{label}: the corrected payment must fund all of the original Energy")
    return answers, facts


def separate_rune_payments(graph: ReplayGraph, actor: str, states: list[dict], boards: list[dict], start: int,
                           top: str, catalog: ObservationCardCatalog, seat: dict, label: str
                           ) -> tuple[list[dict], list[dict], int, Counter]:
    answers, facts, energy, domains = [], {}, 0, Counter()
    check_payment_zones(graph, boards[:-1], label, ("hand",))
    check_payment_zones(graph, boards[-2:], label, ("runeArea", "runeDeck"))
    for index, (before, after) in enumerate(zip(boards[:-2], boards[1:-1], strict=True)):
        step_label = f"RiftAtlas frame {start + index}"
        log = actor_log_entry(graph, actor, states[index], states[index + 1], step_label)
        match = re.fullmatch(r".+ (exhausted|recycled) ([1-9]\d*) (Fury|Calm|Mind|Body|Chaos|Order) runes?\.", log)
        if not match:
            raise ValueError(f"{step_label}: a separate Rune operation must log Exhaust or Recycle and its domain")
        action, count, domain = match[1], int(match[2]), match[3].lower()
        added_energy = count if action == "exhausted" else 0
        added_power = Counter({domain: count}) if action == "recycled" else Counter()
        picks, observed = rune_payment_from_zones(graph, [before, after, after], top, catalog,
                                             added_energy, added_power, seat, step_label)
        if any(catalog.rune_domains[pick["inferredCardPick"]["choice"]["card"]["code"]] != domain for pick in picks):
            raise ValueError(f"{step_label}: the changed Rune domains disagree with the operation log")
        answers.extend(picks)
        for fact in observed:
            facts.update(fact)
        energy += added_energy
        domains.update(added_power)
    return answers, [{kind: value} for kind, value in facts.items()], energy, domains


def token_code(catalog: ObservationCardCatalog, card: dict) -> str | None:
    name, kind = card.get("name"), card.get("type")
    if card.get("source") == "token" and isinstance(name, str) and isinstance(kind, str):
        matches = catalog.names.get((name.replace("’", "'").casefold(), kind.casefold()), set())
        if len(matches) == 1:
            return next(iter(matches))
    return None


def source_battlefield_zones(anchors: dict, seats: dict[int, int]) -> dict[str, int]:
    lanes = anchors.get("battlefields", {})
    if (not isinstance(lanes, dict) or any(zone not in ATLAS_BATTLEFIELD_ZONES or not natural(owner) or owner not in seats
                                          for zone, owner in lanes.items()) or len(lanes.values()) != len(set(lanes.values()))):
        raise ValueError("battlefields must map distinct Battlefield columns to mapped source seats")
    return lanes


def selected_field(graph: ReplayGraph, players: dict[int, dict], seats: dict[int, int], source: int,
                   catalog: ObservationCardCatalog, label: str) -> tuple[dict, str]:
    name = graph.resolve((players.get(source) or {}).get("selectedBattlefield"))
    if not isinstance(name, str):
        raise ValueError(f"{label}: the mapped owner must identify their selected Battlefield")
    codes = catalog.names.get((name.replace("’", "'").casefold(), "battlefield"), set())
    if len(codes) != 1:
        raise ValueError(f"{label}: the selected Battlefield must have one catalog code")
    return {"owner": {"n": seats[source]}, "field": {"code": next(iter(codes))}}, name


def recorded_board(graph: ReplayGraph, state: dict, label: str) -> dict[str, tuple[int, str, dict]]:
    occupants = {}
    for seat, row in seat_players(graph, state).items():
        board = graph.object(row.get("board")) or {}
        for zone in ("base", *ATLAS_BATTLEFIELD_ZONES):
            for identity, card in source_zone(graph, board, zone, label).items():
                if identity in occupants:
                    raise ValueError(f"{label}: the Board repeats an object identity")
                occupants[identity] = seat, zone, card
    return occupants


def visible_card_type(card: dict, kind: str) -> bool:
    return str(card.get("type")).lower() == kind and not card.get("hidden", False)


def board_equip(before: dict, after: dict, source: int, label: str) -> tuple[str, str]:
    changed = [key for key in before if before[key] != after.get(key)]
    if before.keys() != after.keys() or len(changed) != 1:
        raise ValueError(f"{label}: Equip must change exactly one physical Board occupant")
    [identity] = changed
    owner, _, gear = before[identity]
    _, destination, updated = after[identity]
    target = updated.get("attachedToCardId")
    host_owner, site, host = before.get(target, (None, None, {})) if isinstance(target, str) else (None, None, {})
    if (owner != source or host_owner != source or site != destination
            or not visible_card_type(gear, "gear") or not visible_card_type(host, "unit")
            or target == gear.get("attachedToCardId")
            or after[identity] != (source, site, {**gear, "attachedToCardId": target})):
        raise ValueError(f"{label}: Equip must attach the same visible Gear to a different visible Unit")
    gear_name, host_name = gear.get("name"), host.get("name")
    if not isinstance(gear_name, str) or not isinstance(host_name, str):
        raise ValueError(f"{label}: Equip must identify its Gear and Unit by name")
    return identity, target


def gear_chain_key(graph: ReplayGraph, ref: object, catalog: ObservationCardCatalog) -> tuple | None:
    entry = graph.object(ref) or {}
    card = graph.object(entry.get("card")) or {}
    key = tuple(entry.get(field) for field in ("id", "sourceCardId", "byPlayerId"))
    if (all(isinstance(field, str) and field for field in key) and entry.get("fromZone") == "base"
            and visible_card_type(card, "gear") and (code := catalog.identify(card)) is not None):
        return (*key, code)
    return None


def has_recorded_attachment(graph: ReplayGraph, frames: list, start: int, entry: tuple, target: str,
                            owner: int, catalog: ObservationCardCatalog, label: str) -> bool:
    _, identity, actor, code = entry
    state = frame_state(graph, frames, start)
    board = recorded_board(graph, state, label)
    for position in range(start, 0, -1):
        prior = frame_state(graph, frames, position - 1)
        if not any(gear_chain_key(graph, ref, catalog) == entry for ref in graph.array(prior.get("chainEntries")) or []):
            return False
        prior_board = recorded_board(graph, prior, label)
        old_owner, _, old_gear = prior_board.get(identity, (None, None, {}))
        if old_owner != owner or not visible_card_type(old_gear, "gear") or catalog.identify(old_gear) != code:
            return False
        if old_gear.get("attachedToCardId") != target:
            frame = graph.object(frames[position]) or {}
            if (frame.get("actionType"), frame.get("actorPlayerId")) != ("equip_card", actor):
                return False
            return board_equip(prior_board, board, owner, label) == (identity, target)
        board = prior_board
    return False


def check_chain_before_board_action(graph: ReplayGraph, frames: list, start: int, states: list[dict], actor: str,
                                    catalog: ObservationCardCatalog, label: str, *, equipping: str | None = None) -> bool:
    chains = [graph.array(state.get("chainEntries")) for state in states]
    keys = TimelineKeys(graph)
    if chains[0] is None or any(chain is None or keys.key(chain) != keys.key(chains[0]) for chain in chains[1:]):
        raise ValueError(f"{label}: the source Chain must be present and unchanged")
    entries = {}
    for ref in chains[0]:
        entry = gear_chain_key(graph, ref, catalog)
        if entry is None or entry[2] != actor or entry[1] in entries:
            raise ValueError(f"{label}: the source Chain contains an unresolved item")
        entries[entry[1]] = entry
    if not entries:
        return False
    if equipping is not None and set(entries) != {equipping}:
        raise ValueError(f"{label}: the source Chain must only show the Gear being equipped")
    for offset, state in enumerate(states):
        players = seat_players(graph, state)
        board = recorded_board(graph, state, label)
        for identity, entry in entries.items():
            if identity == equipping and offset < len(states) - 1:
                continue
            owner, site, gear = board.get(identity, (None, None, {}))
            target = gear.get("attachedToCardId")
            _, host_site, host = board.get(target, (None, None, {})) if isinstance(target, str) else (None, None, {})
            if (players.get(owner, {}).get("id") != actor or not visible_card_type(gear, "gear")
                    or catalog.identify(gear) != entry[3] or site != host_site or not visible_card_type(host, "unit")):
                raise ValueError(f"{label}: the source Chain Gear must already be attached on the Board")
            if offset == 0 and not has_recorded_attachment(graph, frames, start, entry, target, owner, catalog, label):
                raise ValueError(f"{label}: the source Chain Gear has no recorded Equip for this entry")
    return True


def recorded_movement(before: dict[str, tuple[int, str, dict]], after: dict[str, tuple[int, str, dict]],
                      source: int, label: str) -> tuple[str, str, str, dict, bool]:
    if before.keys() != after.keys():
        raise ValueError(f"{label}: a Move must keep the same physical Board occupants")
    moved_units = [(identity, card) for identity, (owner, zone, card) in before.items()
                   if owner == source and visible_card_type(card, "unit") and after[identity][1] != zone]
    if len(moved_units) != 1:
        raise ValueError(f"{label}: a Move must relocate one Unit")
    [(identity, card)] = moved_units
    origin = before[identity][1]
    destination = after[identity][1]
    if (card.get("attachedToCardId") is not None or card.get("exhausted") is not False
            or after[identity] != (source, destination, {**card, "exhausted": True})):
        raise ValueError(f"{label}: the identified ready Unit must arrive exhausted at a different site")
    carried = False
    for key, (owner, site, occupant) in before.items():
        if key == identity:
            continue
        if occupant.get("attachedToCardId") == identity:
            if site != origin or not visible_card_type(occupant, "gear") or after[key] != (owner, destination, occupant):
                raise ValueError(f"{label}: all attached Gear must move with the Unit and keep the same attachment")
            carried = True
        elif after[key] != (owner, site, occupant):
            raise ValueError(f"{label}: a Move must keep the other occupants unchanged")
    return origin, destination, identity, card, carried


def extract_standard_moves(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats = source_seats(anchors)
    lanes = source_battlefield_zones(anchors, seats)
    requests = anchors.get("moves")
    if not isinstance(requests, list) or not requests:
        raise ValueError("the alignment needs at least one Standard Move")
    catalog = observation_card_catalog()
    used, report = set(), []
    for row in requests:
        if not isinstance(row, dict) or not isinstance(indices := row.get("frames"), list) or not indices:
            raise ValueError("a Standard Move needs a nonempty list of frames")
        if (not all(natural(index) for index in indices) or indices != sorted(set(indices))
                or not 0 < indices[0] <= indices[-1] < len(frames) or used.intersection(indices)):
            raise ValueError("Standard Move frame positions must be distinct, ordered and have a preceding state")
        used.update(indices)
        first, last = indices[0], indices[-1]
        states = [frame_state(graph, frames, index) for index in range(first - 1, last + 1)]
        actor = (graph.object(frames[first]) or {}).get("actorPlayerId")
        if not isinstance(actor, str):
            raise ValueError("the Standard Move actor is missing")
        boards, target = actor_main_boards(graph, states, actor, seats, "Standard Move")
        label = f"RiftAtlas Standard Move at frames {first}–{last}"
        check_payment_zones(graph, boards, label, ("legend", "hand", "champion", "deck", "trash", "banished", "runeArea", "runeDeck"),
                            ("floatingEnergy", "floatingPower"))
        if check_chain_before_board_action(graph, frames, first - 1, states, actor, catalog, label):
            label += "; the source Chain still shows already attached Gear"
        seat = {"n": target}
        base = {"player": {"p": seat, "k": "base"}}
        players = seat_players(graph, states[0])
        source = next(seat for seat, row in players.items() if row.get("id") == actor)
        snapshots = [recorded_board(graph, state, label) for state in states]
        fields = {column: selected_field(graph, players, seats, owner, catalog, label) for column, owner in lanes.items()}
        moves, tokens = [], []
        carried_gear = False
        for offset, index in enumerate(range(first, last + 1)):
            frame = graph.object(frames[index]) or {}
            step = f"RiftAtlas frame {index}"
            expected = "move_card" if index in indices else "create_token"
            if (frame.get("actionType"), frame.get("actorPlayerId")) != (expected, actor):
                raise ValueError(f"{step}: expected the same actor's Move or an observed token creation between moves")
            prior, after = boards[offset:offset + 2]
            log = actor_log_entry(graph, actor, states[offset], states[offset + 1], step, "board")
            if index not in indices:
                check_payment_zones(graph, [prior, after], step, ATLAS_BATTLEFIELD_ZONES, ("floatingEnergy", "floatingPower"))
                old, new = (source_zone(graph, board, "base", step) for board in (prior, after))
                additions = [card for key, card in new.items() if key not in old]
                if (len(additions) != 1 or any(new.get(key) != card for key, card in old.items())
                        or (code := token_code(catalog, additions[0])) is None
                        or not log.endswith(f" played {additions[0]['name']} token to base.")):
                    raise ValueError(f"{step}: the intervening board change must create one identified Base token")
                expected_board = {**snapshots[offset], additions[0]["id"]: (source, "base", additions[0])}
                if additions[0]["id"] in snapshots[offset] or snapshots[offset + 1] != expected_board:
                    raise ValueError(f"{step}: the token creation must keep the other Board occupants unchanged")
                tokens.append(code)
                continue
            origin, destination, identity, card, carried = recorded_movement(*snapshots[offset:offset + 2], source, step)
            carried_gear |= carried
            if any(zone != "base" and zone not in fields for zone in (origin, destination)):
                raise ValueError(f"{step}: the Unit's Battlefield needs a source owner mapping")
            name = "base" if destination == "base" else fields[destination][1]
            card_name = card.get("name")
            if not isinstance(card_name, str) or not log.endswith(f" moved {card_name} to {name}."):
                raise ValueError(f"{step}: the Move log must identify the same Unit and destination")
            if source_zone(graph, boards[0], origin, step).get(identity) != card:
                raise ValueError(f"{step}: every group mover must already be present at its original location")
            code = catalog.identify(card) or token_code(catalog, card)
            if code is None:
                raise ValueError(f"{step}: the moving Unit has no catalog identity")
            origin_ref = {"zone": {"zone": base}} if origin == "base" else {"battlefield": fields[origin][0]}
            moves.append((destination, origin_ref, code, identity))
        if len({move[0] for move in moves}) != 1 or len({move[3] for move in moves}) != len(moves):
            raise ValueError(f"{label}: a group Move needs distinct Units and one common destination")
        destination = moves[0][0]
        place = "base" if destination == "base" else {"battlefield": fields[destination][0]}
        shared = {"seat": seat, "destination": place}
        if "fee" in row:
            if not isinstance(row["fee"], dict):
                raise ValueError(f"{label}: the observed movement fee must be a Cost")
            shared["fee"] = row["fee"]
        if len(moves) == 1:
            _, origin, code, _ = moves[0]
            answers = [{"inferredStandardMove": {"move": {**shared, "unit": {"code": code}, "from": origin}, "evidence": label}}]
        else:
            answers = [{"inferredGroupMove": {"move": shared, "evidence": label}}]
            answers.extend({"inferredCardPick": {"choice": {"seat": seat, "kind": "chooseObject", "card": {"code": code},
                                                             "location": origin, "exhausted": False}, "evidence": label}}
                           for _, origin, code, _ in moves)
            answers.append({"inferred": {"action": {"actor": {"player": {"p": seat}}, "kind": {"decide": {"yes": True}}},
                                         "evidence": label}})
        raw_units = [card for card in source_zone(graph, boards[-1], destination, label).values()
                     if visible_card_type(card, "unit")]
        codes = [catalog.identify(card) or token_code(catalog, card) for card in raw_units]
        if None in codes:
            raise ValueError(f"{label}: the destination has an unidentified visible Unit")
        cards = [{"code": code} for code in codes]
        fact = {"zoneContains": {"zone": base, "cards": cards}} if destination == "base" else {
            "battlefieldUnits": {**fields[destination][0], "controller": seat, "cards": cards},
        }
        item = {"frames": indices, "answers": answers, "facts": [fact]}
        if carried_gear:
            item["facts"].append(attachment_fact(snapshots[-1], source, destination, seat, place, catalog, label))
        if tokens:
            remaining = source_zone(graph, boards[-1], "base", label).values()
            cards = [{"code": code} for card in remaining if (code := token_code(catalog, card)) in tokens]
            item["postTriggerFacts"] = [{"zoneContains": {"zone": base, "cards": cards}}]
        report.append(item)
    return report


def attachment_fact(board: dict, source: int, zone: str, seat: dict, place: str | dict,
                    catalog: ObservationCardCatalog, label: str) -> dict:
    by_host = {}
    for _, site, card in board.values():
        if isinstance(host := card.get("attachedToCardId"), str):
            by_host.setdefault(host, []).append((site, card))
    units = []
    for identity, (owner, site, unit) in board.items():
        if owner != source or site != zone or not visible_card_type(unit, "unit"):
            continue
        code = catalog.identify(unit) or token_code(catalog, unit)
        if code is None:
            raise ValueError(f"{label}: an attached Unit has no catalog identity")
        attached = []
        for gear_site, gear in by_host.get(identity, []):
            gear_code = catalog.identify(gear) or token_code(catalog, gear)
            if gear_site != zone or not visible_card_type(gear, "gear") or gear_code is None:
                raise ValueError(f"{label}: the destination has an unidentified or misplaced attachment")
            attached.append({"code": gear_code})
        units.append({"unit": {"code": code}, "attached": attached})
    return {"unitAttachments": {"controller": seat, "place": place, "units": units}}


def showdown_before_payment(graph: ReplayGraph, frames: list, states: list[dict], seats: dict[int, int],
                            lanes: dict[str, int], focus: int, actor: str, target: int,
                            catalog: ObservationCardCatalog, label: str) -> dict:
    frame = graph.object(frames[focus]) or {}
    passer = frame.get("actorPlayerId")
    players = seat_players(graph, states[0])
    mapped = mapped_player_ids(players, seats)
    if (frame.get("actionType") != "battlefield_conquer_pass_focus" or not isinstance(passer, str)
            or passer not in mapped or passer == actor):
        raise ValueError(f"{label}: the previous frame must record another mapped seat passing Showdown Focus")
    prior = frame_state(graph, frames, focus - 1)
    if any(prior.get(key) != states[0].get(key) for key in ("phase", "turnNumber", "activeTurnPlayerId", "activeTurnStep")):
        raise ValueError(f"{label}: the Focus pass must be part of the same Main phase")
    log = actor_log_entry(graph, passer, prior, states[0], label, "battle")
    field = battlefield_from_log(graph, players, seats, lanes, catalog, log, "passed focus at", label)
    return showdown_focus_fact(target, field)


def battlefield_from_log(graph: ReplayGraph, players: dict, seats: dict[int, int], lanes: dict[str, int],
                         catalog: ObservationCardCatalog, log: str, operation: str, label: str) -> dict:
    selected = [selected_field(graph, players, seats, source, catalog, label) for source in lanes.values()]
    fields = [field for field, name in selected if log.endswith(f" {operation} {name}.")]
    if len(fields) != 1:
        detail = "Focus pass" if operation == "passed focus at" else "response pass"
        raise ValueError(f"{label}: the {detail} must name one mapped Battlefield")
    [field] = fields
    return field


def showdown_focus_fact(target: int, field: dict) -> dict:
    return {"priority": {"window": {"showdown": {"seat": {"n": target}, **field, "passes": None}}}}


def contested_showdown_focus(graph: ReplayGraph, states: list[dict], seats: dict[int, int], lanes: dict[str, int],
                             column: str, target: int, catalog: ObservationCardCatalog, label: str) -> dict:
    players = seat_players(graph, states[0])
    active = mapped_player_ids(players, seats).get(states[0].get("activeTurnPlayerId"))
    if len(players) != 2 or len(seats) != 2 or active is None or active == target:
        raise ValueError(f"{label}: an inferred Showdown needs a mapped off-turn caster in a duel")
    for player in players.values():
        board = graph.object(player.get("board")) or {}
        if not any(str(card.get("type")).lower() == "unit" and not card.get("hidden", False)
                   for card in source_zone(graph, board, column, label).values()):
            raise ValueError(f"{label}: both seats need a visible Unit on the inferred Showdown Battlefield")
    field, _ = selected_field(graph, players, seats, lanes[column], catalog, label)
    return showdown_focus_fact(target, field)


def board_target_reference(graph: ReplayGraph, state: dict, seats: dict[int, int], lanes: dict[str, int], identity: str,
                           catalog: ObservationCardCatalog, label: str) -> dict:
    players = seat_players(graph, state)
    boards = {source: graph.object(row.get("board")) or {} for source, row in players.items()}
    found = [(source, zone, card) for source, board in boards.items()
             for zone in ("base", *ATLAS_BATTLEFIELD_ZONES)
             if (card := source_zone(graph, board, zone, label).get(identity))]
    if len(found) != 1 or found[0][0] not in seats:
        raise ValueError(f"{label}: a target arrow must identify one card at a mapped Base or Battlefield")
    [(source, zone, card)] = found
    code = catalog.identify(card) or token_code(catalog, card)
    exhausted = card.get("exhausted")
    if code is None or card.get("hidden", False) or type(exhausted) is not bool:
        raise ValueError(f"{label}: a target arrow needs an identified visible Board occupant")
    if zone == "base":
        location = {"zone": {"zone": {"player": {"p": {"n": seats[source]}, "k": "base"}}}}
    else:
        if zone not in lanes:
            raise ValueError(f"{label}: the arrow's Battlefield column {zone} needs a source owner mapping")
        field, _ = selected_field(graph, players, seats, lanes[zone], catalog, label)
        location = {"battlefield": field}
    return {"card": {"code": code}, "location": location, "exhausted": exhausted}


def extract_equips(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats, catalog = source_seats(anchors), observation_card_catalog()
    lanes = source_battlefield_zones(anchors, seats)
    plays = anchors.get("plays")
    if not isinstance(plays, list) or not plays:
        raise ValueError("the alignment needs at least one Equip")
    used, report = set(), []
    for row in plays:
        if not isinstance(row, dict):
            raise ValueError("Equip alignments must be JSON objects")
        pay, equip, top, ability = (row.get(key) for key in ("paymentFrame", "equipFrame", "top", "ability"))
        if (not all(natural(index) for index in (pay, equip, ability)) or not 0 < pay < equip < len(frames)
                or equip != pay + 1 or top not in ("first", "last") or used.intersection((pay, equip))):
            raise ValueError("Equip needs distinct consecutive payment and Equip frames, Rune Deck orientation, and an ability index")
        used.update((pay, equip))
        actor, states, boards, target = payment_sequence(graph, frames, seats, pay, equip, "equip_card", "Equip", "rune_batch")
        label = f"RiftAtlas Equip at frames {pay}–{equip}"
        source = next(seat for seat in seats if seats[seat] == target)
        seat = {"n": target}
        check_payment_zones(graph, boards, label, ("legend", "hand", "champion", "deck", "trash", "banished"))
        earlier, funded, after = (recorded_board(graph, state, label) for state in states)
        if earlier != funded:
            raise ValueError(f"{label}: Rune payment must keep the Board unchanged")
        identity, host = board_equip(funded, after, source, label)
        names = funded[identity][2]["name"], funded[host][2]["name"]
        log = actor_log_entry(graph, actor, states[1], states[2], label, "board")
        if not log.endswith(f" equipped {names[0]} to {names[1]}."):
            raise ValueError(f"{label}: the Equip log must identify the same Gear and Unit")
        check_chain_before_board_action(graph, frames, pay - 1, states, actor, catalog, label, equipping=identity)
        payment = actor_log_entry(graph, actor, states[0], states[1], label)
        match = re.fullmatch(r".+ recycled ([1-9]\d*) (Fury|Calm|Mind|Body|Chaos|Order) runes?\.", payment)
        if match is None:
            raise ValueError(f"{label}: the resource log must identify a recycled Rune payment")
        amount, domain = int(match[1]), match[2].lower()
        answers, facts = rune_payment_from_zones(graph, boards, top, catalog, 0, Counter({domain: amount}), seat, label)
        source_ref, host_ref = (board_target_reference(graph, states[0], seats, lanes, key, catalog, label)
                                for key in (identity, host))
        answers.append({"inferredAbilityUse": {"activation": {
            "seat": seat, "kind": "activated", "ability": ability, "source": source_ref, "targets": [host_ref],
            "payment": {"energy": 0, "power": [domain] * amount},
        }, "evidence": label}})
        zone = after[host][1]
        place = "base" if zone == "base" else host_ref["location"]
        facts.append(attachment_fact(after, source, zone, seat, place, catalog, label))
        report.append({"frames": [pay, equip], "answers": answers, "facts": facts})
    return report


def recorded_spell_targets(graph: ReplayGraph, frames: list, actor: str, seats: dict[int, int], lanes: dict[str, int], declaration: int,
                           indices: object, entry: dict, catalog: ObservationCardCatalog, label: str) -> list[dict]:
    if (not isinstance(indices, list) or not indices or not all(natural(index) for index in indices)
            or indices != list(range(declaration + 1, declaration + 1 + len(indices))) or indices[-1] >= len(frames)):
        raise ValueError(f"{label}: targetFrames must start just after the declaration and be consecutive")
    if not isinstance(chain_id := entry.get("id"), str) or not chain_id:
        raise ValueError(f"{label}: target arrows need an identified source Chain item")
    declared = frame_state(graph, frames, declaration)

    def chain_arrows(state: dict) -> list[dict]:
        arrows = graph.object(state.get("targetArrowsByPlayer")) or {}
        return [arrow for ref in graph.array(arrows.get(actor)) or [] if (arrow := graph.object(ref))
                and arrow.get("sourceAnchor") == "chain" and arrow.get("sourceCardId") == chain_id]

    prior, targets = chain_arrows(declared), []
    if prior:
        raise ValueError(f"{label}: the source Chain item already has target arrows at declaration")
    for index in indices:
        frame = graph.object(frames[index]) or {}
        state = frame_state(graph, frames, index)
        chain = graph.array(state.get("chainEntries")) or []
        arrows = chain_arrows(state)
        if (frame.get("actionType") != "target_arrow_add" or frame.get("actorPlayerId", actor) != actor
                or len(chain) != 1 or graph.object(chain[0]) != entry
                or len(arrows) != len(prior) + 1 or any(arrow not in arrows for arrow in prior)):
            raise ValueError(f"{label}: frame {index} must add one arrow from the declared Spell")
        new = [arrow for arrow in arrows if arrow not in prior]
        if len(new) != 1 or new[0].get("targetAnchor") != "board" or not isinstance(identity := new[0].get("targetCardId"), str):
            raise ValueError(f"{label}: frame {index} must point to one identified Board target")
        targets.append(board_target_reference(graph, declared, seats, lanes, identity, catalog, label))
        prior = arrows
    return targets


def spell_exhaustion_group(graph: ReplayGraph, frames: list, seats: dict[int, int], lanes: dict[str, int],
                           actor: str, target: int, payment: int, indices: object, catalog: ObservationCardCatalog,
                           label: str) -> list[dict]:
    if (not isinstance(indices, list) or not indices or not all(natural(index) for index in indices)
            or not 0 < indices[0] < payment or indices != list(range(indices[0], payment))):
        raise ValueError(f"{label}: exhaustFrames must be consecutive immediately before paymentFrame")
    states = [frame_state(graph, frames, index) for index in [indices[0] - 1, *indices]]
    boards, _ = actor_main_boards(graph, states, actor, seats, "Spell Exhaust discount", active=states[0].get("activeTurnPlayerId"))
    check_payment_zones(graph, boards, label, ("hand", "champion", "runeArea", "runeDeck", "deck", "trash", "banished"))
    sources, units = [], []
    for offset, index in enumerate(indices):
        frame = graph.object(frames[index]) or {}
        step = f"RiftAtlas frame {index}"
        if (frame.get("actionType"), frame.get("actorPlayerId")) != ("toggle_exhausted", actor):
            raise ValueError(f"{step}: expected the Spell actor's Exhaust operation")
        changed = []
        for zone in ("legend", "base", *ATLAS_BATTLEFIELD_ZONES):
            prior, after = (source_zone(graph, board, zone, step) for board in boards[offset:offset + 2])
            if prior.keys() != after.keys():
                raise ValueError(f"{step}: discount Exhaust must keep the same Board occupants")
            changed.extend((zone, key, before, after[key]) for key, before in prior.items() if before != after[key])
        if len(changed) != 1:
            raise ValueError(f"{step}: discount Exhaust must change one ready card")
        [(zone, identity, old, new)] = changed
        if old.get("exhausted") is not False or old.get("hidden", False) or new != {**old, "exhausted": True}:
            raise ValueError(f"{step}: discount payment must only exhaust the identified card")
        log = actor_log_entry(graph, actor, states[offset], states[offset + 1], step, "board")
        name = old.get("name")
        if not isinstance(name, str) or not log.endswith(f" exhausted {name}."):
            raise ValueError(f"{step}: Exhaust log must name the selected card")
        if zone == "legend" and str(old.get("type")).lower() == "legend" and (code := catalog.identify(old)):
            sources.append({"card": {"code": code}, "exhausted": False, "location": {"zone": {
                "zone": {"player": {"p": {"n": target}, "k": "legendZone"}},
            }}})
        elif str(old.get("type")).lower() == "unit":
            units.append(board_target_reference(graph, states[0], seats, lanes, identity, catalog, step))
        else:
            raise ValueError(f"{step}: a discount payment must identify a Legend or Unit")
    if len(sources) != 1 or not units:
        raise ValueError(f"{label}: the exhausted Units must correspond to one named Legend")
    return [{"source": sources[0], "units": units}]


def check_gold_removal(graph: ReplayGraph, before: dict, after: dict, catalog: ObservationCardCatalog,
                       label: str) -> None:
    prior, paid = (source_zone(graph, board, "base", label) for board in (before, after))
    removed = prior.keys() - paid.keys()
    if len(removed) != 1 or paid != {key: card for key, card in prior.items() if key not in removed}:
        raise ValueError(f"{label}: the Gold operation must remove one Base token")
    [identity] = removed
    gold = prior[identity]
    if token_code(catalog, gold) != "SFD-T03" or gold.get("exhausted") is not False:
        raise ValueError(f"{label}: the observed Gold token must be ready")


def gold_add_answer(seat: dict, frame: int, domain: str) -> dict:
    base = {"player": {"p": seat, "k": "base"}}
    return {"inferredAbilityUse": {"activation": {"seat": seat, "kind": "add", "ability": 0,
               "source": {"card": {"code": "SFD-T03"}, "location": {"zone": {"zone": base}}, "exhausted": False},
               "targets": [], "payment": {"energy": 0, "power": []}},
               "evidence": f"Gold Add inferred from RiftAtlas frame {frame} to fund {domain} Power"}}


def gold_spell_payment(graph: ReplayGraph, boards: list[dict], states: list[dict], actor: str, target: int,
                       rune_end: int, gold_frame: int, has_token: bool, domain: str,
                       catalog: ObservationCardCatalog, label: str) -> tuple[dict, list[dict]]:
    check_payment_zones(graph, boards[:rune_end + 1], label, ("base",))
    check_payment_zones(graph, boards[rune_end:], label, ("runeArea", "runeDeck"))
    check_payment_zones(graph, boards[-2:], label, ("base",))
    check_gold_removal(graph, boards[-3], boards[-2], catalog, label)
    if not actor_log_entry(graph, actor, states[-3], states[-2], label, "board").endswith(" used a Gold token."):
        raise ValueError(f"{label}: the payment log must identify Gold")
    seat = {"n": target}
    facts = []
    if has_token:
        prior, paid = (source_zone(graph, board, "base", label) for board in boards[-3:-1])
        before_token = source_zone(graph, boards[rune_end], "base", label)
        added = prior.keys() - before_token.keys()
        if len(added) != 1 or before_token != {key: card for key, card in prior.items() if key not in added}:
            raise ValueError(f"{label}: the extra frame must add one Base token without other changes")
        [identity] = added
        token = token_code(catalog, prior[identity])
        if token is None:
            raise ValueError(f"{label}: the extra Base token is not identified")
        token_name = prior[identity]["name"]
        log = actor_log_entry(graph, actor, states[rune_end], states[rune_end + 1], label, "board")
        if not log.endswith(f" played {token_name} token to base."):
            raise ValueError(f"{label}: the new Base token must match the creation log")
        known = [{"code": token} for card in paid.values() if token_code(catalog, card) == token]
        facts.append({"zoneContains": {"zone": {"player": {"p": seat, "k": "base"}}, "cards": known}})
    return gold_add_answer(seat, gold_frame, domain), facts


def observed_spell_chain(graph: ReplayGraph, entries: list[dict], state: dict, seats: dict[int, int],
                         catalog: ObservationCardCatalog, label: str, *, battlefield_spells: bool = False,
                         permanent_abilities: tuple[int, ...] = ()) -> list[dict]:
    players = mapped_player_ids(seat_players(graph, state), seats)
    allowed = (("hand", "spell"), ("legend", "legend"))
    if battlefield_spells:
        allowed += tuple((zone, "spell") for zone in ATLAS_BATTLEFIELD_ZONES)
    seen, items = set(), []
    for position, entry in enumerate(entries):
        card = graph.object(entry.get("card")) or {}
        actor = entry.get("byPlayerId")
        identity = entry.get("sourceCardId")
        code = catalog.identify(card)
        origin = entry.get("fromZone")
        permanent = position in permanent_abilities
        known = (card.get("type") in ("gear", "unit") and origin in ("base", *ATLAS_BATTLEFIELD_ZONES)
                 if permanent else (origin, card.get("type")) in allowed)
        if (not isinstance(actor, str) or actor not in players or not isinstance(identity, str) or not identity
                or identity in seen or code is None or card.get("hidden", False) or not known):
            origins = "hand or a Battlefield" if battlefield_spells else "hand"
            raise ValueError(f"{label}: the Chain items must identify visible Spells from {origins} or Legend abilities"
                             " unless their Unit or Gear abilities are explicitly identified")
        seen.add(identity)
        kind, key = ("ability", "source") if permanent or card["type"] == "legend" else ("spell", "card")
        items.append({kind: {"controller": {"n": players[actor]}, key: {"code": code}}})
    return items


def extract_paid_spells(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats = source_seats(anchors)
    lanes = source_battlefield_zones(anchors, seats)
    plays = anchors.get("plays")
    if not isinstance(plays, list) or not plays:
        raise ValueError("the alignment needs at least one paid Spell declaration")
    used, report = set(), []
    catalog = observation_card_catalog()
    for row in plays:
        if not isinstance(row, dict):
            raise ValueError("paid Spell alignments must be JSON objects")
        payment, declaration = row.get("paymentFrame"), row.get("declarationFrame")
        if not natural(payment) or not natural(declaration) or not 0 < payment < declaration < len(frames):
            raise ValueError("the alignment needs paymentFrame before declarationFrame and a preceding state")
        funding = (graph.object(frames[payment]) or {}).get("actionType")
        gold, domain = row.get("goldFrame"), row.get("goldDomain")
        if "goldFrame" in row and (not natural(gold) or not payment < gold == declaration - 1
                                   or domain not in catalog.rune_domains.values() or funding != "rune_batch"):
            raise ValueError("goldFrame needs preceding Rune operations, a goldDomain and the following declaration")
        batch_gold = "goldDomain" in row and funding == "payment_batch"
        if "goldDomain" in row and gold is None and (not batch_gold or domain not in catalog.rune_domains.values()):
            raise ValueError("goldDomain needs an identified goldFrame or a batched Gold payment")
        has_token = gold is not None and (graph.object(frames[gold - 1]) or {}).get("actionType") == "create_token"
        payment_end = gold - int(has_token) if gold is not None else declaration
        if payment_end <= payment or (funding != "rune_batch" and not (funding == "payment_batch" and declaration == payment + 1)):
            raise ValueError("a Spell needs an adjacent payment_batch or consecutive rune_batch operations before declaration")
        if payment in used:
            raise ValueError("a payment frame was aligned more than once")
        used.add(payment)
        arrow_targets = "targetFrames" in row
        focus = row.get("showdownFrame")
        if "showdownFrame" in row and (not natural(focus) or not 0 < focus == payment - 1):
            raise ValueError("showdownFrame must be the Focus pass immediately before paymentFrame")
        focus_column = row.get("showdownBattlefield")
        if "showdownBattlefield" in row and (not isinstance(focus_column, str) or focus_column not in lanes or focus is not None):
            raise ValueError("showdownBattlefield needs a mapped Battlefield column and no showdownFrame")
        showdown = focus is not None or focus_column is not None
        during_chain = row.get("duringChain", False)
        if type(during_chain) is not bool or (during_chain and showdown):
            raise ValueError("duringChain must be a boolean and cannot be combined with a Showdown Focus anchor")
        allow_off_turn = showdown or during_chain
        if (row.get("top") not in ("first", "last") or not isinstance(row.get("choice"), (str, dict))
                or ("targets" in row) == arrow_targets or (not arrow_targets and not isinstance(row["targets"], list))):
            raise ValueError("a paid Spell needs the Rune Deck orientation, targets, and declaration choice")
        end_action = "chain_add" if gold is None else "create_token" if has_token else "toggle_exhausted"
        actor, states, boards, target = payment_sequence(graph, frames, seats, payment, payment_end,
                                                         end_action, "declaration", funding, allow_off_turn=allow_off_turn)
        label = f"RiftAtlas frames {payment} and {declaration}"
        if gold is not None:
            for index, action in ((gold, "toggle_exhausted"), (declaration, "chain_add")):
                frame = graph.object(frames[index]) or {}
                if (frame.get("actionType"), frame.get("actorPlayerId")) != (action, actor):
                    raise ValueError(f"{label}: the Gold operation and Spell must belong to the same actor")
            states.extend(frame_state(graph, frames, index) for index in range(payment_end + 1, declaration + 1))
            boards, target = actor_main_boards(graph, states, actor, seats, "Gold-funded declaration",
                                               active=states[0].get("activeTurnPlayerId") if allow_off_turn else actor)
        focus_fact = (showdown_before_payment(graph, frames, states, seats, lanes, focus, actor, target, catalog, label)
                      if focus is not None else None)
        if focus_column is not None:
            focus_fact = contested_showdown_focus(graph, states, seats, lanes, focus_column, target, catalog, label)
        surplus = boards[1].get("floatingEnergy") if funding == "payment_batch" else 0
        energy_balance = [0, surplus, surplus] if natural(surplus) and surplus else None
        unchanged = ("legend", "champion", "deck", "trash", "banished", *ATLAS_BATTLEFIELD_ZONES)
        check_payment_zones(graph, boards, label, unchanged + (("base",) if gold is None and not batch_gold else ()),
                            energy_balance=energy_balance)
        check_payment_zones(graph, boards[:-1], label, ("hand",), energy_balance=energy_balance and energy_balance[:-1])
        if batch_gold:
            check_gold_removal(graph, boards[0], boards[1], catalog, label)
            check_payment_zones(graph, boards[1:], label, ("base",), energy_balance=energy_balance and energy_balance[1:])
        chains = [graph.array(state.get("chainEntries")) for state in states]
        if any(chain is None for chain in chains):
            raise ValueError(f"{label}: every payment and declaration frame must identify a Chain")
        old, *middle, after = [[graph.object(ref) or {} for ref in chain] for chain in chains]
        if (bool(old) != during_chain or any(chain != old for chain in middle)
                or not after or after[1:] != old):
            expected = "the unchanged earlier Chain" if during_chain else "an empty Chain"
            raise ValueError(f"{label}: the declaration must add one Spell above {expected}")
        earlier_items = observed_spell_chain(graph, old, states[0], seats, catalog, label)
        entry = after[0]
        card = graph.object(entry.get("card")) or {}
        identity, code = entry.get("sourceCardId"), catalog.identify(card)
        if (entry.get("byPlayerId") != actor or entry.get("fromZone") != "hand" or not isinstance(identity, str)
                or not identity or any(item.get("sourceCardId") == identity for item in old)
                or code is None or card.get("type") != "spell" or card.get("hidden", False)):
            raise ValueError(f"{label}: the Chain item must identify the actor's visible Spell from hand")
        before, funded, remaining = [source_zone(graph, board, "hand", label) for board in (boards[0], *boards[-2:])]
        if (before != funded or identity not in funded or catalog.identify(funded[identity]) != code
                or funded[identity].get("hidden", False) or {k: v for k, v in funded.items() if k != identity} != remaining):
            raise ValueError(f"{label}: the Chain declaration must remove that Spell from hand")
        seat = {"n": target}
        post_trigger = []
        if funding == "rune_batch":
            rune_end = payment_end - payment
            rune_boards = boards if gold is None else boards[:rune_end + 1] + [boards[rune_end]]
            answers, facts, energy, domains = separate_rune_payments(graph, actor, states, rune_boards, payment,
                                                                    row["top"], catalog, seat, label)
            if gold is not None:
                extra, post_trigger = gold_spell_payment(graph, boards, states, actor, target, rune_end, gold, has_token,
                                                          domain, catalog, label)
                answers.append(extra)
                domains[domain] += 1
        else:
            energy, domains = logged_rune_payment(actor_log_entry(graph, actor, states[0], states[1], label), label, surplus,
                                                 gold=batch_gold)
            answers, facts = rune_payment_from_zones(graph, boards, row["top"], catalog, energy + surplus, domains, seat, label)
            if batch_gold:
                answers.append(gold_add_answer(seat, payment, domain))
                domains[domain] += 1
            if surplus:
                facts.append({"poolResource": {"seat": seat, "resource": "energy", "amount": surplus}})
        targets = (recorded_spell_targets(graph, frames, actor, seats, lanes, declaration, row["targetFrames"], entry, catalog, label)
                   if arrow_targets else row["targets"])
        provenance = (f"targets inferred from arrows in frames {row['targetFrames']}; mode supplied by the transcription"
                      if arrow_targets else "targets and mode supplied by the transcription")
        if focus_column is not None:
            provenance += f"; Showdown at {focus_column} supplied by the transcription"
        if during_chain:
            provenance += "; Chain priority supplied by the transcription"
        play = {
            "seat": seat, "source": {"card": {"code": code}, "location": {"zone": {"zone": {"player": {"p": seat, "k": "hand"}}}}},
            "targets": targets, "choice": row["choice"],
            "payment": {"energy": energy, "power": sorted(domains.elements())}, "unorderedPower": True,
        }
        if "exhaustFrames" in row:
            play["spellExhausts"] = spell_exhaustion_group(graph, frames, seats, lanes, actor, target, payment,
                                                           row["exhaustFrames"], catalog, label)
        answers.append({"inferredCardPlay": {"play": play, "evidence": f"Spell placed on the Chain in {label}; {provenance}"}})
        facts.append({"chainOrder": {"items": [{"spell": {"controller": seat, "card": {"code": code}}}, *earlier_items]}})
        item = {"paymentFrame": payment, "declarationFrame": declaration, "source": label, "answers": answers, "facts": facts}
        if focus_fact:
            item["beforeFacts"] = [focus_fact]
        if during_chain:
            item["beforeFacts"] = [
                {"chainOrder": {"items": earlier_items}},
                {"priority": {"window": {"chain": {"seat": seat, "passes": None}}}},
            ]
        if post_trigger:
            item["postTriggerFacts"] = post_trigger
        report.append(item)
    return report


def hide_placement(graph: ReplayGraph, boards: list[dict], label: str) -> tuple[str, str, dict]:
    before, marked, placed = boards
    hand, facedown, remaining = [source_zone(graph, board, "hand", label) for board in boards]
    changed = [identity for identity, card in facedown.items() if hand.get(identity) != card]
    if len(changed) != 1 or hand.keys() != facedown.keys():
        raise ValueError(f"{label}: expected one card to be marked face down in hand")
    [identity] = changed
    card = facedown[identity]
    if hand[identity].get("hidden", False) or card != {**hand[identity], "hidden": True} or card.get("isPlaceholder", False):
        raise ValueError(f"{label}: the marked card must retain its identified face")
    if remaining != {key: value for key, value in facedown.items() if key != identity}:
        raise ValueError(f"{label}: the marked card must be the only card leaving hand")
    destinations = []
    for zone in ATLAS_BATTLEFIELD_ZONES:
        old, middle, new = [source_zone(graph, board, zone, label) for board in boards]
        if old != middle:
            raise ValueError(f"{label}: the Hide must leave all other Battlefield occupants unchanged")
        if identity not in old and new == {**old, identity: card}:
            destinations.append(zone)
        elif new != old or identity in old:
            raise ValueError(f"{label}: the Hide must leave all other Battlefield occupants unchanged")
    if len(destinations) != 1:
        raise ValueError(f"{label}: the marked card needs one Battlefield destination")
    [zone] = destinations
    return zone, identity, card


def hidden_battlefield(graph: ReplayGraph, state: dict, seats: dict[int, int], log: str,
                       catalog: ObservationCardCatalog, label: str) -> tuple[int, str]:
    match = re.fullmatch(r".+ put a hidden card to (.+)\.", log)
    if not match:
        raise ValueError(f"{label}: the movement log must name the Battlefield")
    name = match[1]
    fields = [seats[source] for source, row in seat_players(graph, state).items()
              if source in seats and graph.resolve(row.get("selectedBattlefield")) == name]
    codes = catalog.names.get((name.replace("’", "'").casefold(), "battlefield"), set())
    if len(fields) != 1 or len(codes) != 1:
        raise ValueError(f"{label}: the named Battlefield needs one known owner and one catalog code")
    return fields[0], next(iter(codes))


def hide_correction(graph: ReplayGraph, boards: list[dict], zone: str, identity: str, original: dict,
                    catalog: ObservationCardCatalog, seat: dict, label: str) -> tuple[dict, list[dict]]:
    first, *token_frames, returned, marked, placed = boards
    before_return = token_frames[-1] if token_frames else first
    facts = []
    if token_frames:
        check_payment_zones(graph, [first, before_return], label, ("hand", *ATLAS_BATTLEFIELD_ZONES))
        prior, later = (source_zone(graph, board, "base", label) for board in (first, before_return))
        added = [card for key, card in later.items() if key not in prior]
        if len(added) != 1 or prior != {key: later.get(key) for key in prior} or (code := token_code(catalog, added[0])) is None:
            raise ValueError(f"{label}: the intermediate token frame must add one identified Base token")
        facts.append({"zoneContains": {"zone": {"player": {"p": seat, "k": "base"}}, "cards": [{"code": code}]}})
    check_payment_zones(graph, [before_return, returned, marked, placed], label,
                        ("base", *(other for other in ATLAS_BATTLEFIELD_ZONES if other != zone)))
    prior_hand = source_zone(graph, before_return, "hand", label)
    returned_hand = source_zone(graph, returned, "hand", label)
    restored = returned_hand.pop(identity, None)
    if (restored is None or restored.get("hidden", False) is not False
            or {**restored, "hidden": True} != original or returned_hand != prior_hand):
        raise ValueError(f"{label}: the original facedown card must return to hand")
    prior_field = source_zone(graph, before_return, zone, label)
    if source_zone(graph, returned, zone, label) != {key: value for key, value in prior_field.items() if key != identity}:
        raise ValueError(f"{label}: returning the original card must leave other Battlefield occupants unchanged")
    destination, replacement, card = hide_placement(graph, [returned, marked, placed], label)
    if destination != zone or replacement == identity:
        raise ValueError(f"{label}: the correction must replace the original card at the same Battlefield")
    return card, facts


def extract_hides(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats, catalog = source_seats(anchors), observation_card_catalog()
    plays = anchors.get("plays")
    if not isinstance(plays, list) or not plays:
        raise ValueError("the alignment needs at least one Hide placement")
    used, report = set(), []
    for row in plays:
        if not isinstance(row, dict):
            raise ValueError("Hide alignments must be JSON objects")
        pay, place, top = row.get("paymentFrame"), row.get("placementFrame"), row.get("top")
        end = row.get("correctionFrame", place)
        if (not all(natural(index) for index in (pay, place, end)) or not 0 < pay < place <= end < len(frames)
                or place != pay + 2 or end - place not in (0, 3, 4) or top not in ("first", "last")):
            raise ValueError("a Hide needs a Rune payment, marking and placement, and optionally an immediate correction")
        if pay in used:
            raise ValueError("a Hide payment frame was aligned more than once")
        used.add(pay)
        indices = list(range(pay, end + 1))
        actions = [graph.object(frames[index]) or {} for index in indices]
        actor = actions[0].get("actorPlayerId")
        expected = ["rune_batch", "set_card_hidden", "move_card"]
        if end != place:
            expected += (["create_token"] if end == place + 4 else []) + ["move_card", "set_card_hidden", "move_card"]
        if (not isinstance(actor, str) or any(frame.get("actionType") != action or
                frame.get("actorPlayerId", actor if action == "set_card_hidden" else None) != actor
                for frame, action in zip(actions, expected, strict=True))):
            raise ValueError("the Hide and its payment or correction must belong to the same actor")
        states = [frame_state(graph, frames, index) for index in [pay - 1, *indices]]
        boards, target = actor_main_boards(graph, states, actor, seats, "Hide")
        label = f"RiftAtlas frames {pay}–{end}"
        check_payment_zones(graph, boards, label, ("legend", "champion", "deck", "trash", "banished"))
        check_payment_zones(graph, boards[:2], label, ("hand", *ATLAS_BATTLEFIELD_ZONES))
        check_payment_zones(graph, boards[:4], label, ("base",))
        check_payment_zones(graph, boards[1:], label, ("runeArea", "runeDeck"))
        stale_gear = check_chain_before_board_action(graph, frames, pay - 1, states, actor, catalog, label)
        zone, identity, card = hide_placement(graph, boards[1:4], label)
        original = catalog.identify(card)
        if original is None:
            raise ValueError(f"{label}: the original hidden card is unidentified")
        log = actor_log_entry(graph, actor, states[2], states[3], label, "board")
        owner, field = hidden_battlefield(graph, states[3], seats, log, catalog, label)
        seat = {"n": target}
        token_facts = []
        if end != place:
            return_log = actor_log_entry(graph, actor, states[-4], states[-3], label, "board")
            corrected_log = actor_log_entry(graph, actor, states[-2], states[-1], label, "board")
            if (not return_log.endswith(" moved a hidden card to hand.") or
                    hidden_battlefield(graph, states[-1], seats, corrected_log, catalog, label) != (owner, field)):
                raise ValueError(f"{label}: the correction must return the original and use the same Battlefield")
            card, token_facts = hide_correction(graph, boards[3:], zone, identity, card, catalog, seat, label)
        code = catalog.identify(card)
        if code is None:
            raise ValueError(f"{label}: the settled hidden card is unidentified")
        log = actor_log_entry(graph, actor, states[0], states[1], label)
        match = re.fullmatch(r".+ recycled 1 (Fury|Calm|Mind|Body|Chaos|Order) rune\.", log)
        if not match:
            raise ValueError(f"{label}: the Hide payment must record one recycled Basic Rune")
        domain = match[1].lower()
        answers, facts = rune_payment_from_zones(graph, [boards[0], boards[1], boards[1]], top, catalog,
                                             0, Counter({domain: 1}), seat, label)
        detail = f"Hide inferred from {label}"
        if stale_gear:
            detail += "; the source Chain still shows already attached Gear"
        if end != place:
            detail += f"; placement of {original} was replaced in the source without another payment"
        answers.append({"inferredHide": {"hide": {"seat": seat, "card": {"code": code}, "owner": {"n": owner},
                                                  "field": {"code": field}, "payment": {"energy": 0, "power": [domain]}},
                                          "evidence": detail}})
        count = sum(card.get("hidden") is True for card in source_zone(graph, boards[-1], zone, label).values())
        facts.extend([{"hiddenAt": {"seat": seat, "owner": {"n": owner}, "field": {"code": field}, "count": count}},
                      *token_facts])
        report.append({"paymentFrame": pay, "placementFrame": place, "settledFrame": end, "source": label,
                       "answers": answers, "facts": facts})
    return report


def extract_end_turns(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats, catalog = source_seats(anchors), observation_card_catalog()
    if sorted(seats.values()) != [0, 1]:
        raise ValueError("End Turn needs both Duel seats")
    requests = anchors.get("turns")
    if not isinstance(requests, list) or not requests:
        raise ValueError("the alignment needs at least one End Turn")
    used, report = set(), []
    for row in requests:
        position = row.get("frame") if isinstance(row, dict) else None
        if not natural(position) or not 0 < position < len(frames) or position in used:
            raise ValueError("End Turn needs a distinct source frame with a preceding state")
        used.add(position)
        frame = graph.object(frames[position]) or {}
        frame_actor = frame.get("actorPlayerId")
        label = f"RiftAtlas End Turn at frame {position}"
        if frame.get("actionType") != "end_turn" or not isinstance(frame_actor, str):
            raise ValueError(f"{label}: expected a recorded End Turn and actor")
        before, after = (frame_state(graph, frames, index) for index in (position - 1, position))
        players = mapped_player_ids(seat_players(graph, before), seats)
        old_turn = before.get("turnNumber")
        actor = before.get("activeTurnPlayerId")
        target = players.get(actor) if isinstance(actor, str) else None
        next_actor = after.get("activeTurnPlayerId")
        if (len(players) != 2 or players != mapped_player_ids(seat_players(graph, after), seats)
                or target is None or not natural(old_turn)
                or (before.get("phase"), before.get("activeTurnStep")) != ("in_game", "main")
                or after.get("phase") != "in_game" or after.get("activeTurnStep") not in ("beginning", "main")
                or not isinstance(next_actor, str) or players.get(next_actor) != 1 - target
                or after.get("turnNumber") != old_turn + 1):
            raise ValueError(f"{label}: the other Duel seat must begin the next turn")
        actor_log_entry(graph, actor, before, after, label, "turn", ending=" ended their turn.")
        if frame_actor != actor:
            if frame_actor != next_actor:
                raise ValueError(f"{label}: the frame actor must belong to the turn transition")
            score_log = actor_log_entry(graph, next_actor, before, after, label, "score")
            match = re.fullmatch(r".+ scored ([1-9]\d*) at turn start\. Score: (\d+) → (\d+)\.", score_log)
            scores = [(graph.object(player.get("board")) or {}).get("score") for state in (before, after)
                      for player in seat_players(graph, state).values() if player.get("id") == next_actor]
            if match is None or not all(natural(score) for score in scores):
                raise ValueError(f"{label}: the next seat's frame attribution needs a matching start-of-turn score")
            gain, old_score, new_score = map(int, match.groups())
            if scores != [old_score, new_score] or old_score + gain != new_score:
                raise ValueError(f"{label}: the scoreboard disagrees with the start-of-turn log")
        check_chain_before_board_action(graph, frames, position - 1, [before], actor, catalog, label)
        if graph.array(after.get("chainEntries")) != []:
            raise ValueError(f"{label}: the next turn must have an empty source Chain")
        answer = inferred_pass(target, label)
        facts = [{"turn": {"number": old_turn + 1}}, {"active": {"seat": {"n": 1 - target}}}]
        report.append({"frames": [position], "source": label, "answers": [answer], "facts": facts})
    return report


def inferred_pass(seat: int, evidence: str) -> dict:
    return {"inferred": {"action": {"actor": {"player": {"p": {"n": seat}}}, "kind": "pass"},
                         "evidence": evidence}}


def chain_resolution(graph: ReplayGraph, keys: TimelineKeys, before: dict, after: dict, actor: str,
                     seats: dict[int, int], request: dict, catalog: ObservationCardCatalog, label: str) -> dict:
    priority, passes = request.get("prioritySeat"), request.get("passes")
    if not natural(priority) or priority not in seats.values() or not natural(passes) or passes not in (0, 1):
        raise ValueError(f"{label}: Chain resolution needs prioritySeat and zero or one prior passes")
    old, new = (graph.array(state.get("chainEntries")) for state in (before, after))
    if not old or new is None or keys.key(old[1:]) != keys.key(new):
        raise ValueError(f"{label}: the source must remove only the top Chain item")
    entries = [graph.object(entry) or {} for entry in old]
    card = graph.object(entries[0].get("card")) or {}
    name = card.get("name")
    log = actor_log_entry(graph, actor, before, after, label, "spell")
    if not isinstance(name, str) or log != f"Chain resolved: {name}.":
        raise ValueError(f"{label}: the resolution log must identify the removed Chain item")
    abilities = request.get("abilityEntries", [])
    if (not isinstance(abilities, list) or any(not natural(position) or position >= len(entries) for position in abilities)
            or len(set(abilities)) != len(abilities)):
        raise ValueError(f"{label}: abilityEntries must identify distinct zero-based Unit or Gear positions on the Chain")
    chain = observed_spell_chain(graph, entries, before, seats, catalog, label, battlefield_spells=True,
                                 permanent_abilities=tuple(abilities))
    evidence = f"{label}; starting Chain priority supplied by the transcription"
    return {
        "beforeFacts": [{"priority": {"window": {"chain": {"seat": {"n": priority}, "passes": passes}}}},
                        {"chainOrder": {"items": chain}}],
        "answers": [inferred_pass(seat, evidence) for seat in ([priority, 1 - priority] if passes == 0 else [priority])],
        "facts": [{"chainOrder": {"items": chain[1:]}}],
    }


def extract_priority_transitions(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats = source_seats(anchors)
    if sorted(seats.values()) != [0, 1]:
        raise ValueError("priority transitions need both Duel seats")
    lanes = source_battlefield_zones(anchors, seats)
    requests = anchors.get("transitions")
    if not isinstance(requests, list) or not requests:
        raise ValueError("the alignment needs at least one priority transition")
    catalog, keys = observation_card_catalog(), TimelineKeys(graph)
    report, used = [], set()
    for request in requests:
        position = request.get("frame") if isinstance(request, dict) else None
        if not natural(position) or not 0 < position < len(frames) or position in used:
            raise ValueError("a priority transition needs a distinct frame with a preceding state")
        used.add(position)
        frame = graph.object(frames[position]) or {}
        action, actor = frame.get("actionType"), frame.get("actorPlayerId")
        label = f"RiftAtlas priority transition at frame {position}"
        before, after = (frame_state(graph, frames, pos) for pos in (position - 1, position))
        players = seat_players(graph, before)
        mapped = mapped_player_ids(players, seats)
        turn, active = before.get("turnNumber"), before.get("activeTurnPlayerId")
        if (not isinstance(actor, str) or actor not in mapped or not isinstance(active, str) or active not in mapped
                or len(mapped) != 2 or mapped != mapped_player_ids(seat_players(graph, after), seats) or not natural(turn)
                or any((state.get("phase"), state.get("activeTurnStep"), state.get("activeTurnPlayerId"), state.get("turnNumber"))
                       != ("in_game", "main", active, turn) for state in (before, after))):
            raise ValueError(f"{label}: priority must change within the same Duel Main phase")
        if action == "chain_resolve":
            result = chain_resolution(graph, keys, before, after, actor, seats, request, catalog, label)
        else:
            if action not in ("battlefield_conquer_pass_focus", "battlefield_conquer_pass_response"):
                raise ValueError(f"{label}: expected a recorded Showdown pass or Chain resolution")
            if keys.snapshot(before)[0] != keys.snapshot(after)[0]:
                raise ValueError(f"{label}: a recorded Showdown pass must preserve the source game state")
            operation = "passed focus at" if action.endswith("_focus") else "ended showdown responses at"
            log = actor_log_entry(graph, actor, before, after, label, "battle")
            field = battlefield_from_log(graph, players, seats, lanes, catalog, log, operation, label)
            result = {
                "beforeFacts": [showdown_focus_fact(mapped[actor], field)],
                "answers": [inferred_pass(mapped[actor], label)],
                "facts": [{"turn": {"number": turn}}, {"active": {"seat": {"n": mapped[active]}}}],
            }
        report.append({"frames": [position], "source": label, **result})
    return report


def extract_conquests(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats = source_seats(anchors)
    if sorted(seats.values()) != [0, 1]:
        raise ValueError("a Conquer observation needs both Duel seats")
    lanes = source_battlefield_zones(anchors, seats)
    requests = anchors.get("conquests")
    if not isinstance(requests, list) or not requests:
        raise ValueError("the alignment needs at least one Conquer confirmation")
    catalog, keys = observation_card_catalog(), TimelineKeys(graph)
    report, used = [], set()
    for request in requests:
        position = request.get("frame") if isinstance(request, dict) else None
        if not natural(position) or not 0 < position < len(frames) or position in used:
            raise ValueError("a Conquer needs a distinct frame with a preceding state")
        used.add(position)
        frame = graph.object(frames[position]) or {}
        actor = frame.get("actorPlayerId")
        label = f"RiftAtlas Conquer confirmation at frame {position}"
        before, after = (frame_state(graph, frames, pos) for pos in (position - 1, position))
        prior, current = (seat_players(graph, state) for state in (before, after))
        mapped = mapped_player_ids(prior, seats)
        if (frame.get("actionType") != "battlefield_conquer_confirm" or not isinstance(actor, str) or actor not in mapped
                or set(prior) != set(seats) or set(current) != set(seats) or len(mapped) != 2
                or (before.get("phase"), before.get("activeTurnStep")) != ("in_game", "main")
                or keys.key({k: v for k, v in before.items() if k not in ("log", "updatedAt", "players")})
                != keys.key({k: v for k, v in after.items() if k not in ("log", "updatedAt", "players")})):
            raise ValueError(f"{label}: a Conquer confirmation must keep the source timing and both players")
        log = actor_log_entry(graph, actor, before, after, label, "battle")
        match = re.fullmatch(r".+ conquered (.+) and scored ([1-9]\d*)\.", log)
        if match is None:
            raise ValueError(f"{label}: the source must name the conquered Battlefield and points awarded")
        selected = []
        for column, owner in lanes.items():
            field, name = selected_field(graph, prior, seats, owner, catalog, label)
            if name == match[1]:
                selected.append((column, field))
        if len(selected) != 1:
            raise ValueError(f"{label}: the Conquer log must name one mapped Battlefield")
        [(column, field)] = selected
        gain, winner = int(match[2]), {"n": mapped[actor]}
        scores, units = [], []
        for source, target in seats.items():
            seat = {"n": target}
            old, new = prior[source], current[source]
            old_board, new_board = (graph.object(row.get("board")) or {} for row in (old, new))
            score = old_board.get("score")
            expected = score + (gain if seat == winner else 0) if natural(score) else None
            if (expected is None or not natural(new_board.get("score"))
                    or keys.key({**old_board, "score": expected}) != keys.key(new_board)
                    or keys.key({**old, "board": new.get("board")}) != keys.key(new)):
                raise ValueError(f"{label}: only the conquering seat's score may increase by the logged amount")
            scores.append({"score": {"seat": seat, "points": expected}})
            occupants = source_zone(graph, new_board, column, label).values()
            if any(str(card.get("type")).lower() not in ("unit", "gear") for card in occupants):
                raise ValueError(f"{label}: the Battlefield occupants need known card types")
            visible_units = [card for card in occupants if str(card.get("type")).lower() == "unit"]
            codes = [catalog.identify(card) or token_code(catalog, card) for card in visible_units]
            if (bool(codes) != (seat == winner) or None in codes
                    or any(card.get("hidden", False) for card in visible_units)):
                raise ValueError(f"{label}: the visible Units must identify an uncontested conquering seat")
            units.append({"battlefieldUnits": {**field, "controller": seat,
                                               "cards": [{"code": code} for code in codes]}})
        facts = [*scores, {"battlefieldControl": {**field, "controller": winner}}, *units]
        events = [{"battlefieldConquered": {**field, "seat": winner}},
                  {"pointsGained": {"seat": winner, "points": gain}}]
        report.append({"frames": [position], "source": label, "answers": [], "facts": facts, "events": events})
    return report


def check_death_annotations(graph: ReplayGraph, keys: TimelineKeys, before: dict, after: dict,
                            removed: set[str], label: str) -> None:
    old_arrows, new_arrows = (graph.object(state.get("targetArrowsByPlayer")) or {} for state in (before, after))
    if keys.key(old_arrows) == keys.key(new_arrows) and keys.key(before.get("chainEntries")) == keys.key(after.get("chainEntries")):
        return
    surviving, cleared_chain = {}, set()
    for actor, refs in old_arrows.items():
        arrows = graph.array(refs)
        if arrows is None:
            raise ValueError(f"{label}: the source target arrows must identify their targets")
        keep = []
        for ref in arrows:
            arrow = graph.object(ref) or {}
            target = arrow.get("targetCardId")
            if arrow.get("targetAnchor") == "board" and isinstance(target, str) and target in removed:
                identity = arrow.get("sourceCardId")
                if arrow.get("sourceAnchor") == "chain" and isinstance(identity, str):
                    cleared_chain.add(identity)
            else:
                keep.append(ref)
        if keep:
            surviving[actor] = keep
    if keys.key(surviving) != keys.key(new_arrows):
        raise ValueError(f"{label}: the source may only clear arrows to the removed Units")
    old_chain, new_chain = (graph.array(state.get("chainEntries")) or [] for state in (before, after))
    if len(old_chain) != len(new_chain):
        raise ValueError(f"{label}: the Trash move must preserve the Chain items")
    for old_ref, new_ref in zip(old_chain, new_chain, strict=True):
        if keys.key(old_ref) == keys.key(new_ref):
            continue
        old = graph.object(old_ref) or {}
        identity = old.get("id")
        if (not isinstance(identity, str) or identity not in cleared_chain
                or old.get("passesShowdownFocusOnResolution") is not True
                or keys.key({**old, "passesShowdownFocusOnResolution": False}) != keys.key(new_ref)):
            raise ValueError(f"{label}: the Trash move must preserve the Chain items")


def battlefield_death_frame(graph: ReplayGraph, frames: list, position: int, seats: dict[int, int],
                            lanes: dict[str, int], catalog: ObservationCardCatalog,
                            keys: TimelineKeys) -> tuple[str, int, list[dict]]:
    label = f"RiftAtlas Battlefield deaths at frame {position}"
    frame = graph.object(frames[position]) or {}
    actor = frame.get("actorPlayerId")
    before, after = (frame_state(graph, frames, i) for i in (position - 1, position))
    players, updated = (seat_players(graph, state) for state in (before, after))
    mapped = mapped_player_ids(players, seats)
    turn = before.get("turnNumber")
    annotations = {"log", "updatedAt", "players", "targetArrowsByPlayer", "chainEntries"}
    if (frame.get("actionType") != "move_cards_to_trash_batch" or not isinstance(actor, str) or actor not in mapped
            or set(players) != set(seats) or set(updated) != set(seats) or len(mapped) != len(seats)
            or not natural(turn) or (before.get("phase"), before.get("activeTurnStep")) != ("in_game", "main")
            or keys.key({k: v for k, v in before.items() if k not in annotations})
            != keys.key({k: v for k, v in after.items() if k not in annotations})):
        raise ValueError(f"{label}: expected a Trash move that preserves the source turn and timing")
    seat = mapped[actor]
    source = next(owner for owner, target in seats.items() if target == seat)
    old, new = (recorded_board(graph, state, label) for state in (before, after))
    lost = {identity: old[identity] for identity in old.keys() - new.keys()}
    columns = {column for _, column, _ in lost.values()}
    if (len(columns) != 1 or not new.keys() <= old.keys()
            or any(owner != source or not visible_card_type(card, "unit") for owner, _, card in lost.values())):
        raise ValueError(f"{label}: the frame must remove only visible Units from one Battlefield")
    [column] = columns
    for identity, actual in new.items():
        if old[identity] == actual:
            continue
        owner, site, previous = old[identity]
        host = previous.get("attachedToCardId")
        card = actual[2]
        if (not isinstance(host, str) or host not in lost or not visible_card_type(previous, "gear")
                or (owner, site) != actual[:2] or card.get("attachedToCardId") is not None
                or {k: v for k, v in previous.items() if k != "attachedToCardId"}
                != {k: v for k, v in card.items() if k != "attachedToCardId"}):
            raise ValueError(f"{label}: only Gear detached from a removed Unit may change on the Board")
    check_death_annotations(graph, keys, before, after, set(lost), label)
    if column not in lanes:
        raise ValueError(f"{label}: the Battlefield column needs a source owner mapping")
    field, name = selected_field(graph, players, seats, lanes[column], catalog, label)
    old_board, new_board = (graph.object(rows[source].get("board")) or {} for rows in (players, updated))
    prior, trash = (source_zone(graph, board, "trash", label) for board in (old_board, new_board))
    incoming, deaths, names = set(), [], Counter()
    for identity, (_, _, card) in lost.items():
        token = token_code(catalog, card)
        code = token or catalog.identify(card)
        title = card.get("name")
        if code is None or not isinstance(title, str):
            raise ValueError(f"{label}: a removed Unit needs a catalog identity and name")
        if identity in trash:
            if identity in prior or not visible_card_type(trash[identity], "unit") or (
                    catalog.identify(trash[identity]) or token_code(catalog, trash[identity])) != code:
                raise ValueError(f"{label}: the same identified Unit must arrive in Trash")
            incoming.add(identity)
        elif token is None:
            raise ValueError(f"{label}: a physical Unit must appear in Trash")
        names[title] += 1
        deaths.append({"battlefieldUnitDied": {**field, "controller": {"n": seat}, "card": {"code": code}}})
    if trash.keys() - prior.keys() != incoming or any(trash.get(k) != v for k, v in prior.items()):
        raise ValueError(f"{label}: the frame must preserve the other Trash cards")
    for player in players:
        old_player, new_player = players[player], updated[player]
        old_b, new_b = (graph.object(row.get("board")) or {} for row in (old_player, new_player))
        expected = old_b
        if player == source:
            changed = (column, "trash")
            expected = {k: v for k, v in old_b.items() if k not in changed}
            expected.update({k: new_b[k] for k in changed if k in new_b})
        if (keys.key(expected) != keys.key(new_b)
                or keys.key({**old_player, "board": new_player.get("board")}) != keys.key(new_player)):
            raise ValueError(f"{label}: the frame must leave the other player fields and zones unchanged")
    found = Counter()
    for log in actor_log_messages(graph, actor, before, after, "trash"):
        match = re.fullmatch(rf".+ moved (.+) from {re.escape(name)} to trash\.", log) if isinstance(log, str) else None
        if match is None:
            raise ValueError(f"{label}: the Trash log must name each removed Unit and its Battlefield")
        found[match[1]] += 1
    if found != names:
        raise ValueError(f"{label}: the Trash log must identify all removed Units, including copies")
    return column, turn, sorted(deaths, key=lambda death: death["battlefieldUnitDied"]["card"]["code"])


def extract_battlefield_deaths(raw: object, anchors: object) -> list[dict]:
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if not isinstance(anchors, dict):
        raise ValueError("the alignment must be a JSON object")
    seats = source_seats(anchors)
    lanes = source_battlefield_zones(anchors, seats)
    requests = anchors.get("deaths")
    if not isinstance(requests, list) or not requests:
        raise ValueError("the alignment needs at least one group of Battlefield deaths")
    catalog, keys = observation_card_catalog(), TimelineKeys(graph)
    report, used = [], set()
    for request in requests:
        indices = request.get("frames") if isinstance(request, dict) else None
        if (not isinstance(indices, list) or not indices or not all(natural(i) and 0 < i < len(frames) for i in indices)
                or indices != list(range(indices[0], indices[-1] + 1)) or used.intersection(indices)):
            raise ValueError("Battlefield death groups need distinct consecutive frames")
        used.update(indices)
        seen, events = set(), []
        for index in indices:
            column, turn, victims = battlefield_death_frame(graph, frames, index, seats, lanes, catalog, keys)
            seen.add((column, turn))
            events.extend(victims)
        if len(seen) != 1:
            raise ValueError("one group of deaths must use the same Battlefield and turn")
        report.append({"frames": indices, "source": f"RiftAtlas Battlefield deaths at frames {indices[0]}–{indices[-1]}",
                       "answers": [], "facts": [], "deaths": events})
    return report


def compose_answers(value: object, label: str) -> list[dict]:
    if (not isinstance(value, list) or any(not isinstance(answer, dict) or len(answer) != 1
                                          or "unknown" in answer for answer in value)):
        raise ValueError(f"{label}: expected an array of replay answers; use a gap segment for an unknown answer")
    return value


def compose_segment(raw: object, anchors: dict, segment: dict) -> tuple[int | None, int | None, dict]:
    kind = segment.get("kind")
    if kind in ("actions", "gap"):
        return segment.get("firstFrame"), segment.get("lastFrame"), {}
    extractors = {
        "unit": ("plays", extract_paid_units), "spell": ("plays", extract_paid_spells),
        "move": ("moves", extract_standard_moves), "hide": ("plays", extract_hides),
        "equip": ("plays", extract_equips), "endTurn": ("turns", extract_end_turns),
        "priority": ("transitions", extract_priority_transitions),
        "conquer": ("conquests", extract_conquests),
        "battlefieldDeaths": ("deaths", extract_battlefield_deaths),
    }
    if not isinstance(kind, str) or kind not in extractors or not isinstance(alignment := segment.get("alignment"), dict):
        raise ValueError("each source segment needs a supported kind and its alignment or frame range")
    key, extract = extractors[kind]
    [report] = extract(raw, {**anchors, key: [alignment]})
    if "frames" in report:
        first, last = report["frames"][0], report["frames"][-1]
    else:
        first = report["paymentFrame"]
        last = (max([report["declarationFrame"], *alignment.get("targetFrames", [])]) if kind == "spell"
                else report.get("settledFrame", report["placementFrame"]))
    declared_last = segment.get("lastFrame", last)
    if not natural(declared_last) or declared_last < last:
        raise ValueError(f"the {kind} segment must include all extracted frames through {last}")
    return first, declared_last, report


def compose_observed_game(raw: object, anchors: object) -> dict:
    script = extract_observed_opening(raw, anchors)
    graph = ReplayGraph(raw)
    frames = graph.frames()
    if any((graph.object(ref) or {}).get("actionType") in ("rewind_last_action", "forward_last_rewind") for ref in frames):
        raise ValueError("compose needs the retained timeline after applying source Rewind and Forward")
    segments = anchors.get("segments")
    if not isinstance(segments, list) or any(not isinstance(segment, dict) for segment in segments):
        raise ValueError("the alignment needs a segments array")
    opening_end = anchors["playFrame"]
    seats = source_seats(anchors)
    catalog = observation_card_catalog()
    answers, observations, mapping, gaps = script["answers"], [], [], []
    boundaries, death_checks = {}, []

    def observe(checkpoint, source, facts):
        if facts:
            observations.append({"checkpoint": checkpoint, "source": source, "facts": facts})

    def source_range(first, last, kind, before):
        mapping.append({"firstFrame": first, "lastFrame": last, "kind": kind,
                        "beforeCheckpoint": before, "afterCheckpoint": len(answers)})
        if kind != "gap":
            boundaries[last] = len(answers)

    def gap(first, last, description, candidates):
        before = len(answers)
        answers.append({"unknown": {"description": f"RiftAtlas frames {first}–{last}: {description}"}})
        if candidates:
            gaps.append({"answer": len(answers), "candidates": candidates})
        source_range(first, last, "gap", before)

    source_range(anchors["openingFrame"], opening_end, "opening", 0)
    next_frame = opening_end + 1
    resolved = []
    for segment in segments:
        start, end, report = compose_segment(raw, anchors, segment)
        if not natural(start) or not natural(end) or not opening_end < start <= end < len(frames):
            raise ValueError("a segment's frame range must be within the source and after the opening")
        resolved.append((start, end, segment, report))

    for start, end, segment, report in sorted(resolved, key=lambda item: item[0]):
        if start < next_frame:
            raise ValueError(f"source segment starting at frame {start} overlaps an earlier segment")
        if start > next_frame:
            gap(next_frame, start - 1, "no replay answers aligned", [])
        next_frame = end + 1
        before = len(answers)
        kind = segment["kind"]
        label = f"RiftAtlas frames {start}–{end}"
        if kind == "gap":
            desc = segment.get("description")
            if not isinstance(desc, str) or not desc.strip():
                raise ValueError(f"{label}: a gap must describe the missing answer")
            gap(start, end, desc, compose_answers(segment.get("candidates", []), label))
            continue
        checks = segment.get("checks", [])
        if not isinstance(checks, list):
            raise ValueError(f"{label}: checks must be an array")
        if kind == "actions":
            manual = compose_answers(segment.get("answers"), label)
            if not manual and not checks:
                raise ValueError(f"{label}: an actions segment needs answers or source checks")
            answers.extend(manual)
        else:
            settle = compose_answers(segment.get("settle", []), label)
            triggers = compose_answers(segment.get("triggerAnswers", []), label)
            observe(before, f"RiftAtlas frame {start - 1}", report.get("beforeFacts", []))
            answers.extend(report["answers"])
            answers.extend(settle)
            facts = report["facts"]
            if deaths := report.get("deaths"):
                after_frame = segment["alignment"].get("afterFrame")
                checked_at = segment["alignment"].get("checkedAtFrame", end)
                if not natural(after_frame) or after_frame >= start or not natural(checked_at) or checked_at < end:
                    raise ValueError(f"{label}: a death observation needs an earlier afterFrame and a closing checkedAtFrame")
                death_checks.append((report["source"], after_frame, checked_at, deaths))
            if events := report.get("events"):
                after_frame = segment["alignment"].get("afterFrame")
                earlier = boundaries.get(after_frame) if natural(after_frame) else None
                if earlier is None or earlier >= len(answers):
                    raise ValueError(f"{label}: afterFrame must close an earlier aligned segment before the event checkpoint")
                facts = [*facts, {"eventsAcrossAnswers": {"afterCheckpoint": earlier, "events": events}}]
            observe(len(answers), report.get("source", label), facts)
            answers.extend(triggers)
            observe(len(answers), report.get("source", label), report.get("postTriggerFacts", []))
        for check in checks:
            if not isinstance(check, dict):
                raise ValueError(f"{label}: each check needs a source frame and local answer offset")
            frame, after = check.get("frame"), check.get("after")
            if not natural(frame) or not start <= frame <= end or not natural(after) or before + after > len(answers):
                raise ValueError(f"{label}: the check must be inside the segment's frame and answer range")
            facts = frame_facts(graph, frame_state(graph, frames, frame), seats, catalog, check.get("deckOrders", []))
            if "only" in check:
                names = check["only"]
                available = {name for fact in facts for name in fact}
                if not isinstance(names, list) or not names or any(not isinstance(name, str) or name not in available for name in names):
                    raise ValueError(f"{label}: every requested fact must be observable at source frame {frame}")
                facts = [fact for fact in facts if any(name in names for name in fact)]
            if not facts:
                raise ValueError(f"{label}: source frame {frame} has no supported observations")
            observe(before + after, f"RiftAtlas frame {frame}", facts)
        source_range(start, end, kind, before)

    if next_frame < len(frames):
        gap(next_frame, len(frames) - 1, "no replay answers aligned", [])
    death_windows = {}
    for label, earlier, later, deaths in death_checks:
        start, end = boundaries.get(earlier), boundaries.get(later)
        if start is None or end is None or start >= end:
            raise ValueError(f"{label}: the death observation must span aligned boundaries and at least one answer")
        for identity in {json.dumps(record, sort_keys=True) for record in deaths}:
            spans = death_windows.setdefault(identity, [])
            if any(start < prior_end and prior_start < end for prior_start, prior_end in spans):
                raise ValueError(f"{label}: group repeated copies in one death observation or use separate answer windows")
            spans.append((start, end))
        observe(end, label, [{"eventsAcrossAnswersUnordered": {"afterCheckpoint": start, "events": deaths}}])
    return {**script, "observations": observations, "sourceSegments": mapping, "gapCandidates": gaps}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="local History & Replays JSON file")
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--observations", type=Path, metavar="ALIGNMENT.json",
                         help="extract observations using the given seat and checkpoint mapping")
    options.add_argument("--shuffle-candidates", type=Path, metavar="ALIGNMENT.json",
                         help="extract gap evidence from paired snapshots of a shuffled deck")
    options.add_argument("--mulligan-answers", type=Path, metavar="ALIGNMENT.json",
                         help="extract mulligan answers from a confirmed opening and first turn")
    options.add_argument("--observed-opening", type=Path, metavar="ALIGNMENT.json",
                         help="export an identified Duel opening and its mulligan answers")
    options.add_argument("--compose", type=Path, metavar="ALIGNMENT.json",
                         help="assemble an observed Duel, source checks and explicit gaps")
    options.add_argument("--paid-unit-answers", type=Path, metavar="ALIGNMENT.json",
                         help="extract Rune payments and a Unit placed at Base or a Battlefield")
    options.add_argument("--paid-spell-answers", type=Path, metavar="ALIGNMENT.json",
                         help="extract a funded Spell from hand, including observed Gold and Exhaust discounts")
    options.add_argument("--hide-answers", type=Path, metavar="ALIGNMENT.json",
                         help="extract a paid Hide and an optional immediate correction of the hidden card")
    options.add_argument("--move-answers", type=Path, metavar="ALIGNMENT.json",
                         help="extract a single Standard Move or Units traveling together")
    options.add_argument("--equip-answers", type=Path, metavar="ALIGNMENT.json",
                         help="extract a recorded Rune-powered Equip and its attachment")
    options.add_argument("--end-turn-answers", type=Path, metavar="ALIGNMENT.json",
                         help="extract a recorded End Turn and the next active seat")
    options.add_argument("--priority-answers", type=Path, metavar="ALIGNMENT.json",
                         help="extract recorded Showdown passes and visible Chain resolutions")
    options.add_argument("--conquer-observations", type=Path, metavar="ALIGNMENT.json",
                         help="extract recorded Conquer control, points and surviving Units")
    options.add_argument("--battlefield-deaths", type=Path, metavar="ALIGNMENT.json",
                         help="extract recorded Units removed from a Battlefield into Trash")
    options.add_argument("--timeline", action="store_true", help="trace the source's Rewind and Forward frames")
    options.add_argument("--retained-replay", action="store_true", help="export the replay after applying Rewind and Forward")
    parser.add_argument("--manual-restorations", type=Path, metavar="ALIGNMENT.json",
                        help="validate aligned manual Board restorations with --timeline or --retained-replay")
    args = parser.parse_args()
    if args.manual_restorations is not None and not (args.timeline or args.retained_replay):
        parser.error("--manual-restorations requires --timeline or --retained-replay")
    try:
        raw = json.loads(args.input.read_text(encoding="utf-8"))
        if args.observations is not None:
            anchors = json.loads(args.observations.read_text(encoding="utf-8"))
            report = extract_observations(raw, anchors)
        elif args.shuffle_candidates is not None:
            anchors = json.loads(args.shuffle_candidates.read_text(encoding="utf-8"))
            report = extract_shuffle_candidates(raw, anchors)
        elif args.mulligan_answers is not None:
            anchors = json.loads(args.mulligan_answers.read_text(encoding="utf-8"))
            report = extract_mulligan_answers(raw, anchors)
        elif args.observed_opening is not None:
            anchors = json.loads(args.observed_opening.read_text(encoding="utf-8"))
            report = extract_observed_opening(raw, anchors)
        elif args.compose is not None:
            anchors = json.loads(args.compose.read_text(encoding="utf-8"))
            report = compose_observed_game(raw, anchors)
        elif args.paid_unit_answers is not None:
            anchors = json.loads(args.paid_unit_answers.read_text(encoding="utf-8"))
            report = extract_paid_units(raw, anchors)
        elif args.paid_spell_answers is not None:
            anchors = json.loads(args.paid_spell_answers.read_text(encoding="utf-8"))
            report = extract_paid_spells(raw, anchors)
        elif args.hide_answers is not None:
            anchors = json.loads(args.hide_answers.read_text(encoding="utf-8"))
            report = extract_hides(raw, anchors)
        elif args.move_answers is not None:
            anchors = json.loads(args.move_answers.read_text(encoding="utf-8"))
            report = extract_standard_moves(raw, anchors)
        elif args.equip_answers is not None:
            anchors = json.loads(args.equip_answers.read_text(encoding="utf-8"))
            report = extract_equips(raw, anchors)
        elif args.end_turn_answers is not None:
            anchors = json.loads(args.end_turn_answers.read_text(encoding="utf-8"))
            report = extract_end_turns(raw, anchors)
        elif args.priority_answers is not None:
            anchors = json.loads(args.priority_answers.read_text(encoding="utf-8"))
            report = extract_priority_transitions(raw, anchors)
        elif args.conquer_observations is not None:
            anchors = json.loads(args.conquer_observations.read_text(encoding="utf-8"))
            report = extract_conquests(raw, anchors)
        elif args.battlefield_deaths is not None:
            anchors = json.loads(args.battlefield_deaths.read_text(encoding="utf-8"))
            report = extract_battlefield_deaths(raw, anchors)
        elif args.timeline or args.retained_replay:
            graph = ReplayGraph(raw)
            timeline = audit_timeline(graph)
            if args.manual_restorations is not None:
                anchors = json.loads(args.manual_restorations.read_text(encoding="utf-8"))
                timeline = apply_manual_restorations(graph, timeline, anchors)
            report = retained_replay(graph, timeline) if args.retained_replay else timeline
        else:
            report = audit(raw)
    except (OSError, ValueError, RecursionError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
