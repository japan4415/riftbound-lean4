import unittest
from copy import deepcopy

from audit_atlas_replay import (
    ReplayGraph, apply_manual_restorations, audit, audit_timeline, compose_observed_game,
    extract_battlefield_deaths, extract_conquests, extract_end_turns, extract_equips, extract_hides, extract_mulligan_answers, extract_observations,
    extract_observed_opening, extract_paid_spells, extract_paid_units, extract_priority_transitions,
    extract_shuffle_candidates, extract_standard_moves, retained_replay,
)


class AtlasReplayAuditTest(unittest.TestCase):
    def test_manual_restoration_removes_only_the_abandoned_frames_and_logs(self):
        first = {"id": "first", "exhausted": False}
        second = {"id": "second", "exhausted": False}
        initial = {"base": [first, second], "battlefieldA": [], "hand": [], "score": 3, "trash": []}
        moved = {**initial, "base": [second], "battlefieldA": [{**first, "exhausted": True}]}
        restored = {**initial, "base": [second, first]}

        def entry(identity, kind):
            return {"id": identity, "actionKind": kind, "authorPlayerId": "actor"}

        turn = entry("earlier", "turn")
        out = entry("temporary", "board")
        undo = entry("return", "board")
        done = entry("retained", "resource")

        def frame(index, action, board, log):
            return {"index": index, "actionType": action, "actorPlayerId": "actor", "state": {
                "players": [{"id": "actor", "seat": 0, "board": board},
                            {"id": "opponent", "seat": 1, "board": {"score": 4}}],
                "log": log, "phase": "in_game", "activeTurnStep": "main", "activeTurnPlayerId": "actor",
                "turnNumber": 7, "chainEntries": [], "updatedAt": index,
            }}

        frames = [
            frame(0, "earlier", initial, [turn]), frame(1, "move_card", moved, [out, turn]),
            frame(2, "move_card", restored, [undo, out, turn]),
            frame(3, "payment_batch", restored, [done, undo, out, turn]),
        ]
        anchors = {"restorations": [{"firstFrame": 1, "lastFrame": 2}]}
        nodes = []

        def pack(value):
            if isinstance(value, dict):
                node = ["o", [[key, pack(item)] for key, item in value.items()]]
            elif isinstance(value, list):
                node = ["a", [pack(item) for item in value]]
            else:
                return value
            nodes.append(node)
            return {"r": len(nodes) - 1}

        plain = ReplayGraph({"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}})
        packed = ReplayGraph({"format": "riftatlas-replay", "version": 2, "nodes": nodes, "root": pack({"frames": frames})})
        for source in (plain, packed):
            report = apply_manual_restorations(source, audit_timeline(source), anchors)
            self.assertEqual(report["retainedFrames"], [0, 3])
            self.assertEqual(report["discardedFrames"], [1, 2])
            self.assertEqual(report["manualRestorations"], [
                {"firstFrame": 1, "lastFrame": 2, "restoredFrame": 0, "discardedLogIds": ["return", "temporary"]}])
            projected = ReplayGraph(retained_replay(source, report))
            first_frame, last_frame = (projected.object(ref) for ref in projected.frames())
            self.assertEqual((first_frame["index"], last_frame["index"]), (0, 3))
            state = projected.object(last_frame["state"])
            self.assertEqual([projected.object(ref)["id"] for ref in projected.array(state["log"])], ["retained", "earlier"])
        self.assertEqual([item["id"] for item in frames[-1]["state"]["log"]], ["retained", "return", "temporary", "earlier"])

        moved["hand"] = [{"id": "unobserved"}]
        with self.assertRaisesRegex(ValueError, "outside the actor's public Board"):
            apply_manual_restorations(plain, audit_timeline(plain), anchors)
        moved["hand"] = []
        moved["battlefieldA"][0]["hidden"] = True
        with self.assertRaisesRegex(ValueError, "outside the actor's public Board"):
            apply_manual_restorations(plain, audit_timeline(plain), anchors)
        del moved["battlefieldA"][0]["hidden"]
        out["actionKind"] = "draw"
        with self.assertRaisesRegex(ValueError, "unrelated log entry"):
            apply_manual_restorations(plain, audit_timeline(plain), anchors)
        out["actionKind"] = "board"
        restored["base"] = [second, {**first, "exhausted": True}]
        with self.assertRaisesRegex(ValueError, "restore the same occupants and state"):
            apply_manual_restorations(plain, audit_timeline(plain), anchors)

    def test_timeline_restores_groups_and_projects_both_source_formats(self):
        def frame(action, score, log, **state):
            return {"index": len(frames), "actionType": action, "state": {
                "turnNumber": 4, "score": score, "log": [
                    {"id": identity, "actionKind": kind} for identity, kind in log
                ], "updatedAt": len(frames), **state,
            }}

        start = ("start", "turn")
        advance = ("score", "score")
        focus = ("focus", "battle")
        frames = []
        frames.append(frame("earlier", 0, [start]))
        frames.append(frame("score", 1, [advance, start]))
        frames.append(frame("pass", 1, [focus, advance, start]))
        frames.append(frame("play", 3, [("abandoned", "board"), focus, advance, start], hidden="abandoned card"))
        frames.append(frame("rewind_last_action", 1, [("undo1", "rewind"), focus, advance]))
        frames.append(frame("rewind_last_action", 0, [("undo2", "rewind"), start]))
        frames.append(frame("forward_last_rewind", 1, [("forward1", "forward"), ("undo1", "rewind"), focus, advance]))
        frames.append(frame("play", 2, [("retained", "board"), ("forward1", "forward"), focus, advance]))
        replay = {"frames": frames}
        plain = {"format": "riftatlas-replay", "version": 1, "replay": replay}
        nodes = []

        def pack(value):
            if isinstance(value, list):
                node = ["a", [pack(item) for item in value]]
            elif isinstance(value, dict):
                node = ["o", [[name, pack(field)] for name, field in value.items()]]
            else:
                return value
            ref = {"r": len(nodes)}
            nodes.append(node)
            return ref

        root = pack(replay)
        packed = {"format": "riftatlas-replay", "version": 2, "nodes": nodes, "root": root}
        for source in (plain, packed):
            with self.subTest(version=source["version"]):
                graph = ReplayGraph(source)
                report = audit_timeline(graph)
                self.assertIsNone(report["unresolved"])
                self.assertEqual(report["resolvedThrough"], 7)
                self.assertEqual(report["retainedFrames"], [0, 1, 2, 7])
                self.assertEqual(report["discardedFrames"], [3])
                self.assertEqual([(row["restoredFrame"], row["affectedFrames"]) for row in report["transitions"]],
                                 [(2, [3]), (0, [1, 2]), (2, [1, 2])])
                retained = retained_replay(graph, report)
                projected = ReplayGraph(retained)
                self.assertEqual([projected.object(ref)["index"] for ref in projected.frames()], [0, 1, 2, 7])
                self.assertEqual(audit_timeline(projected)["retainedFrames"], [0, 1, 2, 3])
                self.assertNotIn("abandoned card", repr(retained))

    def test_timeline_keeps_ambiguity_and_rejects_forward_after_a_fork(self):
        def frame(action, position):
            return {"actionType": action, "state": {"position": position, "log": []}}

        frames = [frame("opening", 0), frame("first", 1), frame("second", 1), frame("advance", 2),
                  frame("rewind_last_action", 1)]
        graph = ReplayGraph({"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}})
        report = audit_timeline(graph)
        self.assertEqual(report["unresolved"], {"sourceFrame": 4, "operation": "rewind", "candidates": [1, 2]})
        self.assertEqual(report["resolvedThrough"], 3)
        self.assertEqual(report["discardedFrames"], [])
        with self.assertRaisesRegex(ValueError, "frame 4 has no uniquely supported restoration"):
            retained_replay(graph, report)

        frames[:] = [frame("opening", 0), frame("advance", 1), frame("rewind_last_action", 0),
                     frame("fork", 2), frame("forward_last_rewind", 1)]
        report = audit_timeline(graph)
        self.assertEqual(report["unresolved"], {"sourceFrame": 4, "operation": "forward", "candidates": []})
        self.assertEqual(report["retainedFrames"], [0, 3])

    def test_opening_counts_shared_and_masked_entries_without_emitting_private_data(self):
        replay = {
            "format": "riftatlas-replay",
            "version": 2,
            "nodes": [
                ["o", [["frames", {"r": 1}], ["unusedCycle", {"r": 0}]]],
                ["a", [None, {"state": {"r": 2}}, {"state": {"r": 3}}]],
                ["o", [["phase", "mulligan"], ["players", {"r": 4}]]],
                ["o", [["phase", "in_game"], ["players", {"r": 4}]]],
                ["a", [
                    {"seat": 1, "name": "hidden name", "board": {
                        "hand": ["__hidden_zone__"], "deck": [], "runeDeck": None,
                    }},
                    {"seat": 0, "name": "visible name", "registeredDeck": {"raw": "private deck text"},
                     "board": {"hand": {"r": 5}, "deck": {"r": 6}, "runeDeck": []}},
                ]],
                ["a", [{"r": 7}]],
                ["a", [{"r": 7}, {"id": "__hidden_zone__", "cardCode": "__hidden_zone__"}]],
                ["o", [["id", "unprinted id"], ["cardCode", "TEST-101"]]],
            ],
            "root": {"r": 0},
        }
        self.assertEqual(audit(replay), {
            "sourceVersion": 2,
            "sourceFrames": 3,
            "sourceFramesWithState": 2,
            "firstMulliganFrame": 1,
            "firstInGameFrame": 2,
            "hasFinalOutcome": False,
            "seats": [
                {"seat": 0, "hasDeckListText": True, "mulliganZones": {
                    "hand": {"entries": 1, "withCardCode": 1},
                    "mainDeck": {"entries": 2, "withCardCode": 1},
                    "runeDeck": {"entries": 0, "withCardCode": 0},
                }},
                {"seat": 1, "hasDeckListText": False, "mulliganZones": {
                    "hand": {"entries": 1, "withCardCode": 0},
                    "mainDeck": {"entries": 0, "withCardCode": 0},
                    "runeDeck": None,
                }},
            ],
        })

    def test_capture_that_starts_in_play_leaves_the_opening_unknown(self):
        result = audit({
            "format": "riftatlas-replay",
            "nodes": [["o", [["frames", [
                {"state": {"phase": "in_game", "players": [{"seat": 0}]}},
                {"state": {"phase": "mulligan", "players": [
                    {"seat": 0, "decklistRaw": "imported list", "board": {"hand": []}},
                ], "gameOutcome": {"winnerPlayerIds": ["private id"]}}},
            ]]]]],
            "root": {"r": 0},
        })
        self.assertIsNone(result["firstMulliganFrame"])
        self.assertEqual(result["firstInGameFrame"], 0)
        self.assertTrue(result["hasFinalOutcome"])
        self.assertEqual(result["seats"], [
            {"seat": 0, "hasDeckListText": True,
             "mulliganZones": {"hand": None, "mainDeck": None, "runeDeck": None}},
        ])

    def test_same_format_tag_does_not_confuse_patch_exports_with_native_frames(self):
        with self.assertRaisesRegex(ValueError, "expected nodes and root or a plain version-1 replay"):
            audit({"format": "riftatlas-replay", "version": 1, "commits": [], "origin": {}})

    def test_invalid_references_do_not_alias_valid_nodes(self):
        for invalid in (-1, 1, False, "0"):
            with self.subTest(invalid=invalid):
                with self.assertRaisesRegex(ValueError, "invalid replay node reference"):
                    audit({"format": "riftatlas-replay", "nodes": [["o", []]], "root": {"r": invalid}})

    def test_no_state_is_an_error(self):
        replay = {
            "format": "riftatlas-replay",
            "nodes": [["o", [["frames", [None]]]]],
            "root": {"r": 0},
        }
        with self.assertRaisesRegex(ValueError, "no source frames with state"):
            audit(replay)

    def test_observations_keep_explicit_alignment_and_skip_uncertain_counts(self):
        card = {"id": "seat-private-id", "cardCode": "TEST-101"}
        replay = {
            "format": "riftatlas-replay",
            "nodes": [["o", [["frames", [
                None,
                {"state": {"players": [
                    {"seat": 4, "board": {"score": 0, "hand": [card, {**card, "id": "second-id"}],
                                          "deck": [card, card], "runeDeck": []}},
                    {"seat": 7, "board": {"score": 2, "hand": [card, "__hidden_zone__"]}},
                ]}},
            ]]]]],
            "root": {"r": 0},
        }
        anchors = {
            "seats": [{"source": 4, "target": 1}, {"source": 7, "target": 0}],
            "frames": [{"frame": 1, "checkpoint": 9, "through": 12}],
        }
        self.assertEqual(extract_observations(replay, anchors), {"observations": [{
            "checkpoint": 9,
            "through": 12,
            "source": "RiftAtlas frame 1",
            "facts": [
                {"score": {"seat": {"n": 1}, "points": 0}},
                {"zoneCount": {"zone": {"player": {"p": {"n": 1}, "k": "hand"}}, "count": 2}},
                {"score": {"seat": {"n": 0}, "points": 2}},
            ],
        }]})
        for bad, diagnostic in [
            ({**anchors, "frames": [{"frame": 0, "checkpoint": 9}]}, "frame 0 has no state"),
            ({**anchors, "frames": [{"frame": 1, "checkpoint": 9, "through": 8}]}, "valid checkpoint"),
            ({**anchors, "seats": [{"source": 4, "target": 0}, {"source": 7, "target": 0}]}, "one-to-one"),
            ({**anchors, "seats": [{"source": 9, "target": 0}]}, "mapped source seat is absent"),
        ]:
            with self.subTest(diagnostic=diagnostic), self.assertRaisesRegex(ValueError, diagnostic):
                extract_observations(replay, bad)

    def test_observations_retain_only_confirmed_public_faces_and_player_ids(self):
        rune = {"id": "r1", "cardCode": "OGN-042", "exhausted": False}
        state = {"phase": "in_game", "activeTurnPlayerId": "left", "gameOutcome": {"winnerPlayerIds": ["left"]},
                 "players": [
                     {"seat": 4, "id": "left", "board": {
                         "score": 5, "legendXp": 0,
                         "base": [{"id": "unit", "cardCode": "UNL-220"}, {"id": "copy", "cardCode": "OGN-013"},
                                  {"id": "hidden", "cardCode": "OGN-001", "hidden": True},
                                  {"id": "ambiguous", "cardCode": "OGN-001"},
                                  {"id": "ambiguous", "cardCode": "OGN-013"},
                                  {"id": "foreign", "cardCode": "MISSING-001"}],
                         "trash": {"id": "discarded", "cardCode": "OGN-001"},
                         "runeArea": [rune, {**rune, "id": "r2", "exhausted": True}],
                     }},
                     {"seat": 7, "id": "right", "board": {
                         "score": 2, "legendXp": False, "base": [], "trash": ["__hidden_zone__"],
                         "runeArea": [rune, {"id": "unknown-readiness", "cardCode": "OGN-042"}],
                     }},
                 ]}
        replay = {"format": "riftatlas-replay", "nodes": [["o", [["frames", [{"state": state}]]]]],
                  "root": {"r": 0}}
        anchors = {"seats": [{"source": 4, "target": 1}, {"source": 7, "target": 0}],
                   "frames": [{"frame": 0, "checkpoint": 8}]}
        facts = extract_observations(replay, anchors)["observations"][0]["facts"]
        self.assertEqual(facts, [
            {"score": {"seat": {"n": 1}, "points": 5}},
            {"xp": {"seat": {"n": 1}, "amount": 0}},
            {"zoneContains": {"zone": {"player": {"p": {"n": 1}, "k": "base"}},
                              "cards": [{"code": "OGN-013"}, {"code": "OGN-013"}]}},
            {"zoneContains": {"zone": {"player": {"p": {"n": 1}, "k": "trash"}}, "cards": [{"code": "OGN-001"}]}},
            {"runeStates": {"seat": {"n": 1}, "runes": [
                {"card": {"code": "OGN-042"}, "exhausted": False},
                {"card": {"code": "OGN-042"}, "exhausted": True},
            ]}},
            {"score": {"seat": {"n": 0}, "points": 2}},
            {"active": {"seat": {"n": 1}}},
            {"result": {"result": {"won": {"winners": [{"n": 1}]}}}},
        ])
        state["players"][1]["id"] = "left"
        self.assertEqual(extract_observations(replay, anchors)["observations"][0]["facts"], facts[:-2])
        state["players"][1]["id"] = "right"
        for winners in ([], ["left", "left"], ["outside"]):
            with self.subTest(winners=winners):
                state["gameOutcome"] = {"winnerPlayerIds": winners}
                self.assertEqual(extract_observations(replay, anchors)["observations"][0]["facts"], facts[:-1])

    def test_deck_orders_require_explicit_orientation_and_complete_faces(self):
        main = [{"id": "m1", "cardCode": "UNL-220"}, {"id": "m2", "cardCode": "OGN-001"}]
        runes = [{"id": "r1", "cardCode": "OGN-042"}, {"id": "r2", "cardCode": "OGN-089"}]
        board = {"deck": main, "runeDeck": runes}
        frame = {"state": {"players": [{"seat": 4, "board": board}]}}
        replay = {"format": "riftatlas-replay", "nodes": [["o", [["frames", [frame]]]]], "root": {"r": 0}}
        anchor = {"frame": 0, "checkpoint": 7}
        mapping = {"seats": [{"source": 4, "target": 1}], "frames": [anchor]}

        def facts():
            return extract_observations(replay, mapping)["observations"][0]["facts"]

        self.assertEqual([next(iter(fact)) for fact in facts()], ["zoneCount", "zoneCount"])
        orders = [{"source": 4, "zone": "mainDeck", "top": "last"},
                  {"source": 4, "zone": "runeDeck", "top": "first"}]
        anchor["deckOrders"] = orders
        self.assertEqual(facts()[-2:], [
            {"recordedDeckOrder": {"zone": {"player": {"p": {"n": 1}, "k": "mainDeck"}},
                                   "cards": [{"code": "OGN-001"}, {"code": "OGN-013"}], "offset": None}},
            {"recordedDeckOrder": {"zone": {"player": {"p": {"n": 1}, "k": "runeDeck"}},
                                   "cards": [{"code": "OGN-042"}, {"code": "OGN-089"}], "offset": None}},
        ])
        for request, diagnostic in [
            ([{"source": 4, "zone": "mainDeck"}], "explicit top"),
            ([{**orders[0], "zone": "hand"}], "Main Deck or Rune Deck"),
            ([orders[0], orders[0]], "requested more than once"),
        ]:
            anchor["deckOrders"] = request
            with self.subTest(diagnostic=diagnostic), self.assertRaisesRegex(ValueError, diagnostic):
                facts()
        anchor["deckOrders"] = orders
        for value in (None, [], [main[0], main[0]], [main[0], {**main[1], "hidden": True}],
                      [main[0], {**main[1], "cardCode": "UNKNOWN-001"}]):
            board["deck"] = value
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "no fully identified visible deck order"):
                facts()

    def test_frame_order_uses_source_positions_not_alignment_row_order(self):
        state = {"players": [{"seat": 4, "board": {"legendXp": 1}}]}
        replay = {"format": "riftatlas-replay", "nodes": [["o", [["frames", [{"state": state}, None,
                                                                             {"state": state}]]]]],
                  "root": {"r": 0}}
        anchors = {"seats": [{"source": 4, "target": 0}], "frames": [
            {"frame": 2, "checkpoint": 4, "through": 9}, {"frame": 0, "checkpoint": 3, "through": 10},
        ]}
        extracted = extract_observations(replay, anchors)["observations"]
        self.assertEqual([row["order"] for row in extracted], [
            {"stream": "RiftAtlas", "position": 2}, {"stream": "RiftAtlas", "position": 0},
        ])
        single = {**anchors, "frames": anchors["frames"][:1], "stream": "second recording"}
        [row] = extract_observations(replay, single)["observations"]
        self.assertEqual(row["order"], {"stream": "second recording", "position": 2})

    def test_partial_deck_order_keeps_masked_positions_in_both_directions(self):
        def card(identity, code="OGN-001", **face):
            return {"id": identity, "cardCode": code, **face}

        board = {"deck": [None, card("a", "UNL-220"), card("b"), card("c", hidden=True),
                          card("duplicate"), card("duplicate"), card("unresolved", "UNKNOWN-001"),
                          card("e", "OGN-030"), None]}
        frame = {"state": {"players": [{"seat": 4, "board": board}]}}
        replay = {"format": "riftatlas-replay", "nodes": [["o", [["frames", [frame]]]]], "root": {"r": 0}}
        request = {"source": 4, "zone": "mainDeck", "top": "first", "partial": True}
        alignment = {"seats": [{"source": 4, "target": 1}],
                     "frames": [{"frame": 0, "checkpoint": 7, "deckOrders": [request]}]}

        def slices():
            facts = extract_observations(replay, alignment)["observations"][0]["facts"]
            self.assertTrue(all("recordedDeckOrder" in fact for fact in facts))
            rows = [fact["recordedDeckOrder"] for fact in facts]
            self.assertTrue(all(row["zone"] == {"player": {"p": {"n": 1}, "k": "mainDeck"}}
                                for row in rows))
            return [(row["offset"], [card["code"] for card in row["cards"]]) for row in rows]

        self.assertEqual(slices(), [(1, ["OGN-013", "OGN-001"]), (7, ["OGN-030"])])
        request["top"] = "last"
        self.assertEqual(slices(), [(1, ["OGN-030"]), (6, ["OGN-001", "OGN-013"])])
        request["partial"] = 1
        with self.assertRaisesRegex(ValueError, "partial flag must be a boolean"):
            slices()
        request["partial"] = True
        board["deck"] = [None, card("unresolved", "UNKNOWN-001")]
        with self.assertRaisesRegex(ValueError, "no identified visible deck slots"):
            slices()

    def test_shuffle_candidates_match_individual_copies_across_frames(self):
        a, b = [{"id": key, "cardCode": "UNL-220"} for key in ("a", "b")]
        c = {"id": "c", "cardCode": "OGN-001"}
        d = {"id": "d", "cardCode": "OGN-030"}
        before = [a, b, None, d]
        after = [d, c, {**a, "cardCode": "OGN-013"}, None]
        players = [{"seat": 4, "id": "player", "board": {"deck": deck}} for deck in (before, after)]
        frames = [{"state": {"players": [player]}} for player in players]
        replay = {"format": "riftatlas-replay", "nodes": [["o", [["frames", frames]]]], "root": {"r": 0}}
        shuffle = {"answer": 7, "beforeFrame": 0, "afterFrame": 1, "source": 4,
                   "zone": "mainDeck", "top": "last", "maxCandidates": 2}
        anchors = {"seats": [{"source": 4, "target": 1}], "shuffles": [shuffle]}

        def candidates():
            return extract_shuffle_candidates(replay, anchors)

        self.assertEqual(candidates(), [{"answer": 7, "cardOrder": {
            "size": 4, "zone": {"player": {"p": {"n": 1}, "k": "mainDeck"}}, "maxCandidates": 2,
            "source": "RiftAtlas frames 0 and 1",
            "positions": [{"position": 1, "card": {"code": "OGN-013"}, "before": 3},
                          {"position": 2, "card": {"code": "OGN-001"}},
                          {"position": 3, "card": {"code": "OGN-030"}, "before": 0}],
        }}])
        after[2]["cardCode"] = "OGN-001"
        with self.assertRaisesRegex(ValueError, "same source identity"):
            candidates()
        after[2]["cardCode"] = "OGN-013"
        players[1]["id"] = "other"
        with self.assertRaisesRegex(ValueError, "changes the source player"):
            candidates()
        players[1]["id"] = "player"
        after.pop()
        with self.assertRaisesRegex(ValueError, "deck slot count"):
            candidates()

    def test_plain_version_one_uses_the_same_audit_and_observation_paths(self):
        frames = [
            {"state": {"phase": "in_game", "players": [
                {"seat": 0, "id": "left", "board": {"score": 0, "deck": [{"id": "__masked__", "r": 8}]}}
            ]}},
            {"state": {"phase": "in_game", "gameOutcome": {"winnerPlayerIds": ["left"]},
                       "players": [{"seat": 0, "id": "left", "board": {"legendXp": 2}}]}},
        ]
        plain = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        packed = {"format": "riftatlas-replay", "version": 1, "nodes": [["o", [["frames", frames]]]],
                  "root": {"r": 0}}
        anchors = {"seats": [{"source": 0, "target": 1}], "frames": [{"frame": 1, "checkpoint": 12}]}
        self.assertEqual(audit(plain), audit(packed))
        self.assertEqual(extract_observations(plain, anchors), extract_observations(packed, anchors))
        self.assertEqual(audit(plain)["firstInGameFrame"], 0)
        self.assertIsNone(audit(plain)["firstMulliganFrame"])
        self.assertTrue(audit(plain)["hasFinalOutcome"])
        for version in (True, 2):
            with self.subTest(version=version), self.assertRaisesRegex(ValueError, "expected nodes and root"):
                audit({**plain, "version": version})

    def test_opening_snapshot_uses_hand_permutations_and_recorded_deck_order(self):
        def card(key, code, **extra):
            return {"id": key, "cardCode": code, **extra}

        deck = [card("tail", "OGN-030"), card("top", "UNL-120A")]
        hand = [card("a", "RAD-086A"), card("b", "RAD-086a/167"),
                card("c", "OGN-001"), card("d", "OGN-001")]
        runes = [card("r1", "SFD-R06B", name="Order Rune", type="rune"),
                 card("r2", "UNL-R05A", name="Chaos Rune", type="rune")]
        opening = {"phase": "mulligan", "players": [{"seat": 4, "board": {
            "deck": deck, "hand": hand, "runeDeck": runes,
        }}]}
        raw = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": [
            {"state": {"phase": "first_player_choice"}}, {"state": opening}, {"state": opening},
        ]}}
        draw = {"answer": 1, "openingFrame": 1, "source": 4, "zone": "mainDeck", "top": "last"}
        rune_order = {**draw, "answer": 2, "zone": "runeDeck", "top": "first"}
        anchors = {"seats": [{"source": 4, "target": 1}], "shuffles": [draw, rune_order]}

        def candidate_orders(row):
            orders = [candidate["inferredChance"]["outcome"]["deckOrder"] for candidate in row["candidates"]]
            return [[card["code"] for card in order["cards"]] for order in orders]

        first, second = extract_shuffle_candidates(raw, anchors)
        options = candidate_orders(first)
        self.assertEqual(len(options), 6)
        self.assertEqual(len({tuple(codes) for codes in options}), 6)
        self.assertTrue(all(sorted(codes[:4]) == ["OGN-001"] * 2 + ["RAD-086"] * 2 and
                            codes[4:] == ["UNL-120", "OGN-030"] for codes in options))
        self.assertEqual(candidate_orders(second), [["OGN-214", "OGN-166"]])
        draw["maxCandidates"] = 5
        with self.assertRaisesRegex(ValueError, "more than 5 possible orders"):
            extract_shuffle_candidates(raw, anchors)
        del draw["maxCandidates"]
        draw["openingFrame"] = 2
        with self.assertRaisesRegex(ValueError, "after the first player choice"):
            extract_shuffle_candidates(raw, anchors)
        draw["openingFrame"] = 1
        hand[0]["id"] = deck[0]["id"]
        with self.assertRaisesRegex(ValueError, "repeats a card identity"):
            extract_shuffle_candidates(raw, anchors)

    def test_mulligan_export_uses_recorded_bottom_order_and_separates_turn_draw(self):
        def cards(prefix, codes):
            return [{"id": f"{prefix}-{i}", "cardCode": code} for i, code in enumerate(codes)]

        hand = cards("hand", ["OGN-001", "OGN-013", "OGN-030", "OGN-001"])
        deck = cards("deck", ["OGN-089", "OGN-013", "OGN-030", "OGN-013", "OGN-001"])

        def players(hand, deck):
            return [{"id": "left", "seat": 4, "board": {"hand": hand, "deck": deck[::-1]}}]

        draws = [{"cardId": card["id"], "kind": "refill" if i < 2 else "opening", "handCountBeforeDraw": i + 2}
                 for i, card in enumerate(deck[:3])]
        frames = [
            {"state": {"phase": "first_player_choice"}},
            {"state": {"phase": "mulligan", "players": players(hand, deck)}},
            {"actionType": "submit_mulligan", "actorPlayerId": "left", "state": {
                "phase": "in_game", "turnNumber": 1, "activeTurnPlayerId": "left",
                "players": players(hand[2:] + deck[:3], deck[3:] + [hand[1], hand[0]]),
                "mulliganPlaybackByPlayerId": {"left": {"redrawCount": 2, "draws": draws}},
            }},
        ]
        raw = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        alignment = {"seats": [{"source": 4, "target": 1}], "openingFrame": 1, "playFrame": 2, "top": "last"}

        def export():
            return extract_mulligan_answers(raw, alignment)

        [player] = export()["players"]
        picks = [entry["inferredCardPick"]["choice"] for entry in player["answers"][:2]]
        self.assertEqual([pick["card"]["code"] for pick in picks], ["OGN-013", "OGN-001"])
        self.assertTrue(all(pick["seat"] == {"n": 1} and pick["kind"] == "mulligan" for pick in picks))
        self.assertEqual(player["answers"][2]["observed"]["action"]["kind"], "mulliganDone")
        self.assertEqual(player["answers"][3]["inferredChance"]["outcome"]["mulliganRecycle"], {
            "seat": {"n": 1}, "cards": [{"code": "OGN-013"}, {"code": "OGN-001"}],
        })
        self.assertEqual(player["replacementDraws"], [{"code": "OGN-089"}, {"code": "OGN-013"}])
        self.assertEqual(player["turnStartDraws"], [{"code": "OGN-030"}])
        self.assertEqual([row["code"] for row in player["deckAfterMulligan"]],
                         ["OGN-030", "OGN-013", "OGN-001", "OGN-013", "OGN-001"])
        self.assertEqual(len(player["handAfterMulligan"]), 4)
        alignment["top"] = "first"
        with self.assertRaisesRegex(ValueError, "recorded kind, hand count or deck position"):
            export()
        alignment["top"] = "last"
        draws[2]["kind"] = "refill"
        with self.assertRaisesRegex(ValueError, "recorded kind"):
            export()
        draws[2]["kind"] = "opening"
        final_deck = frames[2]["state"]["players"][0]["board"]["deck"]
        final_deck[0] = {**final_deck[0], "cardCode": "OGN-089"}
        with self.assertRaisesRegex(ValueError, "final hand or deck"):
            export()

    def test_observed_duel_opening_orders_mulligans_by_first_seat_and_both_decks(self):
        players = []
        for seat, field in enumerate(("Packed Amphitheater", "Veiled Temple")):
            def cards(zone, codes):
                return [{"id": f"p{seat}-{zone}-{index}", "cardCode": code} for index, code in enumerate(codes)]

            board = {"hand": cards("hand", ["RAD-086"] * 4), "deck": cards("deck", ["RAD-086"] * 34 + ["SFD-133"]),
                     "runeDeck": cards("rune", ["OGN-166"] * 11 + ["OGN-089"]),
                     "legend": cards("legend", ["SFD-132"]), "champion": cards("champion", ["RAD-086"]),
                     "score": 0, "legendXp": 0, "floatingEnergy": 0, "floatingPower": 0}
            players.append({"seat": seat, "id": f"p{seat}", "selectedBattlefield": field, "board": board})
        opening = {"phase": "mulligan", "firstPlayerId": "p1", "players": players}
        played = {"phase": "in_game", "turnNumber": 1, "activeTurnPlayerId": "p1", "players": deepcopy(players),
                  "mulliganPlaybackByPlayerId": {player: {"redrawCount": 0, "draws": []} for player in ("p0", "p1")}}
        raw = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": [
            {"state": {"phase": "first_player_choice"}}, {"actionType": "choose_first_player", "state": opening},
            {"actionType": "submit_mulligan", "actorPlayerId": "p0", "state": opening},
            {"actionType": "submit_mulligan", "actorPlayerId": "p1", "state": played},
        ]}}
        alignment = {"seats": [{"source": seat, "target": seat} for seat in (0, 1)],
                     "openingFrame": 1, "playFrame": 3, "top": "last", "runeTop": "last"}
        result = extract_observed_opening(raw, alignment)
        evidence = result["decks"]["observedDuel"]["opening"]
        self.assertEqual(evidence["turnOrder"], [{"n": 1}, {"n": 0}])
        self.assertEqual(evidence["players"][0]["mainDeck"][0], {"code": "SFD-133"})
        self.assertEqual(evidence["players"][0]["runeDeck"][0], {"code": "OGN-089"})
        self.assertEqual(evidence["players"][1]["battlefield"], {"code": "SFD-221"})
        self.assertEqual([row["observed"]["action"]["actor"]["player"]["p"] for row in result["answers"]],
                         evidence["turnOrder"])
        frames = raw["replay"]["frames"]
        frames.extend({"actionType": "end_turn", "state": played} for _ in range(4))
        answer = {"inferred": {"action": {"actor": {"player": {"p": {"n": 1}}}, "kind": "pass"},
                               "evidence": "turn ended in the source"}}
        action = {"kind": "actions", "firstFrame": 4, "lastFrame": 4, "answers": [answer],
                  "checks": [{"frame": 4, "after": 1, "only": ["score"]}]}
        missing = {"kind": "gap", "firstFrame": 6, "lastFrame": 6, "description": "the selected card was not recorded",
                   "candidates": [answer]}
        composed = compose_observed_game(raw, {**alignment, "segments": [missing, action]})
        self.assertEqual(composed["answers"][:3], [*result["answers"], answer])
        self.assertIn("frames 5–5", composed["answers"][3]["unknown"]["description"])
        self.assertIn("selected card", composed["answers"][4]["unknown"]["description"])
        self.assertIn("frames 7–7", composed["answers"][5]["unknown"]["description"])
        self.assertEqual(composed["gapCandidates"], [{"answer": 5, "candidates": [answer]}])
        self.assertEqual([row["firstFrame"] for row in composed["sourceSegments"]], [1, 4, 5, 6, 7])
        self.assertEqual(composed["observations"][0]["checkpoint"], 3)
        self.assertEqual(set().union(*composed["observations"][0]["facts"]), {"score"})
        with self.assertRaisesRegex(ValueError, "overlaps an earlier segment"):
            compose_observed_game(raw, {**alignment, "segments": [action, action]})
        with self.assertRaisesRegex(ValueError, "every requested fact must be observable"):
            no_fact = {**action, "checks": [{"frame": 4, "after": 1, "only": ["result"]}]}
            compose_observed_game(raw, {**alignment, "segments": [no_fact]})
        prior = {**played, "activeTurnStep": "main", "players": deepcopy(played["players"]), "log": []}
        conqueror = prior["players"][1]["board"]
        conqueror["battlefieldA"] = [{"id": "survivor", "cardCode": "RAD-086", "type": "unit"}]
        after = deepcopy(prior)
        after["players"][1]["board"]["score"] = 1
        after["log"] = [{"id": "claim", "authorPlayerId": "p1", "actionKind": "battle",
                         "text": "Second conquered Packed Amphitheater and scored 1."}]
        frames[4] = {"state": prior}
        frames[5] = {"actionType": "battlefield_conquer_confirm", "actorPlayerId": "p1", "state": after}
        manifest = {**alignment, "battlefields": {"battlefieldA": 0},
                    "segments": [action, {"kind": "conquer", "alignment": {"frame": 5, "afterFrame": 3}}]}
        [conquest] = extract_conquests(raw, {**manifest, "conquests": [{"frame": 5}]})
        self.assertEqual(conquest["answers"], [])
        self.assertIn({"battlefieldControl": {"owner": {"n": 0}, "controller": {"n": 1}, "field": {"code": "RAD-164"}}},
                      conquest["facts"])
        self.assertIn({"battlefieldUnits": {"owner": {"n": 0}, "controller": {"n": 0}, "field": {"code": "RAD-164"},
                                          "cards": []}}, conquest["facts"])
        recorded = compose_observed_game(raw, manifest)
        self.assertEqual(recorded["observations"][-1]["checkpoint"], 3)
        self.assertEqual(recorded["observations"][-1]["facts"][-1], {"eventsAcrossAnswers": {
            "afterCheckpoint": 2, "events": conquest["events"],
        }})
        manifest["segments"][-1]["alignment"]["afterFrame"] = 4
        with self.assertRaisesRegex(ValueError, "afterFrame must close an earlier aligned segment"):
            compose_observed_game(raw, manifest)
        after["players"][1]["board"]["score"] = 2
        with self.assertRaisesRegex(ValueError, "score may increase by the logged amount"):
            extract_conquests(raw, {**manifest, "conquests": [{"frame": 5}]})
        after["players"][1]["board"]["score"] = 1
        frames[-1]["actionType"] = "rewind_last_action"
        with self.assertRaisesRegex(ValueError, "compose needs the retained timeline"):
            compose_observed_game(raw, {**alignment, "segments": [action]})
        opening["firstPlayerId"] = "p0"
        with self.assertRaisesRegex(ValueError, "choice of first seat must agree"):
            extract_observed_opening(raw, alignment)
        opening["firstPlayerId"] = "p1"
        players[1]["board"]["runeDeck"][0]["id"] = players[0]["board"]["runeDeck"][0]["id"]
        with self.assertRaisesRegex(ValueError, "needs identified distinct cards in runeDeck"):
            extract_observed_opening(raw, alignment)

    def test_end_turn_uses_previous_active_seat_when_the_next_seat_scores(self):
        players = [{"id": f"p{seat}", "seat": seat, "board": {"score": 2}} for seat in (0, 1)]
        next_players = deepcopy(players)
        next_players[1]["board"]["score"] = 3
        first = {"phase": "in_game", "activeTurnStep": "main", "turnNumber": 3,
                 "activeTurnPlayerId": "p0", "players": players, "chainEntries": [], "log": []}
        last = {**first, "turnNumber": 4, "activeTurnPlayerId": "p1", "players": next_players, "log": [
            {"id": "2", "authorPlayerId": "p1", "actionKind": "score",
             "text": "Second scored 1 at turn start. Score: 2 → 3."},
            {"id": "1", "authorPlayerId": "p0", "actionKind": "turn", "text": "First ended their turn."},
        ]}
        end = {"actionType": "end_turn", "actorPlayerId": "p1", "state": last}
        raw = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": [{"state": first}, end]}}
        anchors = {"seats": [{"source": n, "target": n} for n in (0, 1)], "turns": [{"frame": 1}]}
        [found] = extract_end_turns(raw, anchors)
        self.assertEqual(found["answers"][0]["inferred"]["action"],
                         {"actor": {"player": {"p": {"n": 0}}}, "kind": "pass"})
        self.assertEqual(found["facts"], [{"turn": {"number": 4}}, {"active": {"seat": {"n": 1}}}])
        next_players[1]["board"]["score"] = 4
        with self.assertRaisesRegex(ValueError, "scoreboard disagrees"):
            extract_end_turns(raw, anchors)
        next_players[1]["board"]["score"] = 3
        last["log"].pop()
        with self.assertRaisesRegex(ValueError, "expected one new turn log entry"):
            extract_end_turns(raw, anchors)

    def test_battlefield_deaths_keep_duplicate_units_and_validate_detached_gear(self):
        victims = [{"id": name, "type": "unit", "cardCode": "RAD-086", "name": "K'Sante, Courageous"}
                   for name in ("first", "second")]
        gear = {"id": "boots", "type": "gear", "cardCode": "SFD-133", "attachedToCardId": "first"}
        active = {"id": "p0", "seat": 0, "selectedBattlefield": "Packed Amphitheater",
                  "board": {"battlefieldA": [*victims, gear], "trash": []}}
        rival = {"id": "p1", "seat": 1, "board": {}}
        before = {"players": [active, rival], "phase": "in_game", "activeTurnStep": "main",
                  "turnNumber": 4, "activeTurnPlayerId": "p0", "log": []}
        detached = {key: value for key, value in gear.items() if key != "attachedToCardId"}
        last = {**active, "board": {"battlefieldA": [detached], "trash": victims}}
        logs = [{"id": str(i), "actionKind": "trash", "authorPlayerId": "p0",
                 "text": "First moved K'Sante, Courageous from Packed Amphitheater to trash."} for i in (1, 2)]
        after = {**before, "players": [last, rival], "log": logs}
        raw = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": [
            {"state": before}, {"actionType": "move_cards_to_trash_batch", "actorPlayerId": "p0", "state": after},
        ]}}
        anchors = {"seats": [{"source": n, "target": n} for n in (0, 1)], "battlefields": {"battlefieldA": 0},
                   "deaths": [{"frames": [1]}]}
        [result] = extract_battlefield_deaths(raw, anchors)
        event = {"battlefieldUnitDied": {"controller": {"n": 0}, "owner": {"n": 0}, "field": {"code": "RAD-164"},
                                         "card": {"code": "RAD-086"}}}
        self.assertEqual(result["deaths"], [event, event])
        detached["attachedToCardId"] = "other-host"
        with self.assertRaisesRegex(ValueError, "only Gear detached from a removed Unit may change"):
            extract_battlefield_deaths(raw, anchors)
        del detached["attachedToCardId"]
        logs.pop()
        with self.assertRaisesRegex(ValueError, "all removed Units, including copies"):
            extract_battlefield_deaths(raw, anchors)

    def test_showdown_pass_binds_passer_and_battlefield_before_the_answer(self):
        seats = [{"source": n, "target": n} for n in (0, 1)]
        players = [{"id": "p0", "seat": 0, "selectedBattlefield": "Packed Amphitheater"},
                   {"id": "p1", "seat": 1, "selectedBattlefield": "Veiled Temple"}]
        before = {"players": players, "phase": "in_game", "activeTurnPlayerId": "p0", "activeTurnStep": "main",
                  "turnNumber": 4, "chainEntries": [{"id": "display"}], "log": []}
        log = {"id": "focus", "authorPlayerId": "p1", "actionKind": "battle", "text": "Second passed focus at Veiled Temple."}
        after = {**before, "log": [log], "updatedAt": 99}
        frame = {"actionType": "battlefield_conquer_pass_focus", "actorPlayerId": "p1", "state": after}
        raw = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": [{"state": before}, frame]}}
        anchors = {"seats": seats, "battlefields": {"battlefieldA": 0, "battlefieldB": 1}, "transitions": [{"frame": 1}]}
        [result] = extract_priority_transitions(raw, anchors)
        self.assertEqual(result["beforeFacts"], [{"priority": {"window": {"showdown": {
            "seat": {"n": 1}, "owner": {"n": 1}, "field": {"code": "SFD-221"}, "passes": None,
        }}}}])
        self.assertEqual(result["answers"][0]["inferred"]["action"],
                         {"actor": {"player": {"p": {"n": 1}}}, "kind": "pass"})
        frame["actionType"] = "battlefield_conquer_pass_response"
        log["text"] = "Second ended showdown responses at Veiled Temple."
        self.assertEqual(extract_priority_transitions(raw, anchors), [result])
        after["chainEntries"] = []
        with self.assertRaisesRegex(ValueError, "must preserve the source game state"):
            extract_priority_transitions(raw, anchors)

    def test_chain_resolution_checks_the_top_and_keeps_remaining_items(self):
        seats = [{"source": n, "target": n} for n in (0, 1)]
        players = [{"id": f"p{seat}", "seat": seat} for seat in (0, 1)]
        gust = {"id": "top", "sourceCardId": "cast", "fromZone": "battlefieldA", "byPlayerId": "p0",
                "card": {"name": "Gust", "type": "spell", "cardCode": "OGN-169"}}
        cull = {"id": "lower", "sourceCardId": "lower-cast", "fromZone": "hand", "byPlayerId": "p1",
                "card": {"name": "Cull the Weak", "type": "spell", "cardCode": "OGN-209"}}
        before = {"players": players, "phase": "in_game", "activeTurnPlayerId": "p0", "activeTurnStep": "main",
                  "turnNumber": 4, "chainEntries": [gust, cull], "log": []}
        after = {**before, "chainEntries": [cull],
                 "log": [{"id": "resolve", "authorPlayerId": "p0", "actionKind": "spell", "text": "Chain resolved: Gust."}]}
        raw = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": [{"state": before},
               {"actionType": "chain_resolve", "actorPlayerId": "p0", "state": after}]}}
        transition = {"frame": 1, "prioritySeat": 1, "passes": 0}
        anchors = {"seats": seats, "transitions": [transition]}
        [result] = extract_priority_transitions(raw, anchors)
        self.assertEqual(result["beforeFacts"][0], {"priority": {"window": {"chain": {"seat": {"n": 1}, "passes": 0}}}})
        self.assertEqual([row["inferred"]["action"]["actor"]["player"]["p"]["n"] for row in result["answers"]], [1, 0])
        self.assertEqual(result["facts"], [{"chainOrder": {"items": [
            {"spell": {"controller": {"n": 1}, "card": {"code": "OGN-209"}}},
        ]}}])
        transition["passes"] = 1
        self.assertEqual(len(extract_priority_transitions(raw, anchors)[0]["answers"]), 1)
        after["chainEntries"] = [gust]
        with self.assertRaisesRegex(ValueError, "remove only the top Chain item"):
            extract_priority_transitions(raw, anchors)
        after["chainEntries"] = [cull]
        gust["fromZone"] = "base"
        gust["card"] = {"name": "Boots of Swiftness", "type": "gear", "cardCode": "SFD-133"}
        after["log"][0]["text"] = "Chain resolved: Boots of Swiftness."
        with self.assertRaisesRegex(ValueError, "abilities are explicitly identified"):
            extract_priority_transitions(raw, anchors)
        transition["abilityEntries"] = [0]
        root_item = extract_priority_transitions(raw, anchors)[0]["beforeFacts"][1]["chainOrder"]["items"][0]
        self.assertEqual(root_item, {"ability": {"controller": {"n": 0}, "source": {"code": "SFD-133"}}})
        transition["abilityEntries"] = [0, 0]
        with self.assertRaisesRegex(ValueError, "distinct zero-based"):
            extract_priority_transitions(raw, anchors)

    def test_standard_moves_keep_existing_group_members_separate_from_recruited_token(self):
        field = "Trifarian War Camp"
        champion = {"id": "champion", "name": "Seraphine, Not Alone", "cardCode": "RAD-SP5",
                    "type": "Unit", "exhausted": False}
        recruit = {"id": "moving", "name": "Recruit", "source": "token", "type": "Unit", "exhausted": False}
        remaining = {**recruit, "id": "remaining"}
        created = {**recruit, "id": "created", "exhausted": True}
        arrived = {**champion, "exhausted": True}
        boards = [
            {"base": [champion, recruit, remaining], "battlefieldB": []},
            {"base": [recruit, remaining], "battlefieldB": [arrived]},
            {"base": [recruit, remaining, created], "battlefieldB": [arrived]},
            {"base": [remaining, created], "battlefieldB": [arrived, {**recruit, "exhausted": True}]},
        ]
        logs = [
            f"Player moved {champion['name']} to {field}.",
            "Player played Recruit token to base.",
            f"Player moved Recruit to {field}.",
        ]
        actions = ("earlier", "move_card", "create_token", "move_card")
        frames = [{"actionType": action, "actorPlayerId": "source", "state": {
            "phase": "in_game", "activeTurnStep": "main", "activeTurnPlayerId": "source", "turnNumber": 1,
            "players": [{"seat": 0, "id": "source", "selectedBattlefield": field,
                         "board": {"floatingEnergy": 0, "floatingPower": 0, **board}}],
            "chainEntries": [],
            "log": [{"id": str(i), "authorPlayerId": "source", "actionKind": "board", "text": log}
                    for i, log in enumerate(logs[:index])],
        }} for index, (action, board) in enumerate(zip(actions, boards, strict=True))]
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        anchors = {"seats": [{"source": 0, "target": 1}], "battlefields": {"battlefieldB": 0},
                   "moves": [{"frames": [1, 3]}]}
        battlefield = {"owner": {"n": 1}, "field": {"code": "OGN-294"}}
        base = {"player": {"p": {"n": 1}, "k": "base"}}
        origin = {"zone": {"zone": base}}
        [single] = extract_standard_moves(replay, {**anchors, "moves": [{"frames": [1]}]})
        self.assertEqual(single["answers"][0]["inferredStandardMove"]["move"], {
            "seat": {"n": 1}, "unit": {"code": "RAD-SP5"}, "from": origin,
            "destination": {"battlefield": battlefield},
        })
        [group] = extract_standard_moves(replay, anchors)
        start, first, second, finish = group["answers"]
        self.assertEqual(start["inferredGroupMove"]["move"], {
            "seat": {"n": 1}, "destination": {"battlefield": battlefield},
        })
        for pick, code in ((first, "RAD-SP5"), (second, "VEN-T04")):
            self.assertEqual(pick["inferredCardPick"]["choice"], {
                "seat": {"n": 1}, "kind": "chooseObject", "card": {"code": code},
                "location": origin, "exhausted": False,
            })
        self.assertEqual(finish["inferred"]["action"]["kind"], {"decide": {"yes": True}})
        self.assertEqual(group["facts"], [{"battlefieldUnits": {
            **battlefield, "controller": {"n": 1}, "cards": [{"code": "RAD-SP5"}, {"code": "VEN-T04"}],
        }}])
        self.assertEqual(group["postTriggerFacts"], [{"zoneContains": {
            "zone": base, "cards": [{"code": "VEN-T04"}, {"code": "VEN-T04"}],
        }}])
        frames[-1]["state"]["log"][-1]["text"] = "Player moved Recruit to base."
        with self.assertRaisesRegex(ValueError, "Move log must identify"):
            extract_standard_moves(replay, anchors)
        frames[-1]["state"]["log"][-1]["text"] = logs[-1]
        boards[2]["base"][-1] = {**created, "exhausted": False}
        frames[3]["state"]["players"][0]["board"].update(base=[recruit, remaining], battlefieldB=[arrived, created])
        with self.assertRaisesRegex(ValueError, "every group mover must already be present"):
            extract_standard_moves(replay, anchors)

    def test_standard_move_carries_gear_with_the_same_physical_attachment(self):
        field = "Veiled Temple"
        unit = {"id": "host", "name": "K'Sante, Courageous", "cardCode": "RAD-086", "type": "unit", "exhausted": False}
        gear = {"id": "edge", "name": "Edge of Night", "cardCode": "SFD-139", "type": "gear", "exhausted": False, "attachedToCardId": "host"}
        other = {**gear, "id": "other"}
        arriving = {"battlefieldB": [{**unit, "exhausted": True}, gear]}
        arriving_ally = {"battlefieldB": [other]}
        chain = [{"id": "entry", "byPlayerId": "actor", "sourceCardId": "edge", "fromZone": "base",
                  "card": {"id": "entry", "cardCode": "SFD-139", "type": "gear"}}]
        record = {"id": "move", "authorPlayerId": "actor", "actionKind": "board",
                  "text": f"Player moved {unit['name']} to {field}."}

        def state(board, ally, log):
            return {
                "phase": "in_game", "activeTurnStep": "main", "activeTurnPlayerId": "actor", "turnNumber": 7,
                "players": [
                    {"seat": 0, "id": "actor", "selectedBattlefield": "Packed Amphitheater",
                     "board": {"floatingEnergy": 0, "floatingPower": 0, **board}},
                    {"seat": 1, "id": "ally", "selectedBattlefield": field, "board": ally},
                ],
                "chainEntries": chain, "log": log,
            }

        pre_gear = {key: value for key, value in gear.items() if key != "attachedToCardId"}
        unequipped = state({"base": [pre_gear], "battlefieldA": [unit]}, {"battlefieldA": [other]}, [])
        before = state({"battlefieldA": [unit, gear]}, {"battlefieldA": [other]}, [])
        after = state(arriving, arriving_ally, [record])
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": [
            {"state": unequipped}, {"actionType": "equip_card", "actorPlayerId": "actor", "state": before},
            {"actionType": "move_card", "actorPlayerId": "actor", "state": after},
        ]}}
        align = {"seats": [{"source": i, "target": i} for i in (0, 1)],
                 "battlefields": {"battlefieldA": 0, "battlefieldB": 1}, "moves": [{"frames": [2]}]}
        [moved] = extract_standard_moves(replay, align)
        [answer] = moved["answers"]
        self.assertIn("already attached Gear", answer["inferredStandardMove"]["evidence"])
        expected = {"unitAttachments": {"controller": {"n": 0}, "place": {
            "battlefield": {"owner": {"n": 1}, "field": {"code": "SFD-221"}},
        }, "units": [{"unit": {"code": "RAD-086"}, "attached": [{"code": "SFD-139"}, {"code": "SFD-139"}]}]}}
        self.assertEqual(moved["facts"][-1], expected)

        arriving_ally["battlefieldA"] = arriving_ally.pop("battlefieldB")
        with self.assertRaisesRegex(ValueError, "all attached Gear must move"):
            extract_standard_moves(replay, align)
        arriving_ally["battlefieldB"] = arriving_ally.pop("battlefieldA")
        chain[0]["sourceCardId"] = "not-on-board"
        with self.assertRaisesRegex(ValueError, "source Chain Gear must already be attached"):
            extract_standard_moves(replay, align)
        chain[0]["sourceCardId"] = "edge"
        recent = [{**chain[0], "id": "different-entry"}]
        before["chainEntries"] = after["chainEntries"] = recent
        with self.assertRaisesRegex(ValueError, "source Chain Gear has no recorded Equip"):
            extract_standard_moves(replay, align)
        before["chainEntries"] = chain
        after["chainEntries"] = []
        with self.assertRaisesRegex(ValueError, "source Chain must be present and unchanged"):
            extract_standard_moves(replay, align)
        before["chainEntries"] = []
        arriving["battlefieldB"][-1] = {**gear, "attachedToCardId": "different-host"}
        with self.assertRaisesRegex(ValueError, "all attached Gear must move"):
            extract_standard_moves(replay, align)

    def test_extract_equip_binds_rune_gear_and_recipient(self):
        rune = {"id": "chaos", "cardCode": "OGN-166", "exhausted": True}
        unit = {"id": "host", "name": "K'Sante, Courageous", "cardCode": "RAD-086", "type": "unit", "exhausted": False}
        gear = {"id": "edge", "name": "Edge of Night", "cardCode": "SFD-139", "type": "gear", "exhausted": False}
        attached = {**gear, "attachedToCardId": "host"}
        chain = [{"id": "equip", "sourceCardId": "edge", "byPlayerId": "actor", "fromZone": "base",
                  "card": {"cardCode": "SFD-139", "type": "gear"}}]
        base = {"base": [gear, unit], "runeArea": [rune], "runeDeck": [], "floatingEnergy": 0, "floatingPower": 0}
        funded = {**base, "runeArea": [], "runeDeck": [rune]}
        after = {**funded, "base": [unit, attached]}
        payment = {"id": "pay", "authorPlayerId": "actor", "actionKind": "resource", "text": "Player recycled 1 Chaos rune."}
        equip = {"id": "attach", "authorPlayerId": "actor", "actionKind": "board",
                 "text": "Player equipped Edge of Night to K'Sante, Courageous."}

        def frame(action, board, log):
            return {"actionType": action, "actorPlayerId": "actor", "state": {
                "phase": "in_game", "activeTurnStep": "main", "activeTurnPlayerId": "actor", "turnNumber": 1,
                "players": [{"seat": 0, "id": "actor", "board": board}], "chainEntries": chain, "log": log,
            }}

        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": [
            frame("earlier", base, []), frame("rune_batch", funded, [payment]), frame("equip_card", after, [equip, payment]),
        ]}}
        anchors = {"seats": [{"source": 0, "target": 1}],
                   "plays": [{"paymentFrame": 1, "equipFrame": 2, "top": "first", "ability": 1}]}
        [result] = extract_equips(replay, anchors)
        recycle, activation = result["answers"]
        self.assertTrue(recycle["inferredCardPick"]["choice"]["exhausted"])
        use = activation["inferredAbilityUse"]["activation"]
        self.assertEqual(use["source"]["card"], {"code": "SFD-139"})
        self.assertEqual(use["payment"], {"energy": 0, "power": ["chaos"]})
        self.assertEqual(use["targets"][0]["card"], {"code": "RAD-086"})
        self.assertEqual(result["facts"][-1], {"unitAttachments": {
            "controller": {"n": 1}, "place": "base",
            "units": [{"unit": {"code": "RAD-086"}, "attached": [{"code": "SFD-139"}]}],
        }})

        payment["text"] = "Player recycled 1 Fury rune."
        with self.assertRaisesRegex(ValueError, "recycled Rune domains disagree"):
            extract_equips(replay, anchors)
        payment["text"] = "Player recycled 1 Chaos rune."
        equip["text"] = "Player equipped Edge of Night to another Unit."
        with self.assertRaisesRegex(ValueError, "Equip log must identify"):
            extract_equips(replay, anchors)
        equip["text"] = "Player equipped Edge of Night to K'Sante, Courageous."
        after["base"] = [unit, {**attached, "attachedToCardId": "different-host"}]
        with self.assertRaisesRegex(ValueError, "Equip must attach"):
            extract_equips(replay, anchors)

    def test_unit_placement_keeps_payment_and_source_zone(self):
        unit = {"id": "unit", "cardCode": "OGN-013", "type": "unit", "exhausted": False}
        runes = [{"id": identity, "cardCode": "OGN-089", "exhausted": False} for identity in ("one", "two")]
        anchors = {"seats": [{"source": 0, "target": 1}], "plays": [{"paymentFrame": 1, "placementFrame": 2}]}
        for raw_zone, lean_zone in (("hand", "hand"), ("champion", "championZone")):
            with self.subTest(source=raw_zone):
                base = {raw_zone: [unit], "base": [], "runeArea": runes, "floatingEnergy": 0, "floatingPower": 0}
                funded = {**base, "runeArea": [{**card, "exhausted": True} for card in runes]}
                after = {**funded, raw_zone: [], "base": [{**unit, "exhausted": True}]}
                frames = [{"actionType": action, "actorPlayerId": "source", "state": {
                    "phase": "in_game", "activeTurnStep": "main", "activeTurnPlayerId": "source", "turnNumber": 1,
                    "players": [{"seat": 0, "id": "source", "board": board}],
                }} for action, board in zip(("earlier", "payment_batch", "move_card"), (base, funded, after), strict=True)]
                replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
                [result] = extract_paid_units(replay, anchors)
                first, second, play = result["answers"]
                self.assertEqual(first, second)
                self.assertEqual(first["inferredCardPick"]["choice"], {
                    "seat": {"n": 1}, "kind": "runeExhaust", "card": {"code": "OGN-089"},
                })
                declaration = play["inferredCardPlay"]["play"]
                self.assertEqual(declaration["payment"], {"energy": 2, "power": []})
                self.assertEqual(declaration["source"]["location"], {
                    "zone": {"zone": {"player": {"p": {"n": 1}, "k": lean_zone}}},
                })
                self.assertEqual(len(result["facts"][0]["runeStates"]["runes"]), 2)
                self.assertEqual(result["facts"][1]["zoneContains"]["cards"], [{"code": "OGN-013"}])

                changed = deepcopy(replay)
                changed["replay"]["frames"][1]["state"]["players"][0]["board"]["floatingPower"] = 1
                with self.assertRaisesRegex(ValueError, "floating resource pool"):
                    extract_paid_units(changed, anchors)
                changed = deepcopy(replay)
                changed["replay"]["frames"][2]["actorPlayerId"] = "another"
                with self.assertRaisesRegex(ValueError, "one actor's payment and placement"):
                    extract_paid_units(changed, anchors)
                changed = deepcopy(replay)
                changed["replay"]["frames"][2]["state"]["players"][0]["board"]["base"][0]["id"] = "not-the-source"
                with self.assertRaisesRegex(ValueError, "single move from hand or Champion Zone"):
                    extract_paid_units(changed, anchors)

    def test_spell_payment_recovers_exhaustion_of_the_same_recycled_rune(self):
        runes = [{"id": identity, "cardCode": code, "exhausted": False} for identity, code in
                 (("first", "OGN-214"), ("second", "OGN-089"), ("recycled", "OGN-089"))]
        reserve = {"id": "reserve", "cardCode": "OGN-214"}
        spell = {"id": "spell", "cardCode": "RAD-152", "type": "spell"}
        before = {"hand": [spell], "runeArea": runes, "runeDeck": [reserve], "floatingEnergy": 0, "floatingPower": 0}
        funded = {**before, "runeArea": [{**rune, "exhausted": True} for rune in runes[:2]],
                  "runeDeck": [runes[2], reserve]}
        placed = {**funded, "hand": []}
        entry = {"id": "chain", "byPlayerId": "actor", "sourceCardId": "spell", "fromZone": "hand", "card": spell}
        log = {"id": "payment", "authorPlayerId": "actor", "actionKind": "resource",
               "text": "Player paid 3E / 1P — Exhaust 3 · Recycle 1 Mind rune."}
        frames = [{"actionType": action, "actorPlayerId": "actor", "state": {
            "phase": "in_game", "activeTurnStep": "main", "activeTurnPlayerId": "actor", "turnNumber": 2,
            "players": [{"seat": 0, "id": "actor", "board": board}],
            "chainEntries": [entry] if action == "chain_add" else [], "log": [log] if action != "earlier" else [],
        }} for action, board in zip(("earlier", "payment_batch", "chain_add"), (before, funded, placed), strict=True)]
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        alignment = {"seats": [{"source": 0, "target": 1}], "plays": [{
            "paymentFrame": 1, "declarationFrame": 2, "top": "last", "targets": [], "choice": {"mode": {"index": 4}},
        }]}
        [result] = extract_paid_spells(replay, alignment)
        picks = [row["inferredCardPick"]["choice"] for row in result["answers"][:-1]]
        self.assertEqual([(pick["kind"], pick["card"]["code"], pick["exhausted"]) for pick in picks], [
            ("runeExhaust", "OGN-214", False), ("runeExhaust", "OGN-089", False),
            ("runeExhaust", "OGN-089", False), ("runeRecycle", "OGN-089", True),
        ])
        play = result["answers"][-1]["inferredCardPlay"]["play"]
        self.assertEqual(play["payment"], {"energy": 3, "power": ["mind"]})
        self.assertEqual(play["choice"], {"mode": {"index": 4}})
        self.assertTrue(play["unorderedPower"])
        self.assertEqual(result["facts"][-1]["chainOrder"]["items"], [
            {"spell": {"controller": {"n": 1}, "card": {"code": "RAD-152"}}},
        ])
        log["text"] = log["text"].replace("Mind", "Order")
        with self.assertRaisesRegex(ValueError, "domains disagree"):
            extract_paid_spells(replay, alignment)
        log["text"] = log["text"].replace("Order", "Mind")
        entry["sourceCardId"] = "different"
        with self.assertRaisesRegex(ValueError, "remove that Spell from hand"):
            extract_paid_spells(replay, alignment)

    def test_spell_discount_keeps_exhausted_objects_and_gold_separate_from_trigger(self):
        spell = {"id": "anthem", "cardCode": "RAD-134", "type": "spell"}
        legend = {"id": "legend", "cardCode": "RAD-151", "name": "Legend", "type": "legend", "exhausted": False}
        unit = {"id": "porobot", "cardCode": "VEN-058", "name": "Porobot", "type": "unit", "exhausted": False}
        recruit = {"id": "recruit", "source": "token", "name": "Recruit", "type": "Unit", "exhausted": True}
        gold = {"id": "gold", "source": "token", "name": "Gold", "type": "Gear", "exhausted": False}
        start = {"hand": [spell], "legend": [legend], "base": [gold, unit, {**recruit, "id": "first", "exhausted": False}],
                 "runeArea": [{"id": "rune", "cardCode": "OGN-089", "exhausted": False}],
                 "runeDeck": [], "floatingEnergy": 0, "floatingPower": 0}
        exhaust = lambda cards: [{**card, "exhausted": True} for card in cards]
        unit_paid = {**start, "base": [gold, *exhaust(start["base"][1:2]), start["base"][2]]}
        two_paid = {**unit_paid, "base": [gold, *exhaust(start["base"][1:])]}
        legend_paid = {**two_paid, "legend": exhaust([legend])}
        rune_paid = {**legend_paid, "runeArea": exhaust(start["runeArea"])}
        created = {**rune_paid, "base": [*rune_paid["base"], recruit]}
        gold_paid = {**created, "base": created["base"][1:]}
        placed = {**gold_paid, "hand": []}
        chain = {"id": "spell", "byPlayerId": "actor", "sourceCardId": "anthem", "fromZone": "hand", "card": spell}
        steps = [("earlier", ""), ("toggle_exhausted", "exhausted Porobot."), ("toggle_exhausted", "exhausted Recruit."),
                 ("toggle_exhausted", "exhausted Legend."), ("rune_batch", "exhausted 1 Mind rune."),
                 ("create_token", "played Recruit token to base."), ("toggle_exhausted", "used a Gold token."),
                 ("chain_add", "played Raucous Anthem from hand.")]
        boards = (start, unit_paid, two_paid, legend_paid, rune_paid, created, gold_paid, placed)
        logs = [{"id": str(index), "authorPlayerId": "actor", "actionKind": "resource" if kind == "rune_batch" else "board",
                 "text": f"Player {message}"} for index, (kind, message) in enumerate(steps) if message]
        frames = [{"actionType": action, "actorPlayerId": "actor", "state": {
            "phase": "in_game", "activeTurnStep": "main", "turnNumber": 12, "activeTurnPlayerId": "actor",
            "players": [{"seat": 0, "id": "actor", "board": board}], "log": logs[:index],
            "chainEntries": [chain] if action == "chain_add" else [],
        }} for index, ((action, _), board) in enumerate(zip(steps, boards, strict=True))]
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        row = {"exhaustFrames": [1, 2, 3], "paymentFrame": 4, "goldFrame": 6, "goldDomain": "order",
               "declarationFrame": 7, "top": "last", "targets": [], "choice": "plain"}
        alignment = {"seats": [{"source": 0, "target": 1}], "plays": [row]}
        [result] = extract_paid_spells(replay, alignment)
        rune, add, play = result["answers"]
        self.assertEqual(rune["inferredCardPick"]["choice"]["card"]["code"], "OGN-089")
        self.assertEqual(add["inferredAbilityUse"]["activation"]["source"]["card"]["code"], "SFD-T03")
        play = play["inferredCardPlay"]["play"]
        self.assertEqual(play["payment"], {"energy": 1, "power": ["order"]})
        [group] = play["spellExhausts"]
        self.assertEqual(group["source"]["card"]["code"], "RAD-151")
        self.assertEqual([card["card"]["code"] for card in group["units"]], ["VEN-058", "VEN-T04"])
        self.assertEqual(result["postTriggerFacts"][0]["zoneContains"]["cards"], [{"code": "VEN-T04"}, {"code": "VEN-T04"}])
        logs[5]["text"] = "Player removed a different token."
        with self.assertRaisesRegex(ValueError, "payment log must identify Gold"):
            extract_paid_spells(replay, alignment)
        logs[5]["text"] = "Player used a Gold token."
        row["exhaustFrames"] = [1, 3]
        with self.assertRaisesRegex(ValueError, "exhaustFrames must be consecutive"):
            extract_paid_spells(replay, alignment)

    def test_unit_placement_with_mixed_rune_payment_observes_recycled_deck(self):
        unit = {"id": "unit", "cardCode": "SFD-176", "type": "unit"}
        order = {"id": "order", "cardCode": "OGN-214", "exhausted": False}
        mind = {"id": "mind", "cardCode": "OGN-089", "exhausted": False}
        reserve = {"id": "reserve", "cardCode": "OGN-089"}
        before = {"hand": [unit], "runeArea": [order, mind], "runeDeck": [reserve], "base": [],
                  "floatingEnergy": 0, "floatingPower": 0}
        paid = {**before, "runeArea": [{**mind, "exhausted": True}], "runeDeck": [order, reserve]}
        placed = {**paid, "hand": [], "base": [{**unit, "exhausted": True}]}
        log = {"id": "fund", "authorPlayerId": "actor", "actionKind": "resource",
               "text": "Player paid 2E / 1P — Exhaust 2 · Recycle 1 Order rune."}
        frames = [{"actionType": action, "actorPlayerId": "actor", "state": {
            "phase": "in_game", "activeTurnStep": "main", "turnNumber": 1, "activeTurnPlayerId": "actor",
            "players": [{"seat": 0, "id": "actor", "board": board}], "log": [log] if index else [],
        }} for index, (action, board) in enumerate(zip(("earlier", "payment_batch", "move_card"), (before, paid, placed),
                                                       strict=True))]
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        row = {"paymentFrame": 1, "placementFrame": 2, "top": "last"}
        alignment = {"seats": [{"source": 0, "target": 1}], "plays": [row]}
        [result] = extract_paid_units(replay, alignment)
        picks = [answer["inferredCardPick"]["choice"] for answer in result["answers"][:-1]]
        self.assertEqual([(pick["kind"], pick["card"]["code"], pick["exhausted"]) for pick in picks], [
            ("runeExhaust", "OGN-089", False), ("runeExhaust", "OGN-214", False), ("runeRecycle", "OGN-214", True),
        ])
        play = result["answers"][-1]["inferredCardPlay"]["play"]
        self.assertEqual(play["payment"], {"energy": 2, "power": ["order"]})
        self.assertTrue(play["unorderedPower"])
        self.assertEqual(result["facts"][1]["recordedDeckOrder"]["cards"], [{"code": "OGN-089"}, {"code": "OGN-214"}])
        row["top"] = "first"
        with self.assertRaisesRegex(ValueError, "changed unrelated cards or deck positions"):
            extract_paid_units(replay, alignment)

    def test_field_unit_uses_settled_payment_and_preserves_unused_power(self):
        unit = {"id": "new", "cardCode": "SFD-155", "type": "unit", "exhausted": True}
        existing = {**unit, "id": "old"}
        mind = [{"id": f"m{index}", "cardCode": "OGN-089", "exhausted": False} for index in range(2)]
        order = [{"id": f"o{index}", "cardCode": "OGN-214", "exhausted": False} for index in range(2)]
        start = {"hand": [unit], "battlefieldB": [existing], "runeArea": mind + order,
                 "floatingEnergy": 0, "floatingPower": 1}
        paid = {**start, "runeArea": [{**rune, "exhausted": True} for rune in mind] + order}
        placed = {**paid, "hand": [], "battlefieldB": [existing, unit]}
        counted = {**placed, "battlefieldB": [existing, {**unit, "whiteCounter": 3}]}
        restored = {**counted, "runeArea": mind + order}
        settled = {**restored, "runeArea": mind + [{**rune, "exhausted": True} for rune in order]}
        actions = ("earlier", "payment_batch", "move_card", "adjust_card_counter", "rune_batch", "rune_batch")
        field = "Trifarian War Camp"
        records = [(1, "resource", "Player paid 2E — Exhaust 2."),
                   (2, "board", f"Player played Honest Broker from hand to {field}."),
                   (4, "resource", "Player readied 2 Mind runes."), (5, "resource", "Player exhausted 2 Order runes.")]
        logs = {index: {"id": str(index), "text": text, "authorPlayerId": "actor", "actionKind": kind}
                for index, kind, text in records}
        frames = [{"actionType": action, "actorPlayerId": "actor", "state": {
                   "phase": "in_game", "activeTurnStep": "main", "activeTurnPlayerId": "actor", "turnNumber": 10,
                   "players": [{"seat": 0, "id": "actor", "selectedBattlefield": field, "board": board}],
                   "log": [log for at, log in logs.items() if at <= index],
                   }} for index, (action, board) in enumerate(zip(actions, (start, paid, placed, counted, restored, settled), strict=True))]
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        row = {"paymentFrame": 1, "placementFrame": 2, "top": "last", "destination": "battlefieldB", "settledPaymentFrame": 5}
        alignment = {"seats": [{"source": 0, "target": 1}], "battlefields": {"battlefieldB": 0}, "plays": [row]}
        [result] = extract_paid_units(replay, alignment)
        self.assertEqual(result["settledFrame"], 5)
        self.assertEqual([ans["inferredCardPick"]["choice"]["card"]["code"] for ans in result["answers"][:-1]],
                         ["OGN-214", "OGN-214"])
        self.assertEqual(result["answers"][-1]["inferredCardPlay"]["play"]["targets"], [
            {"card": {"code": "OGN-294"}, "location": {"battlefield": {"owner": {"n": 1}, "field": {"code": "OGN-294"}}}},
        ])
        self.assertEqual(result["facts"][-1]["battlefieldUnits"]["cards"], [{"code": "SFD-155"}, {"code": "SFD-155"}])
        placed["floatingPower"] = 0
        with self.assertRaisesRegex(ValueError, "floating resource pool"):
            extract_paid_units(replay, alignment)
        placed["floatingPower"] = 1
        logs[5]["text"] = "Player exhausted 2 Mind runes."
        with self.assertRaisesRegex(ValueError, "domains disagree with the correction log"):
            extract_paid_units(replay, alignment)
        logs[5]["text"] = "Player exhausted 2 Order runes."
        counted["battlefieldB"][-1]["exhausted"] = False
        with self.assertRaisesRegex(ValueError, "may only change the displayed counter"):
            extract_paid_units(replay, alignment)

    def test_spell_after_focus_pass_uses_nonactive_actor_and_battlefield_arrow(self):
        rune = {"id": "rune", "cardCode": "OGN-126", "exhausted": False}
        defender = {"id": "defender", "cardCode": "RAD-107", "exhausted": True}
        spell = {"id": "spell", "cardCode": "SFD-097", "type": "spell"}
        before = {"hand": [spell], "runeArea": [rune], "runeDeck": [], "battlefieldB": [defender],
                  "floatingEnergy": 0, "floatingPower": 0}
        paid = {**before, "runeArea": [{**rune, "exhausted": True}]}
        placed = {**paid, "hand": []}
        entry = {"id": "chain", "byPlayerId": "defending", "sourceCardId": "spell", "fromZone": "hand", "card": spell}
        arrow = {"sourceAnchor": "chain", "sourceCardId": "chain", "targetAnchor": "board", "targetCardId": "defender"}
        focus = {"id": "pass", "authorPlayerId": "attacking", "actionKind": "battle",
                 "text": "Player passed focus at Trifarian War Camp."}
        payment = {"id": "pay", "authorPlayerId": "defending", "actionKind": "resource", "text": "Player exhausted 1 Body rune."}
        actions = ("earlier", "battlefield_conquer_pass_focus", "rune_batch", "chain_add", "target_arrow_add")
        frames = [{"actionType": action, "actorPlayerId": "attacking" if index < 2 else "defending", "state": {
            "phase": "in_game", "activeTurnStep": "main", "turnNumber": 8, "activeTurnPlayerId": "attacking",
            "players": [{"seat": 0, "id": "defending", "board": board},
                        {"seat": 1, "id": "attacking", "selectedBattlefield": "Trifarian War Camp", "board": {}}],
            "chainEntries": [entry] if index >= 3 else [], "log": [focus, payment][:index],
        }} for index, (action, board) in enumerate(zip(actions, (before, before, paid, placed, placed), strict=True))]
        del frames[4]["actorPlayerId"]
        frames[4]["state"]["targetArrowsByPlayer"] = {"defending": [arrow]}
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        row = {"showdownFrame": 1, "paymentFrame": 2, "declarationFrame": 3, "targetFrames": [4], "top": "last", "choice": "plain"}
        alignment = {"seats": [{"source": 0, "target": 1}, {"source": 1, "target": 0}],
                     "battlefields": {"battlefieldB": 1}, "plays": [row]}
        [result] = extract_paid_spells(replay, alignment)
        field = {"owner": {"n": 0}, "field": {"code": "OGN-294"}}
        self.assertEqual(result["beforeFacts"], [{"priority": {"window": {
            "showdown": {"seat": {"n": 1}, **field, "passes": None},
        }}}])
        play = result["answers"][-1]["inferredCardPlay"]["play"]
        self.assertEqual(play["seat"], {"n": 1})
        self.assertEqual(play["targets"], [{"card": {"code": "RAD-107"}, "location": {"battlefield": field}, "exhausted": True}])
        self.assertEqual(result["facts"][-1]["chainOrder"]["items"], [{"spell": {"controller": {"n": 1}, "card": {"code": "SFD-097"}}}])
        no_focus = deepcopy(alignment)
        del no_focus["plays"][0]["showdownFrame"]
        with self.assertRaisesRegex(ValueError, "same player's Main phase"):
            extract_paid_spells(replay, no_focus)
        focus["text"] = "Player passed focus at another Battlefield."
        with self.assertRaisesRegex(ValueError, "Focus pass must name one mapped Battlefield"):
            extract_paid_spells(replay, alignment)

    def test_batched_gold_funding_checks_unit_and_spell_payments(self):
        gold = {"id": "spent", "name": "Gold", "source": "token", "type": "Gear", "exhausted": False}
        kept = {**gold, "id": "untouched", "exhausted": True}
        rune = {"id": "rune", "cardCode": "OGN-214", "exhausted": False}
        for kind, code, final_action, importer in (("unit", "SFD-176", "move_card", extract_paid_units),
                                                    ("spell", "OGN-209", "chain_add", extract_paid_spells)):
            with self.subTest(kind=kind):
                card = {"id": "played", "cardCode": code, "type": kind}
                before = {"base": [gold, kept], "hand": [card], "runeArea": [rune], "runeDeck": [],
                          "floatingEnergy": 0, "floatingPower": 0}
                paid = {**before, "base": [kept], "runeArea": [{**rune, "exhausted": True}]}
                placed = {**paid, "hand": []}
                chain = []
                if kind == "unit":
                    placed["base"] = [kept, {**card, "exhausted": True}]
                    row = {"placementFrame": 2}
                else:
                    chain = [{"id": "chain", "byPlayerId": "actor", "sourceCardId": "played",
                              "fromZone": "hand", "card": card}]
                    row = {"declarationFrame": 2, "choice": "plain", "targets": []}
                log = {"id": "payment", "authorPlayerId": "actor", "actionKind": "resource",
                       "text": "Player paid 1E / 1P — Exhaust 1 · Gold."}
                frames = [{"actionType": action, "actorPlayerId": "actor", "state": {
                    "phase": "in_game", "activeTurnStep": "main", "turnNumber": 1, "activeTurnPlayerId": "actor",
                    "players": [{"seat": 0, "id": "actor", "board": board}],
                    "chainEntries": chain if index == 2 else [], "log": [log] if index else [],
                }} for index, (action, board) in enumerate(zip(("earlier", "payment_batch", final_action),
                                                              (before, paid, placed), strict=True))]
                replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
                row.update(paymentFrame=1, top="last", goldDomain="order")
                alignment = {"seats": [{"source": 0, "target": 1}], "plays": [row]}
                [result] = importer(replay, alignment)
                exhaust, add, play = result["answers"]
                self.assertEqual(exhaust["inferredCardPick"]["choice"]["kind"], "runeExhaust")
                self.assertEqual(add["inferredAbilityUse"]["activation"], {
                    "seat": {"n": 1}, "kind": "add", "ability": 0, "targets": [],
                    "source": {"card": {"code": "SFD-T03"}, "exhausted": False, "location": {
                        "zone": {"zone": {"player": {"p": {"n": 1}, "k": "base"}}},
                    }}, "payment": {"energy": 0, "power": []},
                })
                self.assertEqual(play["inferredCardPlay"]["play"]["payment"], {"energy": 1, "power": ["order"]})
                gold["exhausted"] = True
                with self.assertRaisesRegex(ValueError, "Gold token must be ready"):
                    importer(replay, alignment)
                gold["exhausted"] = False
                log["text"] = "Player paid 1E / 1P — Exhaust 1 · Gold · Gold."
                with self.assertRaisesRegex(ValueError, "one logged Gold payment"):
                    importer(replay, alignment)
                log["text"] = "Player paid 1E / 1P — Exhaust 1 · Gold."
                paid["base"] = [{**kept, "exhausted": False}]
                with self.assertRaisesRegex(ValueError, "must remove one Base token"):
                    importer(replay, alignment)

    def test_reaction_payment_preserves_the_existing_chain(self):
        reaction = {"id": "reaction", "cardCode": "OGN-169", "type": "spell"}
        rune = {"id": "rune", "cardCode": "OGN-126", "exhausted": False}
        before = {"hand": [reaction], "runeArea": [rune], "runeDeck": [], "floatingEnergy": 0, "floatingPower": 0}
        paid = {**before, "runeArea": [{**rune, "exhausted": True}]}
        cast = {**paid, "hand": []}
        chain = [
            {"id": "ability", "byPlayerId": "reactor", "sourceCardId": "legend", "fromZone": "legend",
             "card": {"cardCode": "RAD-153", "type": "legend"}},
            {"id": "first", "byPlayerId": "active", "sourceCardId": "older", "fromZone": "hand",
             "card": {"cardCode": "OGN-209", "type": "spell"}},
        ]
        newest = {"id": "newest", "byPlayerId": "reactor", "sourceCardId": "reaction",
                  "fromZone": "hand", "card": reaction}
        log = {"id": "payment", "authorPlayerId": "reactor", "actionKind": "resource",
               "text": "Player exhausted 1 Body rune."}
        frames = [{"actionType": action, "actorPlayerId": "reactor", "state": {
            "phase": "in_game", "activeTurnStep": "main", "turnNumber": 7, "activeTurnPlayerId": "active",
            "players": [{"seat": 0, "id": "reactor", "board": board}, {"seat": 1, "id": "active", "board": {}}],
            "chainEntries": [newest, *chain] if index == 2 else list(chain), "log": [log] if index else [],
        }} for index, (action, board) in enumerate(zip(("earlier", "rune_batch", "chain_add"), (before, paid, cast), strict=True))]
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        row = {"paymentFrame": 1, "declarationFrame": 2, "targets": [], "choice": "plain", "top": "last", "duringChain": True}
        alignment = {"seats": [{"source": 0, "target": 0}, {"source": 1, "target": 1}], "plays": [row]}
        [result] = extract_paid_spells(replay, alignment)
        existing = [
            {"ability": {"controller": {"n": 0}, "source": {"code": "RAD-153"}}},
            {"spell": {"controller": {"n": 1}, "card": {"code": "OGN-209"}}},
        ]
        self.assertEqual(result["beforeFacts"], [
            {"chainOrder": {"items": existing}},
            {"priority": {"window": {"chain": {"seat": {"n": 0}, "passes": None}}}},
        ])
        self.assertEqual(result["facts"][-1], {"chainOrder": {"items": [
            {"spell": {"controller": {"n": 0}, "card": {"code": "OGN-169"}}}, *existing,
        ]}})
        frames[-1]["state"]["chainEntries"] = [newest, *reversed(chain)]
        with self.assertRaisesRegex(ValueError, "unchanged earlier Chain"):
            extract_paid_spells(replay, alignment)
        frames[-1]["state"]["chainEntries"] = [newest, *chain]
        chain[0]["fromZone"] = "base"
        with self.assertRaisesRegex(ValueError, "visible Spells from hand or Legend abilities"):
            extract_paid_spells(replay, alignment)
        chain[0]["fromZone"] = "legend"
        row["duringChain"] = False
        with self.assertRaisesRegex(ValueError, "same player's Main phase"):
            extract_paid_spells(replay, alignment)

    def test_off_turn_spell_keeps_surplus_energy_from_two_recycled_runes(self):
        runes = [{"id": name, "cardCode": "OGN-126", "exhausted": False} for name in ("one", "two")]
        unit = {"id": "defender", "cardCode": "OGN-199", "type": "unit", "exhausted": True}
        attacker = {"id": "champion", "cardCode": "RAD-SP5", "type": "unit", "exhausted": True}
        spell = {"id": "spell", "cardCode": "SFD-097", "type": "spell"}
        before = {"hand": [spell], "runeArea": runes, "runeDeck": [], "battlefieldB": [unit],
                  "floatingEnergy": 0, "floatingPower": 0}
        paid = {**before, "runeArea": [], "runeDeck": runes, "floatingEnergy": 1}
        placed = {**paid, "hand": []}
        entry = {"id": "chain", "byPlayerId": "defender", "sourceCardId": "spell", "fromZone": "hand", "card": spell}
        log = {"id": "payment", "authorPlayerId": "defender", "actionKind": "resource",
               "text": "Player paid 1E / 2P — Exhaust 1 · Recycle 1 Body rune · Recycle 1 Body rune (+1E)."}
        attacking = {"battlefieldB": [attacker]}
        frames = [{"actionType": action, "actorPlayerId": "defender", "state": {
            "phase": "in_game", "activeTurnStep": "main", "turnNumber": 12, "activeTurnPlayerId": "attacker",
            "players": [{"seat": 0, "id": "defender", "board": board},
                        {"seat": 1, "id": "attacker", "selectedBattlefield": "Trifarian War Camp", "board": attacking}],
            "chainEntries": [entry] if index >= 2 else [], "log": [log] if index >= 1 else [],
        }} for index, (action, board) in enumerate(zip(("earlier", "payment_batch", "chain_add"), (before, paid, placed), strict=True))]
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        field = {"owner": {"n": 1}, "field": {"code": "OGN-294"}}
        target = {"card": {"code": "OGN-199"}, "location": {"battlefield": field}}
        row = {"paymentFrame": 1, "declarationFrame": 2, "targets": [target], "top": "last", "choice": "plain",
               "showdownBattlefield": "battlefieldB"}
        alignment = {"seats": [{"source": 0, "target": 0}, {"source": 1, "target": 1}],
                     "battlefields": {"battlefieldB": 1}, "plays": [row]}
        [result] = extract_paid_spells(replay, alignment)
        exhaust, recycle, second_exhaust, second_recycle, play = result["answers"]
        self.assertEqual(exhaust, second_exhaust)
        self.assertEqual(recycle, second_recycle)
        self.assertEqual(exhaust["inferredCardPick"]["choice"]["kind"], "runeExhaust")
        self.assertEqual(recycle["inferredCardPick"]["choice"]["kind"], "runeRecycle")
        self.assertTrue(recycle["inferredCardPick"]["choice"]["exhausted"])
        self.assertEqual(play["inferredCardPlay"]["play"]["payment"], {"energy": 1, "power": ["body", "body"]})
        self.assertIn({"poolResource": {"seat": {"n": 0}, "resource": "energy", "amount": 1}}, result["facts"])
        self.assertEqual(result["beforeFacts"], [{"priority": {"window": {
            "showdown": {**field, "seat": {"n": 0}, "passes": None},
        }}}])
        placed["floatingEnergy"] = 0
        with self.assertRaisesRegex(ValueError, "floating resource pool"):
            extract_paid_spells(replay, alignment)
        placed["floatingEnergy"] = 1
        log["text"] = log["text"].replace("(+1E)", "(+2E)")
        with self.assertRaisesRegex(ValueError, "logged Energy surplus"):
            extract_paid_spells(replay, alignment)
        log["text"] = log["text"].replace("(+2E)", "(+1E)")
        attacking["battlefieldB"] = []
        with self.assertRaisesRegex(ValueError, "both seats need a visible Unit"):
            extract_paid_spells(replay, alignment)

    def test_separate_rune_operations_and_source_target_arrows(self):
        mind = {"id": "mind", "cardCode": "OGN-089", "exhausted": False}
        order = {"id": "order", "cardCode": "OGN-214", "exhausted": False}
        recruit = {"id": "target", "name": "Recruit", "type": "Unit", "source": "token", "exhausted": False}
        spell = {"id": "spell", "cardCode": "RAD-152", "type": "spell"}
        before = {"hand": [spell], "base": [recruit], "runeArea": [order, mind], "runeDeck": [],
                  "floatingEnergy": 0, "floatingPower": 0}
        exhausted = {**before, "runeArea": [order, {**mind, "exhausted": True}]}
        recycled = {**exhausted, "runeArea": [order], "runeDeck": [mind]}
        funded = {**recycled, "runeArea": [{**order, "exhausted": True}]}
        placed = {**funded, "hand": []}
        entry = {"id": "chain", "byPlayerId": "actor", "sourceCardId": "spell", "fromZone": "hand", "card": spell}
        arrow = {"sourceAnchor": "chain", "sourceCardId": "chain", "targetAnchor": "board", "targetCardId": "target"}
        actions = ("earlier", "rune_batch", "rune_batch", "rune_batch", "chain_add", "target_arrow_add")
        logs = [{"id": str(index), "authorPlayerId": "actor", "actionKind": "resource", "text": f"Player {message}."}
                for index, message in enumerate(("exhausted 1 Mind rune", "recycled 1 Mind rune", "exhausted 1 Order rune"))]
        frames = [{"actionType": action, "actorPlayerId": "actor", "state": {
            "phase": "in_game", "activeTurnStep": "main", "activeTurnPlayerId": "actor", "turnNumber": 4,
            "players": [{"seat": 0, "id": "actor", "board": board}],
            "chainEntries": [entry] if index >= 4 else [], "log": logs[:index],
        }} for index, (action, board) in enumerate(zip(actions, (before, exhausted, recycled, funded, placed, placed), strict=True))]
        del frames[5]["actorPlayerId"]
        frames[5]["state"]["targetArrowsByPlayer"] = {"actor": [arrow]}
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        alignment = {"seats": [{"source": 0, "target": 1}], "plays": [{
            "paymentFrame": 1, "declarationFrame": 4, "top": "last", "targetFrames": [5], "choice": "plain",
        }]}
        [result] = extract_paid_spells(replay, alignment)
        picks = [row["inferredCardPick"]["choice"] for row in result["answers"][:-1]]
        self.assertEqual([(pick["kind"], pick["card"]["code"], pick["exhausted"]) for pick in picks], [
            ("runeExhaust", "OGN-089", False), ("runeRecycle", "OGN-089", True), ("runeExhaust", "OGN-214", False),
        ])
        play = result["answers"][-1]["inferredCardPlay"]["play"]
        self.assertEqual(play["payment"], {"energy": 2, "power": ["mind"]})
        self.assertEqual(play["targets"], [{"card": {"code": "VEN-T04"}, "exhausted": False,
                                           "location": {"zone": {"zone": {"player": {"p": {"n": 1}, "k": "base"}}}}}])
        self.assertEqual(result["facts"][0]["runeStates"]["runes"], [{"card": {"code": "OGN-214"}, "exhausted": True}])
        self.assertEqual(result["facts"][1]["recordedDeckOrder"]["cards"], [{"code": "OGN-089"}])

        reports = (
            (logs[0], "text", "Player exhausted 1 Order rune.", "changed Rune domains disagree"),
            (frames[2], "actionType", "rune_ready", "one actor's payment and declaration"),
            (arrow, "sourceCardId", "another spell", "must add one arrow from the declared Spell"),
            (arrow, "targetCardId", "another unit", "must identify one card at a mapped Base"),
        )
        for row, field, replacement, message in reports:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, message):
                original = row[field]
                row[field] = replacement
                try:
                    extract_paid_spells(replay, alignment)
                finally:
                    row[field] = original

    def test_source_hide_and_replacement_preserve_one_payment_and_one_token(self):
        tide = {"id": "tide", "cardCode": "OGN-199", "hidden": False}
        guard = {"id": "guard", "cardCode": "RAD-103", "hidden": False}
        down_tide, down_guard = {**tide, "hidden": True}, {**guard, "hidden": True}
        rune = {"id": "rune", "cardCode": "OGN-166", "exhausted": True}
        gold = {"id": "gold", "name": "Gold", "type": "Gear", "source": "token", "exhausted": True}
        start = {"hand": [tide, guard], "runeArea": [rune], "runeDeck": [], "base": [],
                 "floatingEnergy": 0, "floatingPower": 0}
        paid = {**start, "runeArea": [], "runeDeck": [rune]}
        marked = {**paid, "hand": [down_tide, guard]}
        placed = {**paid, "hand": [guard], "battlefieldA": [down_tide]}
        token = {**placed, "base": [gold]}
        returned = {**token, "hand": [tide, guard], "battlefieldA": []}
        corrected = {**returned, "hand": [tide], "battlefieldA": [down_guard]}
        boards = (start, paid, marked, placed, token, returned, {**returned, "hand": [tide, down_guard]}, corrected)
        actions = ("earlier", "rune_batch", "set_card_hidden", "move_card", "create_token", "move_card",
                   "set_card_hidden", "move_card")
        field = "Bandle Scouts' Academy"
        move_log = f"Player put a hidden card to {field}."
        logs = [(1, "resource", "Player recycled 1 Chaos rune."), (3, "board", move_log),
                (4, "board", "Player played Gold token to base."), (5, "board", "Player moved a hidden card to hand."),
                (7, "board", move_log)]
        frames = [{"actionType": action, **({"actorPlayerId": "actor"} if action != "set_card_hidden" else {}),
                   "state": {"phase": "in_game", "activeTurnStep": "main", "activeTurnPlayerId": "actor", "turnNumber": 7,
                             "players": [{"seat": 0, "id": "actor", "selectedBattlefield": field, "board": board}],
                             "chainEntries": [], "log": [{"id": str(frame), "text": text, "authorPlayerId": "actor",
                                                          "actionKind": kind} for frame, kind, text in logs if frame <= index]}}
                  for index, (action, board) in enumerate(zip(actions, boards, strict=True))]
        replay = {"format": "riftatlas-replay", "version": 1, "replay": {"frames": frames}}
        alignment = {"seats": [{"source": 0, "target": 1}], "plays": [{
            "paymentFrame": 1, "placementFrame": 3, "top": "last",
        }]}
        [first] = extract_hides(replay, alignment)
        self.assertEqual(first["answers"][1]["inferredHide"]["hide"]["card"], {"code": "OGN-199"})
        alignment["plays"][0]["correctionFrame"] = 7
        [result] = extract_hides(replay, alignment)
        pay, hide = result["answers"]
        self.assertEqual(pay["inferredCardPick"]["choice"], {
            "seat": {"n": 1}, "kind": "runeRecycle", "card": {"code": "OGN-166"}, "exhausted": True,
        })
        self.assertEqual(hide["inferredHide"]["hide"], {
            "seat": {"n": 1}, "card": {"code": "RAD-103"}, "owner": {"n": 1}, "field": {"code": "RAD-157"},
            "payment": {"energy": 0, "power": ["chaos"]},
        })
        self.assertEqual(result["settledFrame"], 7)
        self.assertEqual(result["facts"][-2]["hiddenAt"]["count"], 1)
        self.assertEqual(result["facts"][-1]["zoneContains"]["cards"], [{"code": "SFD-T03"}])
        corrected["runeDeck"] = []
        with self.assertRaisesRegex(ValueError, "another zone changes"):
            extract_hides(replay, alignment)
        corrected["runeDeck"] = [rune]
        returned["hand"] = [guard]
        with self.assertRaisesRegex(ValueError, "original facedown card must return"):
            extract_hides(replay, alignment)


if __name__ == "__main__":
    unittest.main()
