module

public import RiftboundDriver.ReplayCodec

/-! Independently transcribed observations of a replayed game. -/

public section

namespace RiftboundDriver

open Lean Riftbound

/-- The public place where a group of Units was observed. -/
inductive ReplayUnitPlace where
  /-- The Base of the controller named in the observation. -/
  | base
  /-- A Battlefield identified by its owner and printed card code. -/
  | battlefield (owner : PlayerId) (field : CardId)
deriving DecidableEq, Repr, ToJson, FromJson

/-- A Unit's visible condition, keyed by card code rather than internal object ID. -/
structure ReplayObservedUnit where
  /-- The visible card or token code. -/
  card : CardId
  /-- Whether the Unit is Exhausted. -/
  exhausted : Bool
  /-- The amount of damage currently marked on the Unit. -/
  damage : Nat
deriving DecidableEq, Repr, ToJson, FromJson

/-- A publicly visible Rune in a Base at the observed checkpoint. -/
structure ReplayObservedRune where
  /-- The visible Rune's card code. -/
  card : CardId
  /-- Whether the Rune is Exhausted. -/
  exhausted : Bool
deriving DecidableEq, Repr, ToJson, FromJson

/-- A public Unit's current Might, including modifiers, recorded with its printed code. -/
structure ReplayObservedUnitMight where
  /-- The printed card or token code. -/
  card : CardId
  /-- The Unit's current Might at the checkpoint. -/
  might : Int
deriving DecidableEq, Repr, ToJson, FromJson

/-- The visible cards attached to one observed Unit. -/
structure ReplayObservedUnitAttachments where
  /-- The Unit's visible card or token code. -/
  unit : CardId
  /-- The visible codes of all attached objects, including duplicate copies. -/
  attached : List CardId
deriving DecidableEq, Repr, ToJson, FromJson

/-- A publicly visible Chain item, without any engine object reference. -/
inductive ReplayChainItem where
  /-- A Spell and the seat that played it. -/
  | spell (controller : PlayerId) (card : CardId)
  /-- An ability and the card code of the rules text it uses. -/
  | ability (controller : PlayerId) (source : CardId)
deriving DecidableEq, Repr, ToJson, FromJson

/-- One publicly recorded resource in a seat's Pool. -/
inductive ReplayPoolResource where
  /-- Unrestricted Energy. -/
  | energy
  /-- Energy available only for Units. -/
  | unitEnergy
  /-- Energy available only for Spells. -/
  | spellEnergy
  /-- Power already assigned to a domain. -/
  | domainPower (domain : Domain)
  /-- Power that can pay any domain. -/
  | anyPower
deriving DecidableEq, Repr, ToJson, FromJson

private def ReplayPoolResource.amount (pool : RunePool) : ReplayPoolResource → Nat
  | .energy => pool.energy
  | .unitEnergy => pool.unitEnergy
  | .spellEnergy => pool.spellEnergy
  | .domainPower domain => pool.get domain
  | .anyPower => pool.any

/-- A public marker on a Unit. -/
inductive ReplayUnitMarker where
  /-- A Buff placed on the Unit. -/
  | buffed
  /-- The Unit is Stunned. -/
  | stunned
deriving DecidableEq, Repr, ToJson, FromJson

private def ReplayUnitMarker.onUnit (object : Object) : ReplayUnitMarker → Bool
  | .buffed => object.buffed
  | .stunned => object.stunned

/-- Public events identified by seats and visible card codes, without engine object IDs. -/
inductive ReplayPublicEvent where
  /-- The seat drew one card. -/
  | drew (seat : PlayerId)
  /-- The seat discarded one card. -/
  | discarded (seat : PlayerId)
  /-- The seat recycled one or more cards. -/
  | recycled (seat : PlayerId)
  /-- The card with this printed code was revealed from this seat's deck. -/
  | revealedCardCode (seat : PlayerId) (card : CardId)
  /-- One card was banished, with the acting seat and the card's owner. -/
  | banished (actor owner : PlayerId)
  /-- The card with this printed code was banished. -/
  | banishedCardCode (actor owner : PlayerId) (card : CardId)
  /-- The seat finalized playing a card. -/
  | playedCard (seat : PlayerId)
  /-- The seat finalized playing the card with this printed code. -/
  | playedCardCode (seat : PlayerId) (card : CardId)
  /-- The seat played one token. -/
  | playedToken (seat : PlayerId)
  /-- The seat played the token with this printed code. -/
  | playedTokenCode (seat : PlayerId) (card : CardId)
  /-- This seat added a Buff to a Unit. -/
  | buffedUnit (seat : PlayerId)
  /-- This seat Stunned a Unit. -/
  | stunnedUnit (seat : PlayerId)
  /-- The object with this visible card code became Exhausted. -/
  | exhaustedCard (card : CardId)
  /-- The Equipment was attached to the Unit, identified by their visible card codes. -/
  | attachedCards (gear unit : CardId)
  /-- Damage was dealt to one object. -/
  | damaged (amount : Nat)
  /-- Damage was dealt to the visible card or token with this code. -/
  | damagedCard (card : CardId) (amount : Nat)
  /-- An object died under this seat's control. -/
  | died (controller : PlayerId)
  /-- The card or token with this code died under this seat's control. -/
  | diedCard (controller : PlayerId) (card : CardId)
  /-- A visible Unit died at the Battlefield identified by its selecting seat and card code. -/
  | battlefieldUnitDied (controller owner : PlayerId) (field card : CardId)
  /-- This seat's Spell was credited with killing at least one Unit. -/
  | killedBySpell (seat : PlayerId)
  /-- The seat burned out. -/
  | burnedOut (seat : PlayerId)
  /-- The seat gained the given number of points. -/
  | pointsGained (seat : PlayerId) (points : Nat)
  /-- The seat scored by Conquer at the Battlefield selected by its owner. -/
  | battlefieldConquered (seat owner : PlayerId) (field : CardId)
deriving DecidableEq, Repr, ToJson, FromJson

private def replayEventCardWhere (visible : GameState → ObjId → Bool)
    (s : GameState) (before : Option GameState)
    (moves : List (ObjId × ObjId)) (id : ObjId) : Option CardId :=
  let current := moves.foldl (fun id (old, new) => if id == old then new else id) id
  (if visible s current then (s.obj? current).bind (·.kind.cardId?) else none) <|> (do
    let earlier ← before
    let original := moves.foldr (fun (old, new) id => if id == new then old else id) id
    guard (visible earlier original)
    (earlier.obj? original).bind (·.kind.cardId?))

private def replayEventCard := replayEventCardWhere (fun _ _ => true)

private def visibleBoardEventCard (s : GameState) (id : ObjId) : Bool :=
  match s.locate id with
  | some (.player _ .base) | some (.player _ .trash) | some (.player _ .banishment)
  | some .battlefieldZone => true
  | _ => false

/-- A removed token has no Trash object to retain its site. Use its original site only when
the movement to Trash was directly from that unchanged token. -/
private def tokenAtDeath (before : Option GameState) (events : List Event) (target : ObjId) : Option Object := do
  let earlier ← before
  let original ← events.findSome? fun
    | .moved old next (.player _ .trash) => if next == target then some old else none
    | _ => none
  let token ← earlier.obj? original
  let .token _ := token.kind | none
  guard (earlier.locate original == some .battlefieldZone && earlier.isUnit original)
  guard (!events.any (fun
    | .standardMoved id _ | .recalled id => id == original || id == target
    | .moved old next _ => (old == original && next != target) || next == original
    | _ => false))
  return token

private def ReplayPublicEvent.ofEngineEvent (s : GameState) (before : Option GameState)
    (moves : List (ObjId × ObjId)) (events : List Event) : Event → Option ReplayPublicEvent
  | .drew p => some (.drew p)
  | .discarded p .. => some (.discarded p)
  | .recycled p => some (.recycled p)
  | .revealed p id => (replayEventCard s before moves id).map (.revealedCardCode p)
  | .banished actor owner id => some ((replayEventCard s before moves id).elim
      (.banished actor owner) (.banishedCardCode actor owner))
  | .played p id => some ((replayEventCard s before moves id).elim (.playedCard p) (.playedCardCode p))
  | .tokenPlayed p id => some ((replayEventCard s before moves id).elim (.playedToken p) (.playedTokenCode p))
  | .buffedBy _ p => some (.buffedUnit p)
  | .stunnedBy _ p => some (.stunnedUnit p)
  | .exhausted target =>
    (replayEventCardWhere visibleBoardEventCard s before moves target).map .exhaustedCard
  | .attached gear unit => do
    let gearCode ← replayEventCardWhere visibleBoardEventCard s before moves gear
    let unitCode ← replayEventCardWhere visibleBoardEventCard s before moves unit
    return .attachedCards gearCode unitCode
  | .damaged target amount =>
    some ((replayEventCard s before moves target).elim (.damaged amount) (fun card => .damagedCard card amount))
  | .died target controller =>
    let onBattlefield := do
      let unit ← (do
        let some (.player _ .trash) := s.locate target | none
        guard (s.isUnit target)
        s.obj? target) <|> tokenAtDeath before events target
      let field ← unit.loc
      guard (s.locate field == some .battlefieldZone)
      let battlefield ← s.obj? field
      return ReplayPublicEvent.battlefieldUnitDied controller battlefield.owner
        (← battlefield.kind.cardId?) (← unit.kind.cardId?)
    onBattlefield <|> some ((replayEventCard s before moves target).elim (.died controller) (.diedCard controller))
  | .killedBySpell p => some (.killedBySpell p)
  | .burnedOut p => some (.burnedOut p)
  | .pointsGained p n => some (.pointsGained p n)
  | .scored p field true => do
    guard (s.locate field == some .battlefieldZone)
    let object ← s.obj? field
    let card ← object.kind.cardId?
    return .battlefieldConquered p object.owner card
  | _ => none

/-- Read the public events of one answer using the object identities before and after it. -/
def ReplayPublicEvent.observe (s : GameState) (before : Option GameState) (events : List Event) :
    List ReplayPublicEvent :=
  let moves := events.filterMap (fun | .moved old new _ => some (old, new) | _ => none)
  events.filterMap (ReplayPublicEvent.ofEngineEvent s before moves events)

private def ReplayPublicEvent.covers (actual expected : ReplayPublicEvent) : Bool :=
  match actual, expected with
  | .playedCardCode p _, .playedCard q | .playedTokenCode p _, .playedToken q |
    .diedCard p _, .died q | .battlefieldUnitDied p .., .died q => p == q
  | .battlefieldUnitDied p _ _ card, .diedCard q expected => p == q && card == expected
  | .banishedCardCode p owner _, .banished q expectedOwner => p == q && owner == expectedOwner
  | .damagedCard _ actual, .damaged expected => actual == expected
  | _, _ => actual == expected

/-- The seat with open priority, Chain priority or Focus at a visible Battlefield. -/
inductive ReplayPriority where
  /-- The turn player at neutral priority. -/
  | neutral (seat : PlayerId)
  /-- The seat that can respond to the top of the Chain. -/
  | chain (seat : PlayerId) (passes : Option Nat := none)
  /-- The seat with Focus during the Showdown. -/
  | showdown (seat owner : PlayerId) (field : CardId) (passes : Option Nat := none)
deriving DecidableEq, Repr, ToJson, FromJson

/-- Card faces recorded in a single reveal or private look during an answer. -/
structure ReplayObservedDisclosure where
  /-- None for a public reveal, or the one seat that looked privately. -/
  onlyFor : Option PlayerId
  /-- The observed faces, including the number of copies of each. -/
  cards : List CardId
deriving DecidableEq, Repr, ToJson, FromJson

/-- An entry in an independently observed sequence of game events and card faces. -/
inductive ReplayObservedEntry where
  /-- An event visible to all seats. -/
  | publicEvent (event : ReplayPublicEvent)
  /-- Card faces and their recorded audience. -/
  | disclosure (onlyFor : Option PlayerId) (cards : List CardId)
deriving DecidableEq, Repr, ToJson, FromJson

private def ReplayObservedEntry.isDisclosure : ReplayObservedEntry → Bool
  | .disclosure .. => true
  | .publicEvent _ => false

/-- The public event and disclosure, if present, from a single underlying event. -/
structure ReplayOccurrence where
  /-- The public description of the event, if any. -/
  publicEvent : Option ReplayPublicEvent
  /-- The faces disclosed by the event, if any. -/
  disclosure : Option CardDisclosure

/-- Join observations by their position in an answer. Both descriptions of a public
reveal occupy one occurrence, so one reveal cannot satisfy two entries in the sequence. -/
def ReplayOccurrence.capture (s : GameState) (before : GameState) (events : List Event)
    (disclosures : List CardDisclosure) : List ReplayOccurrence :=
  let moves := events.filterMap (fun | .moved old new _ => some (old, new) | _ => none)
  let (_, newest) := (events.zipIdx).foldl (fun (pending, newest) (event, index) =>
    let (disclosure, remaining) := match pending with
      | first :: rest => if first.eventIndex == index then (some first, rest) else (none, pending)
      | [] => (none, [])
    let publicEvent := ReplayPublicEvent.ofEngineEvent s (some before) moves events event
    (remaining, if publicEvent.isSome || disclosure.isSome then
      ⟨publicEvent, disclosure⟩ :: newest else newest)) (disclosures, [])
  newest.reverse

/-- A fact observed at a game checkpoint, expressed without engine-generated object IDs. -/
inductive ReplayObservationFact where
  /-- The turn number. -/
  | turn (number : Nat)
  /-- The current game phase. -/
  | phase (phase : Phase)
  /-- The active seat, or none during setup. -/
  | active (seat : Option PlayerId)
  /-- The visible priority or Showdown Focus and, when known, the consecutive passes. -/
  | priority (window : ReplayPriority)
  /-- The points shown for a seat, including its shared score in team games. -/
  | score (seat : PlayerId) (points : Nat)
  /-- The publicly visible unspent XP of a seat. -/
  | xp (seat : PlayerId) (amount : Nat)
  /-- The observed balance of one resource in the seat's Pool. -/
  | poolResource (seat : PlayerId) (resource : ReplayPoolResource) (amount : Nat)
  /-- The Power a seat has spent so far in the current turn. -/
  | spentPower (seat : PlayerId) (amount : Nat)
  /-- The size of a visible zone, including face-down cards or abilities on the Chain. -/
  | zoneCount (zone : Zone) (count : Nat)
  /-- All face-up card codes in a public zone, with duplicate copies and in any order. -/
  | zoneCards (zone : Zone) (cards : List CardId)
  /-- Observed copies in a public zone when the source did not show its entire contents. -/
  | zoneContains (zone : Zone) (cards : List CardId)
  /-- The controller of the indicated Battlefield, or none when it is neutral. -/
  | battlefieldControl (owner : PlayerId) (field : CardId) (controller : Option PlayerId)
  /-- The Units of one controller at the indicated Battlefield, in any order. -/
  | battlefieldUnits (owner : PlayerId) (field : CardId) (controller : PlayerId)
      (cards : List CardId)
  /-- All Units of the controller at the given public place, with exhaustion and marked damage. -/
  | unitStates (controller : PlayerId) (place : ReplayUnitPlace) (units : List ReplayObservedUnit)
  /-- Each public Rune in the seat's Base, including its exhaustion and any duplicate copies. -/
  | runeStates (seat : PlayerId) (runes : List ReplayObservedRune)
  /-- The current Might of each Unit of the controller at the given public place. -/
  | unitMights (controller : PlayerId) (place : ReplayUnitPlace) (units : List ReplayObservedUnitMight)
  /-- The codes of all Units of one controller with this marker at the given public place. -/
  | markedUnits (controller : PlayerId) (place : ReplayUnitPlace) (marker : ReplayUnitMarker)
      (cards : List CardId)
  /-- Whether time has been called. -/
  | clockCalled (called : Bool)
  /-- The observed game result, or none while the game was ongoing. -/
  | result (result : Option GameResult)
  /-- The attachment groups on all Units of one controller at the given public place. -/
  | unitAttachments (controller : PlayerId) (place : ReplayUnitPlace)
      (units : List ReplayObservedUnitAttachments)
  /-- The named seat could see these card faces in the zone at this checkpoint. -/
  | visibleZoneContains (viewer : PlayerId) (zone : Zone) (cards : List CardId)
  /-- A private source recorded the deck from top to bottom, or a slice at a zero-based offset. -/
  | recordedDeckOrder (zone : Zone) (cards : List CardId) (offset : Option Nat := none)
  /-- The publicly visible Chain, starting from its top. -/
  | chainOrder (items : List ReplayChainItem)
  /-- The number of facedown cards in the seat's Hidden zone at the named Battlefield. -/
  | hiddenAt (seat owner : PlayerId) (field : CardId) (count : Nat)
  /-- These public events occurred in order during the answer that reached this checkpoint. -/
  | eventsInOrder (events : List ReplayPublicEvent)
  /-- These public events occurred in order after the given earlier checkpoint, up to this one. -/
  | eventsAcrossAnswers (afterCheckpoint : Nat) (events : List ReplayPublicEvent)
  /-- These exact public events occurred after the checkpoint, in any order and with multiplicity. -/
  | eventsAcrossAnswersUnordered (afterCheckpoint : Nat) (events : List ReplayPublicEvent)
  /-- These public reveals and private looks occurred in order during this answer. -/
  | disclosuresInOrder (disclosures : List ReplayObservedDisclosure)
  /-- These public reveals and private looks occurred after the given checkpoint, up to this one. -/
  | disclosuresAcrossAnswers (afterCheckpoint : Nat) (disclosures : List ReplayObservedDisclosure)
  /-- Public events and disclosures interleaved after the given checkpoint, up to this one. -/
  | eventsAndDisclosuresInOrder (afterCheckpoint : Nat) (entries : List ReplayObservedEntry)
deriving DecidableEq, Repr, ToJson, FromJson

private def ReplayObservationFact.historyStart? : ReplayObservationFact → Option Nat
  | .eventsAcrossAnswers after _ | .eventsAcrossAnswersUnordered after _ | .disclosuresAcrossAnswers after _ |
    .eventsAndDisclosuresInOrder after _ => some after
  | _ => none

/-- Read observations from an earlier checkpoint up to the one currently under review. -/
structure ReplayObservationHistory where
  /-- Public events after the supplied checkpoint. -/
  publicEventsAfter : Nat → Option (List ReplayPublicEvent) := fun _ => none
  /-- Public reveals and private looks after the supplied checkpoint. -/
  disclosuresAfter : Nat → Option (List CardDisclosure) := fun _ => none
  /-- Both kinds of observation, in one chronological list. -/
  occurrencesAfter : Nat → Option (List ReplayOccurrence) := fun _ => none

/-- A position in one source's chronological series of observations. -/
structure ReplayObservationOrder where
  /-- The source series compared independently of other series. -/
  stream : String
  /-- The source index that orders rows in this series. -/
  position : Nat
deriving DecidableEq, Repr, ToJson, FromJson

/-- Facts from a source such as a scoreboard, video frame or independent game log. -/
structure ReplayObservation where
  /-- The earliest possible number of applied answers. Zero is the initial state. -/
  checkpoint : Nat
  /-- An optional source label, such as a timestamp in the match video. -/
  source? : Option String := none
  /-- The facts visible at the selected checkpoint. -/
  facts : List ReplayObservationFact
  /-- If the source could not identify the exact answer count, the last eligible checkpoint. -/
  through? : Option Nat := none
  /-- When supplied, matching checkpoints in this series must be nondecreasing in source order. -/
  order? : Option ReplayObservationOrder := none
deriving DecidableEq, Repr, ToJson, FromJson

/-- Reject reversed observation windows and invalid start checkpoints for recorded history. -/
def ReplayObservation.checkWindow (observation : ReplayObservation) : Except String Unit := do
  if let some last := observation.through? then
    if last < observation.checkpoint then
      throw s!"checkpoint {observation.checkpoint}: observation window ends before it starts ({last})"
  for fact in observation.facts do
    if let some after := fact.historyStart? then
      let last := observation.through?.getD observation.checkpoint
      unless after < last do
        throw s!"checkpoint {last}: event history must start at an earlier checkpoint"

/-- Prepare independent rows by checkpoint and grouped rows by source position. -/
def ReplayObservation.schedule (observations : List ReplayObservation) : Except String (List ReplayObservation) := do
  observations.forM ReplayObservation.checkWindow
  let (independent, ordered) := observations.partition (·.order?.isNone)
  let orders := ordered.filterMap (·.order?)
  unless decide orders.Nodup do throw "observation source positions must be distinct within each stream"
  let streams := (orders.map (·.stream)).eraseDups
  let grouped := streams.flatMap fun stream =>
    (ordered.filter (fun row => row.order?.any (·.stream == stream))).mergeSort
      (fun a b => a.order?.any fun first => b.order?.any fun second => first.position <= second.position)
  return independent.mergeSort (fun a b => a.checkpoint <= b.checkpoint) ++ grouped

/-- Does this answer need to retain faces during the automatic work between decisions? -/
def ReplayObservation.wantsDisclosures (schedule : List ReplayObservation) (checkpoint : Nat) : Bool :=
  schedule.any fun observation =>
    checkpoint <= observation.through?.getD observation.checkpoint && observation.facts.any fun
      | .disclosuresInOrder (_ :: _) => observation.checkpoint <= checkpoint
      | .disclosuresAcrossAnswers after (_ :: _) => after < checkpoint
      | .eventsAndDisclosuresInOrder after entries => after < checkpoint && entries.any (·.isDisclosure)
      | _ => false

/-- A pending private observation requests every answer in its span, including answers before
its candidate end checkpoints. -/
theorem ReplayObservation.wantsDisclosures_of_span {schedule : List ReplayObservation}
    {observation : ReplayObservation} {after checkpoint : Nat} {first : ReplayObservedDisclosure}
    {rest : List ReplayObservedDisclosure} (scheduled : observation ∈ schedule)
    (requests : .disclosuresAcrossAnswers after (first :: rest) ∈ observation.facts)
    (started : after < checkpoint) (within : checkpoint ≤ observation.through?.getD observation.checkpoint) :
    ReplayObservation.wantsDisclosures schedule checkpoint = true := by
  simp only [wantsDisclosures, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨observation, scheduled, within, .disclosuresAcrossAnswers after (first :: rest), requests,
    decide_eq_true started⟩

/-- A mixed sequence requesting a disclosure captures the required answer history. -/
theorem ReplayObservation.wantsDisclosures_of_ordered {schedule : List ReplayObservation}
    {observation : ReplayObservation} {after checkpoint : Nat} {entries : List ReplayObservedEntry}
    {audience : Option PlayerId} {cards : List CardId} (scheduled : observation ∈ schedule)
    (requests : .eventsAndDisclosuresInOrder after entries ∈ observation.facts)
    (discloses : .disclosure audience cards ∈ entries) (started : after < checkpoint)
    (within : checkpoint ≤ observation.through?.getD observation.checkpoint) :
    ReplayObservation.wantsDisclosures schedule checkpoint = true := by
  simp only [wantsDisclosures, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨observation, scheduled, within, .eventsAndDisclosuresInOrder after entries, requests, ?_⟩
  change (decide (after < checkpoint) && entries.any (·.isDisclosure)) = true
  rw [Bool.and_eq_true, List.any_eq_true]
  exact ⟨decide_eq_true started, .disclosure audience cards, discloses, rfl⟩

private def checkFactValue {α : Type} [DecidableEq α] [ToJson α]
    (label : String) (expected actual : α) : Except String Unit :=
  unless expected == actual do
    throw s!"{label}: expected {(toJson expected).compress}, replayed {(toJson actual).compress}"

private def cardCodes (cards : List CardId) : List String := cards.map (·.code)

private def checkCardSet (label : String) (expected actual : List CardId)
    (allowOther : Bool := false) : Except String Unit := do
  if allowOther then
    let mut remaining := actual
    for card in expected do
      unless remaining.contains card do
        throw s!"{label}: expected at least {repr (cardCodes expected)}, replayed {repr (cardCodes actual)}"
      remaining := remaining.erase card
  else
    unless decide (expected.Perm actual) do
      throw s!"{label}: expected {repr (cardCodes expected)}, replayed {repr (cardCodes actual)}"

private def observeSeat (s : GameState) (seat : PlayerId) : Except String Unit :=
  unless s.players.contains seat do throw s!"seat {seat.n} is outside the game"

private def zoneLabel : Zone → String
  | .player seat kind => s!"seat {seat.n} {repr kind}"
  | .battlefieldZone => "Battlefield Zone"
  | .chain => "Chain"

private def observeZone (s : GameState) (zone : Zone) (viewer? : Option PlayerId := none) :
    Except String (List (Option CardId)) := do
  unless decide (zone.Valid s.playerCount) do throw s!"{zoneLabel zone} is outside the game"
  let faces := match viewer? with
    | some viewer => s.resolutionZoneCardFaces viewer zone
    | none => s.zoneCardFaces ⟨0⟩ zone
  let some faces := faces | throw s!"{zoneLabel zone} is an engine-only zone"
  return faces

private def publicCards (s : GameState) (zone : Zone) : Except String (List CardId) := do
  match zone with
  | .player _ .hand | .player _ .hidden | .player _ .mainDeck | .player _ .runeDeck =>
    throw s!"{zoneLabel zone}: only the count can be observed here"
  | _ => return (← observeZone s zone).filterMap id

/-- Compare a supplied private order without printing the simulated card faces on failure. -/
private def checkRecordedDeckOrder (s : GameState) (zone : Zone) (cards : List CardId)
    (offset : Option Nat) : Except String Unit := do
  match zone with
  | .player seat .mainDeck | .player seat .runeDeck => observeSeat s seat
  | _ => throw "a recorded deck order requires a Main Deck or Rune Deck"
  let label := zoneLabel zone
  let deck := s.zone zone
  let ids ← match offset with
    | none => pure deck
    | some offset =>
      unless offset + cards.length ≤ deck.length do
        throw s!"{label}: recorded deck slice is outside the replayed deck"
      pure ((deck.drop offset).take cards.length)
  unless cards.length == ids.length do
    throw s!"{label}: expected {cards.length} cards in the recorded deck order, replayed {ids.length}"
  for ((expected, id), index) in (cards.zip ids).zipIdx do
    unless (s.obj? id).bind (·.kind.cardId?) == some expected do
      throw s!"{label}: recorded deck order differs at position {offset.getD 0 + index + 1}"

private def observeBattlefield (s : GameState) (owner : PlayerId) (field : CardId) :
    Except String ObjId := do
  observeSeat s owner
  let ids := s.battlefields.filter fun id =>
    (s.obj? id).any (fun o => o.owner == owner && o.kind.cardId? == some field)
  let [id] := ids | throw s!"Battlefield {field.code} from seat {owner.n} must identify one active Battlefield"
  return id

private def checkPriority (s : GameState) (expected : ReplayPriority) : Except String Unit := do
  let checkPasses (count : Option Nat) (actual : Nat) :=
    count.forM (fun passes => checkFactValue "consecutive passes" passes actual)
  match expected, s.pending with
  | .neutral seat, .priority actual :: _ =>
    observeSeat s seat
    checkFactValue "neutral priority seat" seat actual
  | .chain seat passes, .chainPass actual actualPasses :: _ =>
    observeSeat s seat
    checkFactValue "Chain priority seat" seat actual
    checkPasses passes actualPasses
  | .showdown seat owner field passes, .showdown actualField actual actualPasses :: _ =>
    observeSeat s seat
    let battlefield ← observeBattlefield s owner field
    unless actualField == battlefield do
      throw s!"Showdown: expected Battlefield {field.code} from seat {owner.n}"
    checkFactValue "Showdown Focus seat" seat actual
    checkPasses passes actualPasses
  | .neutral _, _ => throw "neutral priority is not open"
  | .chain .., _ => throw "Chain priority is not open"
  | .showdown .., _ => throw "Showdown Focus is not open"

private def observeUnitsAt (s : GameState) (controller : PlayerId) (place : ReplayUnitPlace) :
    Except String (String × List ObjId) := do
  observeSeat s controller
  match place with
  | .base =>
    let ids := (s.zone (.player controller .base)).filter
      (fun id => s.isUnit id && s.isControlledBy controller id)
    pure (s!"seat {controller.n} Units at Base", ids)
  | .battlefield owner field => do
    let id ← observeBattlefield s owner field
    pure (s!"seat {controller.n} Units at Battlefield {field.code} from seat {owner.n}",
      s.unitsOf controller id)

private def ReplayObservedUnitAttachments.sorted (group : ReplayObservedUnitAttachments) :
    ReplayObservedUnitAttachments :=
  { group with attached := group.attached.mergeSort (fun a b => a.code ≤ b.code) }

private def observeChainItem (s : GameState) (id : ObjId) : Except String ReplayChainItem := do
  let some object := s.obj? id | throw "an item in the Chain could not be read"
  return match object.kind with
  | .card _ card | .token card => .spell object.controller card
  | .chainAbility card _ _ => .ability object.controller card

/-- Match each expected entry to one later occurrence in the actual sequence. -/
def observedInOrder {Expected Actual : Type} (expected : List Expected)
    (actual : List Actual) (covers : Actual → Expected → Bool) : Bool :=
  (actual.foldl (fun remaining item => match remaining with
    | next :: rest => if covers item next then rest else remaining
    | [] => []) expected).isEmpty

/-- An independent witness that distinct occurrences cover the expected entries in order. -/
inductive ReplayMatchesInOrder {Expected Actual : Type} (covers : Actual → Expected → Bool) :
    List Expected → List Actual → Prop where
  /-- No further entries are required. -/
  | done (actual : List Actual) : ReplayMatchesInOrder covers [] actual
  /-- Leave this occurrence out of the witness. -/
  | skip {expected : List Expected} {actual : List Actual} (item : Actual) :
      ReplayMatchesInOrder covers expected actual →
      ReplayMatchesInOrder covers expected (item :: actual)
  /-- Match the first expected entry and consume this occurrence. -/
  | use {expected : List Expected} {actual : List Actual} {item : Actual} {entry : Expected} :
      covers item entry = true → ReplayMatchesInOrder covers expected actual →
      ReplayMatchesInOrder covers (entry :: expected) (item :: actual)

private theorem ReplayMatchesInOrder.dropFirst {Expected Actual : Type}
    {covers : Actual → Expected → Bool} {head : Expected} {tail : List Expected} {actual : List Actual}
    (matched : ReplayMatchesInOrder covers (head :: tail) actual) :
    ReplayMatchesInOrder covers tail actual := by
  induction actual with
  | nil => cases matched
  | cons item rest ih =>
    cases matched with
    | skip _ following => exact .skip item (ih following)
    | use _ following => exact .skip item following

private theorem observedInOrder_empty {Expected Actual : Type} (covers : Actual → Expected → Bool)
    (actual : List Actual) : observedInOrder [] actual covers = true := by
  induction actual with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The executable matcher accepts exactly the ordered witnesses with distinct occurrences. -/
theorem observedInOrder_iff {Expected Actual : Type} (covers : Actual → Expected → Bool)
    (expected : List Expected) (actual : List Actual) :
    observedInOrder expected actual covers = true ↔ ReplayMatchesInOrder covers expected actual := by
  induction actual generalizing expected with
  | nil =>
    cases expected with
    | nil => exact ⟨fun _ => .done [], fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => by contradiction, fun h => by cases h⟩
  | cons item rest ih =>
    cases expected with
    | nil => exact ⟨fun _ => .done _, fun _ => observedInOrder_empty covers _⟩
    | cons entry more =>
      by_cases hit : covers item entry = true
      · have step : observedInOrder (entry :: more) (item :: rest) covers =
            observedInOrder more rest covers := by simp [observedInOrder, hit]
        rw [step, ih]
        refine ⟨.use hit, fun matched => ?_⟩
        cases matched with
        | skip _ following => exact following.dropFirst
        | use _ following => exact following
      · have step : observedInOrder (entry :: more) (item :: rest) covers =
            observedInOrder (entry :: more) rest covers := by simp [observedInOrder, hit]
        rw [step, ih]
        refine ⟨.skip item, fun matched => ?_⟩
        cases matched with
        | skip _ following => exact following
        | use required _ => exact (hit required).elim

private def checkPublicEventOrder (label : String) (expected actual : List ReplayPublicEvent) :
    Except String Unit := do
  unless observedInOrder expected actual ReplayPublicEvent.covers do
    throw s!"{label}: expected in order {(toJson expected).compress}, replayed {(toJson actual).compress}"

private def CardDisclosure.covers (actual : CardDisclosure) (expected : ReplayObservedDisclosure) : Bool :=
  actual.onlyFor == expected.onlyFor &&
    expected.cards.all (fun card => expected.cards.count card <= actual.cards.count card)

private def checkDisclosureOrder (s : GameState) (expected : List ReplayObservedDisclosure)
    (actual : List CardDisclosure) : Except String Unit := do
  for reveal in expected do
    reveal.onlyFor.forM (observeSeat s)
  unless observedInOrder expected actual CardDisclosure.covers do
    throw "the recorded card disclosures did not occur in order for the requested audiences"

private def ReplayOccurrence.covers (actual : ReplayOccurrence) : ReplayObservedEntry → Bool
  | .publicEvent event => actual.publicEvent.any (·.covers event)
  | .disclosure audience cards => actual.disclosure.any (fun seen => CardDisclosure.covers seen ⟨audience, cards⟩)

private def checkOccurrenceOrder (s : GameState) (expected : List ReplayObservedEntry)
    (actual : List ReplayOccurrence) : Except String Unit := do
  for entry in expected do
    if let .disclosure audience _ := entry then
      audience.forM (observeSeat s)
  unless observedInOrder expected actual ReplayOccurrence.covers do
    throw "the recorded public events and card disclosures did not occur in order for the requested audiences"

private def ReplayObservationFact.check (fact : ReplayObservationFact) (s : GameState)
    (events : List Event) (disclosures : List CardDisclosure) (before : Option GameState)
    (history : ReplayObservationHistory) : Except String Unit := do
  match fact with
  | .turn number => checkFactValue "turn" number s.turn
  | .phase expectedPhase => checkFactValue "phase" expectedPhase s.phase
  | .active seat => checkFactValue "active seat" seat s.active
  | .priority expected => checkPriority s expected
  | .score seat points =>
    observeSeat s seat
    checkFactValue s!"seat {seat.n} score" points (s.pointsOf seat)
  | .xp seat amount =>
    observeSeat s seat
    checkFactValue s!"seat {seat.n} XP" amount (s.xpOf seat)
  | .poolResource seat resource amount =>
    observeSeat s seat
    checkFactValue s!"seat {seat.n} Pool {(toJson resource).compress}" amount
      (resource.amount (s.poolOf seat))
  | .spentPower seat amount =>
    observeSeat s seat
    checkFactValue s!"seat {seat.n} Power spent this turn" amount
      ((s.poolOf seat).powerSpent + s.powerSpentBeforeMain seat)
  | .zoneCount zone count =>
    checkFactValue s!"{zoneLabel zone} count" count (← observeZone s zone).length
  | .zoneCards zone cards => checkCardSet (zoneLabel zone) cards (← publicCards s zone)
  | .zoneContains zone cards => checkCardSet (zoneLabel zone) cards (← publicCards s zone) true
  | .recordedDeckOrder zone cards offset => checkRecordedDeckOrder s zone cards offset
  | .battlefieldControl owner field controller =>
    let id ← observeBattlefield s owner field
    checkFactValue s!"Battlefield {field.code} from seat {owner.n} controller" controller (s.controlOf id)
  | .battlefieldUnits owner field controller cards =>
    observeSeat s controller
    let id ← observeBattlefield s owner field
    let units := (s.unitsOf controller id).filterMap (fun unit => (s.obj? unit).bind (·.kind.cardId?))
    checkCardSet s!"seat {controller.n} Units at Battlefield {field.code} from seat {owner.n}" cards units
  | .unitStates controller place expected =>
    let (label, ids) ← observeUnitsAt s controller place
    let actual : List ReplayObservedUnit := ids.filterMap fun id => do
      let o ← s.obj? id
      let card ← o.kind.cardId?
      return ⟨card, o.exhausted, o.damage⟩
    unless decide (expected.Perm actual) do
      checkFactValue label expected actual
  | .runeStates seat expected =>
    observeSeat s seat
    let label := s!"seat {seat.n} Runes at Base"
    let actual ← (s.runesOf seat).mapM fun id => do
      let some obj := s.obj? id | throw s!"{label}: a Rune could not be read"
      let some card := obj.kind.cardId? | throw s!"{label}: a Rune's card code could not be read"
      pure ({ card, exhausted := obj.exhausted } : ReplayObservedRune)
    unless decide (expected.Perm actual) do
      checkFactValue label expected actual
  | .unitMights controller place expected =>
    let (label, ids) ← observeUnitsAt s controller place
    let actual ← ids.mapM fun id => do
      let some card := (s.obj? id).bind (·.kind.cardId?)
        | throw s!"{label}: a Unit's card code could not be read"
      let some might := s.mightNow id
        | throw s!"{label}: could not read the Might of {card.code}"
      pure ({ card, might } : ReplayObservedUnitMight)
    unless decide (expected.Perm actual) do
      checkFactValue s!"{label} Might" expected actual
  | .markedUnits controller place marker cards =>
    let (label, ids) ← observeUnitsAt s controller place
    let actual := ids.filterMap fun id => do
      let object ← s.obj? id
      if marker.onUnit object then object.kind.cardId? else none
    checkCardSet s!"{label} with marker {(toJson marker).compress}" cards actual
  | .unitAttachments controller place expected =>
    let (label, ids) ← observeUnitsAt s controller place
    let actual : List ReplayObservedUnitAttachments := ids.filterMap fun id => do
      let unit ← (s.obj? id).bind (·.kind.cardId?)
      let attached := s.inPlay.filterMap fun object => do
        let attached ← s.obj? object
        if attached.attached == some id then attached.kind.cardId? else none
      return ⟨unit, attached⟩
    unless decide ((expected.map ReplayObservedUnitAttachments.sorted).Perm
        (actual.map ReplayObservedUnitAttachments.sorted)) do
      checkFactValue s!"{label} attachments" expected actual
  | .visibleZoneContains viewer zone cards =>
    observeSeat s viewer
    let visible := (← observeZone s zone (some viewer)).filterMap id
    checkCardSet s!"{zoneLabel zone} faces visible to seat {viewer.n}" cards visible true
  | .chainOrder items =>
    checkFactValue "Chain top to bottom" items (← (s.zone .chain).mapM (observeChainItem s))
  | .hiddenAt seat owner field expected =>
    observeSeat s seat
    let id ← observeBattlefield s owner field
    let actual := (s.zone (.player seat .hidden)).countP (fun card =>
      (s.obj? card).any (·.hiddenAt == some id))
    checkFactValue s!"seat {seat.n} Hidden count at Battlefield {field.code} from seat {owner.n}" expected actual
  | .eventsInOrder expected =>
    checkPublicEventOrder "public events" expected (ReplayPublicEvent.observe s before events)
  | .eventsAcrossAnswers after expected =>
    let some actual := history.publicEventsAfter after
      | throw s!"event history after checkpoint {after} is unavailable"
    checkPublicEventOrder s!"public events after checkpoint {after}" expected actual
  | .eventsAcrossAnswersUnordered after expected =>
    let some actual := history.publicEventsAfter after
      | throw s!"event history after checkpoint {after} is unavailable"
    unless expected.all (fun event => decide (expected.count event <= actual.count event)) do
      throw s!"public events after checkpoint {after}: expected occurrences in any order {toJson expected}"
  | .disclosuresInOrder expected => checkDisclosureOrder s expected disclosures
  | .disclosuresAcrossAnswers after expected =>
    let some actual := history.disclosuresAfter after
      | throw s!"card disclosure history after checkpoint {after} is unavailable"
    checkDisclosureOrder s expected actual
  | .eventsAndDisclosuresInOrder after expected =>
    let some actual := history.occurrencesAfter after
      | throw s!"event and disclosure history after checkpoint {after} is unavailable"
    checkOccurrenceOrder s expected actual
  | .clockCalled called => checkFactValue "clock called" called s.clock.isSome
  | .result expected =>
    match expected, s.result with
    | some (.won winners), some (.won actual) =>
      unless decide (winners.Perm actual) do
        checkFactValue "game result" expected s.result
    | _, _ => checkFactValue "game result" expected s.result

/-- Check the facts together against one checkpoint's state and events. -/
def ReplayObservation.checkFacts (observation : ReplayObservation) (s : GameState)
    (events : List Event) (disclosures : List CardDisclosure) (before : Option GameState)
    (history : ReplayObservationHistory := {}) : Except String PUnit :=
  observation.facts.forM (fun fact => fact.check s events disclosures before history)

private def ReplayObservation.errorPrefix (observation : ReplayObservation) (checkpoint : Nat) : String :=
  let source := observation.source?.map (fun label => s!" ({(toJson label).compress})") |>.getD ""
  s!"checkpoint {checkpoint}: observation{source}"

private def checkEligibleObservation (checkpoint : Nat) (check : ReplayObservation → Except String PUnit)
    (observation : ReplayObservation) : Except String (Option ReplayObservation) :=
  let errorPrefix := observation.errorPrefix checkpoint
  let last := observation.through?.getD observation.checkpoint
  if last < checkpoint then .error s!"{errorPrefix}: its last eligible checkpoint was {last}"
  else match check observation with
    | .ok () => .ok none
    | .error reason =>
      if checkpoint < last then .ok (some observation)
      else if observation.through?.isSome then
        .error s!"{errorPrefix}: no match in checkpoints {observation.checkpoint} through {last}: {reason}"
      else .error s!"{errorPrefix}: {reason}"

private def checkAtUsing {Error : Type} (schedule : List ReplayObservation) (checkpoint : Nat)
    (check : ReplayObservation → Except Error (Option ReplayObservation)) :
    Except Error (List ReplayObservation) :=
  let (eligible, later) := schedule.span (fun observation => observation.checkpoint <= checkpoint)
  (eligible.filterMapM check).map (· ++ later)

/-- An observation that stopped the checkpoint, used to locate its input row. -/
structure ReplayObservationFailure where
  /-- The original observation being checked. -/
  observation : ReplayObservation
  /-- The diagnostic shown by an ordinary observation check. -/
  message : String

private def checkOrderedRow (checkpoint : Nat)
    (check : ReplayObservation → Except String (Option ReplayObservation))
    (waiting : List String) (row : ReplayObservation) : Except ReplayObservationFailure (Bool × List String) := do
  let stream := row.order?.map (·.stream)
  let suspend := (false, stream.toList ++ waiting)
  if stream.any waiting.contains then
    let last := row.through?.getD row.checkpoint
    if last <= checkpoint then
      let name := stream.getD ""
      throw ⟨row, s!"{row.errorPrefix checkpoint}: an earlier observation in stream {toJson name |>.compress} did not match by checkpoint {last}"⟩
    return (false, waiting)
  if checkpoint < row.checkpoint then return suspend
  let pending ← (check row).mapError (⟨row, ·⟩)
  return if pending.isSome then suspend else (true, waiting)

private def checkOrderedUsing (checkpoint : Nat)
    (check : ReplayObservation → Except String (Option ReplayObservation))
    (waiting : List String) : List ReplayObservation → Except ReplayObservationFailure (List ReplayObservation)
  | [] => .ok []
  | row :: later => do
    let (matched, waiting) ← checkOrderedRow checkpoint check waiting row
    let pending ← checkOrderedUsing checkpoint check waiting later
    return if matched then pending else row :: pending

/-- Validate observations at a checkpoint, respecting any declared source order. -/
def ReplayObservation.checkAt (schedule : List ReplayObservation) (checkpoint : Nat)
    (s : GameState) (events : List Event := []) (disclosures : List CardDisclosure := [])
    (before : Option GameState := none) (history : ReplayObservationHistory := {}) :
    Except String (List ReplayObservation) :=
  let check := checkEligibleObservation checkpoint
    (fun observation => observation.checkFacts s events disclosures before history)
  if schedule.any (·.order?.isSome) then
    (checkOrderedUsing checkpoint check [] schedule).mapError (·.message)
  else checkAtUsing schedule checkpoint check

/-- Use the same scheduled checks and keep the original row on error. -/
def ReplayObservation.checkAtDetailed (schedule : List ReplayObservation) (checkpoint : Nat)
    (s : GameState) (events : List Event := []) (disclosures : List CardDisclosure := [])
    (before : Option GameState := none) (history : ReplayObservationHistory := {}) :
    Except ReplayObservationFailure (List ReplayObservation) :=
  let check := checkEligibleObservation checkpoint
    (fun observation => observation.checkFacts s events disclosures before history)
  if schedule.any (·.order?.isSome) then checkOrderedUsing checkpoint check [] schedule
  else checkAtUsing schedule checkpoint (fun row => (check row).mapError (⟨row, ·⟩))

private theorem filterMapM_erase_observation_error (eligible : List ReplayObservation)
    (check : ReplayObservation → Except String (Option ReplayObservation)) :
    (eligible.filterMapM (fun row => (check row).mapError (fun msg : String =>
      ReplayObservationFailure.mk row msg))).mapError (·.message) = eligible.filterMapM check := by
  induction eligible with
  | nil => rfl
  | cons row rest ih =>
    rw [List.filterMapM_cons, List.filterMapM_cons]
    cases result : check row with
    | error message => rfl
    | ok kept =>
      cases kept with
      | none => exact ih
      | some observation =>
        let detailed := rest.filterMapM
          (fun candidate => (check candidate).mapError (ReplayObservationFailure.mk candidate))
        change (detailed.map (observation :: ·)).mapError (·.message) =
          (rest.filterMapM check).map (observation :: ·)
        have erased : detailed.mapError (·.message) = rest.filterMapM check := ih
        rw [← erased]
        cases detailed <;> rfl

/-- Dropping the source row leaves the same success, pending schedule, or diagnostic. -/
theorem ReplayObservation.checkAtDetailed_erase (schedule : List ReplayObservation) (checkpoint : Nat)
    (s : GameState) (events : List Event) (disclosures : List CardDisclosure) (before : Option GameState)
    (history : ReplayObservationHistory) :
    (ReplayObservation.checkAtDetailed schedule checkpoint s events disclosures before history).mapError (·.message) =
      ReplayObservation.checkAt schedule checkpoint s events disclosures before history := by
  let check := checkEligibleObservation checkpoint fun row => row.checkFacts s events disclosures before history
  let due (row : ReplayObservation) := decide (row.checkpoint <= checkpoint)
  let report (row : ReplayObservation) := (check row).mapError (ReplayObservationFailure.mk row)
  unfold checkAtDetailed checkAt
  split
  · rfl
  change (checkAtUsing schedule checkpoint report).mapError _ = checkAtUsing schedule checkpoint check
  unfold checkAtUsing
  cases schedule.span due with
  | mk eligible later =>
    have erased := filterMapM_erase_observation_error eligible check
    change (eligible.filterMapM report).mapError _ = _ at erased
    change ((eligible.filterMapM report).map _).mapError _ = (eligible.filterMapM check).map _
    rw [← erased]
    cases eligible.filterMapM report <;> rfl

private theorem checkEligible_keeps_original {index : Nat}
    {check : ReplayObservation → Except String PUnit} {source pending : ReplayObservation}
    (h : checkEligibleObservation index check source = .ok (some pending)) : source = pending := by
  simp only [checkEligibleObservation] at h
  split at h
  · contradiction
  · split at h
    · cases h
    · split at h
      · cases h
        rfl
      · split at h <;> contradiction

private theorem checkEligible_discharge {index : Nat}
    {check : ReplayObservation → Except String PUnit} {observation : ReplayObservation}
    (h : checkEligibleObservation index check observation = .ok none) :
    index ≤ observation.through?.getD observation.checkpoint ∧ check observation = .ok () := by
  simp only [checkEligibleObservation] at h
  split at h
  · contradiction
  · rename_i onTime
    refine ⟨Nat.le_of_not_lt onTime, ?_⟩
    split at h
    · assumption
    · split at h
      · cases h
      · split at h <;> contradiction

private theorem span_replay (p : ReplayObservation → Bool) (schedule : List ReplayObservation) :
    schedule.span p = (schedule.takeWhile p, schedule.dropWhile p) := by
  have loop (acc : List ReplayObservation) :
      List.span.loop p schedule acc =
        (acc.reverse ++ schedule.takeWhile p, schedule.dropWhile p) := by
    induction schedule generalizing acc with
    | nil => simp [List.span.loop]
    | cons next rest ih =>
      cases eligible : p next <;>
        simp [List.span.loop, List.takeWhile, List.dropWhile, eligible, ih, List.append_assoc]
  simpa [List.span] using loop []

private theorem discharge_of_removed {index : Nat} {check : ReplayObservation → Except String PUnit}
    {eligible pending : List ReplayObservation} {observation : ReplayObservation}
    (ran : eligible.filterMapM (checkEligibleObservation index check) = .ok pending)
    (member : observation ∈ eligible) (removed : observation ∉ pending) :
    checkEligibleObservation index check observation = .ok none := by
  induction eligible generalizing pending with
  | nil => simp at member
  | cons first rest ih =>
    rw [List.filterMapM_cons] at ran
    rcases List.mem_cons.mp member with same | inRest
    · subst first
      cases h : checkEligibleObservation index check observation with
      | error error => simp [h, bind, Except.bind] at ran
      | ok option =>
        cases option with
        | none => rfl
        | some kept =>
          have original := checkEligible_keeps_original h
          subst kept
          cases later : rest.filterMapM (checkEligibleObservation index check) with
          | error error => simp [h, later, bind, Except.bind] at ran
          | ok remaining =>
            simp only [h, later, bind, Except.bind] at ran
            change (Except.ok (observation :: remaining) : Except String _) = .ok pending at ran
            have same := Except.ok.inj ran
            subst pending
            exact (removed List.mem_cons_self).elim
    · cases h : checkEligibleObservation index check first with
      | error error => simp [h, bind, Except.bind] at ran
      | ok option =>
        cases option with
        | none => exact ih (by simpa [h, bind, Except.bind] using ran) inRest removed
        | some kept =>
          cases later : rest.filterMapM (checkEligibleObservation index check) with
          | error error => simp [h, later, bind, Except.bind] at ran
          | ok remaining =>
            simp only [h, later, bind, Except.bind] at ran
            change (Except.ok (kept :: remaining) : Except String _) = .ok pending at ran
            have same := Except.ok.inj ran
            subst pending
            exact ih later inRest (fun hm => removed (List.mem_cons_of_mem _ hm))

private theorem checkIndependentAt_removed_matched {schedule pending : List ReplayObservation}
    {index : Nat} {s : GameState} {events : List Event} {disclosures : List CardDisclosure}
    {before : Option GameState} {history : ReplayObservationHistory} {observation : ReplayObservation}
    (ran : checkAtUsing schedule index (checkEligibleObservation index (fun row =>
      row.checkFacts s events disclosures before history)) = .ok pending)
    (member : observation ∈ schedule) (removed : observation ∉ pending) :
    observation.checkpoint ≤ index ∧ index ≤ observation.through?.getD observation.checkpoint ∧
      observation.checkFacts s events disclosures before history = .ok () := by
  let due (row : ReplayObservation) := decide (row.checkpoint ≤ index)
  change (
    let (eligible, later) := schedule.span due
    (eligible.filterMapM
      (checkEligibleObservation index (fun row => row.checkFacts s events disclosures before history))).map
      (· ++ later)) = .ok pending at ran
  rw [span_replay] at ran
  dsimp only at ran
  cases result : (schedule.takeWhile due).filterMapM
      (checkEligibleObservation index (fun row => row.checkFacts s events disclosures before history)) with
  | error error => simp [result, Except.map] at ran
  | ok unmatched =>
    simp [result, Except.map] at ran
    subst pending
    have later : observation ∉ schedule.dropWhile due :=
      fun h => removed (List.mem_append_right _ h)
    have inDue : observation ∈ schedule.takeWhile due := by
      have both : observation ∈ schedule.takeWhile due ++ schedule.dropWhile due := by simpa using member
      exact (List.mem_append.mp both).resolve_right later
    have within : due observation = true := List.all_eq_true.mp List.all_takeWhile _ inDue
    have verified := discharge_of_removed result inDue (fun h => removed (List.mem_append_left _ h))
    exact ⟨of_decide_eq_true within, checkEligible_discharge verified⟩

private theorem checkOrderedRow_discharges {index : Nat}
    {check : ReplayObservation → Except String (Option ReplayObservation)}
    {waiting remaining : List String} {row : ReplayObservation}
    (checked : checkOrderedRow index check waiting row = .ok (true, remaining)) :
    row.checkpoint ≤ index ∧ check row = .ok none := by
  simp only [checkOrderedRow] at checked
  split at checked
  · split at checked <;> cases checked
  · split at checked
    · cases checked
    · rename_i due
      cases result : check row with
      | error error => simp [result, Except.mapError, bind, Except.bind] at checked
      | ok pending =>
        cases pending with
        | none => exact ⟨Nat.le_of_not_lt due, rfl⟩
        | some next => simp [result, Except.mapError, bind, Except.bind, pure, Except.pure] at checked

private theorem checkOrderedUsing_removed {index : Nat}
    {check : ReplayObservation → Except String (Option ReplayObservation)} {waiting : List String}
    {schedule pending : List ReplayObservation} {row : ReplayObservation}
    (checked : checkOrderedUsing index check waiting schedule = .ok pending)
    (member : row ∈ schedule) (removed : row ∉ pending) :
    row.checkpoint ≤ index ∧ check row = .ok none := by
  induction schedule generalizing pending waiting with
  | nil => simp at member
  | cons head rest ih =>
    simp only [checkOrderedUsing] at checked
    cases first : checkOrderedRow index check waiting head with
    | error error => simp [first, bind, Except.bind] at checked
    | ok decision =>
      obtain ⟨matched, waiting'⟩ := decision
      cases other : checkOrderedUsing index check waiting' rest with
      | error error => simp [first, other, bind, Except.bind] at checked
      | ok kept =>
        cases matched with
        | false =>
          simp [first, other, bind, Except.bind, pure, Except.pure] at checked
          subst pending
          rcases List.mem_cons.mp member with same | found
          · subst head
            exact (removed List.mem_cons_self).elim
          · exact ih other found (fun h => removed (List.mem_cons_of_mem _ h))
        | true =>
          simp [first, other, bind, Except.bind, pure, Except.pure] at checked
          subst pending
          rcases List.mem_cons.mp member with same | found
          · subst head
            exact checkOrderedRow_discharges first
          · exact ih other found removed

/-- An observation removed by a successful checkpoint check matched every fact within its window. -/
theorem ReplayObservation.checkAt_removed_matched {schedule pending : List ReplayObservation}
    {index : Nat} {s : GameState} {events : List Event} {disclosures : List CardDisclosure}
    {before : Option GameState} {history : ReplayObservationHistory} {observation : ReplayObservation}
    (ran : ReplayObservation.checkAt schedule index s events disclosures before history = .ok pending)
    (member : observation ∈ schedule) (removed : observation ∉ pending) :
    observation.checkpoint ≤ index ∧ index ≤ observation.through?.getD observation.checkpoint ∧
      observation.checkFacts s events disclosures before history = .ok () := by
  let check := checkEligibleObservation index fun row => row.checkFacts s events disclosures before history
  simp only [ReplayObservation.checkAt] at ran
  split at ran
  · change (checkOrderedUsing index check [] schedule).mapError _ = .ok pending at ran
    cases checked : checkOrderedUsing index check [] schedule with
    | error error => simp [checked, Except.mapError] at ran
    | ok rows =>
      simp [checked, Except.mapError] at ran
      subst pending
      have ⟨due, verified⟩ := checkOrderedUsing_removed checked member removed
      exact ⟨due, checkEligible_discharge verified⟩
  · exact checkIndependentAt_removed_matched ran member removed

end RiftboundDriver

end
