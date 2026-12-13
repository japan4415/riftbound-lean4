module

public import Riftbound.Card.IR.Value

/-!
# The effect IR: amounts, selectors and conditions

The expressions an effect reads the game with (design.md §7.2). They are one family of types
that refer to each other: an amount can count what a selector picks, a selector can ask for objects
whose Might is compared to an amount, and a condition compares amounts and asks about selectors.

A recursive type here never holds a `List` or an `Option` of itself: v4.36.0 cannot derive
`DecidableEq` for a nested inductive type (lean-guidelines.md §5.4). The one list that is needed,
the filters of a selector, is a list type of its own, in the same `mutual` block.
-/

@[expose] public section

namespace Riftbound

mutual

/-- A number an effect computes. -/
inductive Amount where
  /-- A constant. -/
  | const (n : Nat)
  /-- The X chosen when the card is played (CR 355). -/
  | x
  /-- A bound variable. -/
  | var (v : VarId)
  /-- The amount carried by an event a replacement ability changes or a reflexive ability
  reads. -/
  | eventAmount
  /-- The Might of the object shown off during finalization (CR 832). -/
  | shownOffMight
  /-- The number of Power symbols on the object shown off during finalization (CR 832). -/
  | shownOffPower
  /-- How many turns the players have taken so far. -/
  | turnsTaken (p : PlayerSel)
  /-- How many objects the selector matches. -/
  | count (s : Selector)
  /-- The Might of an object. -/
  | mightOf (s : Selector)
  /-- An increase that raises the first Unit's actual Might to the second's (CR 143.2.c.1, 479.4.c). -/
  | mightIncreaseTo (unit reference : Selector)
  /-- The damage currently marked on the selected objects (CR 142.4). -/
  | damageOn (s : Selector)
  /-- The Energy cost of an object. -/
  | costOf (s : Selector)
  /-- The number of Power symbols in the cost of an object. -/
  | powerCostOf (s : Selector)
  /-- The XP of the player the effect belongs to. -/
  | xp
  /-- How many points the player still needs to win. -/
  | pointsLeft
  /-- The points of the players. -/
  | points (p : PlayerSel)
  /-- The Victory Score of the game (CR 194). -/
  | victoryScore
  /-- The highest Might among the objects (0 if there are none). -/
  | highestMight (s : Selector)
  /-- The number the keyword carries, summed over the objects ("my [Assault]"). -/
  | kwAmount (s : Selector) (k : Keyword)
  /-- How many cards the player has played this turn. -/
  | cardsPlayed
  /-- How many Spells the player has played this turn that chose an enemy object. -/
  | spellsChoseEnemy
  /-- How much Power the player has paid since their Rune Pool was last emptied. -/
  | powerSpent
  /-- How many Gear the player has played this turn. -/
  | gearsPlayed
  /-- How many Equipment the player has played this turn. -/
  | equipmentPlayed
  /-- The excess damage the player assigned to enemy Units in the Combat that led to this Conquer. -/
  | excess
  /-- How many points the player scored this turn by holding (one for each Battlefield held). -/
  | heldPoints
  /-- How many Standard Moves the object made this turn. -/
  | movesThisTurn
  /-- How many notes of the effect the object has this turn (for the player who made them). -/
  | notes (e : TurnEffect)
  /-- The Energy that was paid to play the object (0 if it was played for nothing). -/
  | energyPaid
  /-- The printed Energy of the Gear returned to pay the source's additional cost. -/
  | returnedGearEnergy
  /-- How many instances of Empowered the source currently has (CR 442.1.c.1). -/
  | empowerCount
  /-- The number of cards in a player's hand. -/
  | handSize (p : PlayerSel)
  /-- The sum. -/
  | add (a b : Amount)
  /-- The difference. It is never negative: a subtraction below zero is zero. -/
  | sub (a b : Amount)
  /-- The product. -/
  | mul (a b : Amount)
  /-- The smaller of two amounts. -/
  | min (a b : Amount)
  /-- The larger of two amounts. -/
  | max (a b : Amount)
deriving DecidableEq, Repr, Hashable

/-- A property an object can have, used to pick objects. -/
inductive Filter where
  /-- An actual card, rather than a token, copy, or ability. -/
  | physicalCard
  /-- Has the card type. -/
  | ofType (t : CardType)
  /-- Has the supertype. -/
  | ofSupertype (s : Supertype)
  /-- Has the tag. -/
  | tag (t : Tag)
  /-- Has the name. -/
  | named (name : String)
  /-- Has the card name of the source, including its subtitle (CR 132). -/
  | sameNameAsSource
  /-- In its owner's Chosen Champion registration, including same-name copies (CR 103.3.a.3). -/
  | chosenChampion
  /-- Has the keyword. -/
  | hasKeyword (k : Keyword)
  /-- Has the domain. -/
  | domain (d : Domain)
  /-- Its Might compares to the amount. -/
  | might (op : Cmp) (a : Amount)
  /-- Its Energy cost compares to the amount. -/
  | cost (op : Cmp) (a : Amount)
  /-- Its Power cost (the number of Power it asks for) compares to the amount. -/
  | powerCost (op : Cmp) (a : Amount)
  /-- Is a Battlefield an opponent of the object's controller controls. -/
  | controlledByOpponent
  /-- Has a number of Units at this Battlefield that satisfies the comparison. -/
  | unitsHere (op : Cmp) (n : Nat)
  /-- Made its last move this turn from the Battlefield the object the effect belongs to is. -/
  | movedFromHere
  /-- The object made a Move on the current turn (CR 447). -/
  | movedThisTurn
  /-- The object has the specified record from this turn, including records kept on death. -/
  | notedOn (kind : TurnEffect)
  /-- It left the board from the Battlefield the object is at (or is): a unit returned to a hand or
  killed from here (Ripper's Bay). -/
  | leftFromHere
  /-- Is exhausted. -/
  | exhausted
  /-- The object is at a Battlefield (not at a Base). -/
  | onBattlefield
  /-- The object is at a Battlefield recorded by the triggering event (CR 477.3.b). -/
  | atEventBattlefield (recorded : Option (List ObjId) := none)
  /-- Is one of the objects recorded when a group triggered this ability. -/
  | inTriggerGroup (recorded : List ObjId := [])
  /-- The unit is at a Battlefield with an active Showdown (CR 341). -/
  | atShowdown
  /-- The unit is in combat with an enemy unit of the given domain. -/
  | combatsEnemyOfDomain (domain : Domain)
  /-- A finalized enemy spell of the given domain currently chooses this unit. -/
  | chosenByEnemySpellOfDomain (domain : Domain)
  /-- A Spell whose effect has no choice to make when it is played. -/
  | noChoices
  /-- The Energy cost is less than the points of the player the effect belongs to. -/
  | costBelowPoints
  /-- A Battlefield with room for one more hidden card (CR 811). -/
  | hideRoom
  /-- The card has a passive ability that lets the Units of its player be played to an open
  Battlefield. -/
  | permitsOpenPlay
  /-- Is ready. -/
  | ready
  /-- Has damage. -/
  | damaged
  /-- Was dealt positive damage this turn, even if subsequently healed (CR 418-419). -/
  | damagedThisTurn
  /-- Has lethal damage: damage that is not 0 and at least its Might (CR 142.4.b). -/
  | lethal
  /-- Is stunned. -/
  | stunned
  /-- Has a buff. -/
  | buffed
  /-- Is Mighty (its Might is at least 5). -/
  | mighty
  /-- Has an object attached. -/
  | attached
  /-- Is an attacker in the combat. -/
  | attacker
  /-- Is a defender in the combat. -/
  | defender
  /-- Is not the object the effect belongs to ("another"). -/
  | notSelf
  /-- Does not have the property. -/
  | not (f : Filter)
  /-- Satisfies one of the two filters. -/
  | either (a b : Filter)
  /-- Satisfies both filters. -/
  | both (a b : Filter)
  /-- Is a card hidden face down (CR 811). -/
  | hidden
  /-- Is among the first `n` cards of the Main Deck or of the Rune Deck of its owner. -/
  | top (n : Nat)
  /-- Is one of the cards recorded by the current Look. -/
  | lookedAt
  /-- Is a Battlefield nobody controls: an open Battlefield. -/
  | openBf
  /-- The Battlefield the player of `self` scored this turn. -/
  | scoredByMine
  /-- The Battlefield the player of `self` conquered this turn (scored, but not by holding it). -/
  | conqueredByMine
  /-- The object is controlled by the same player as the object `s` stands for. -/
  | sameController (s : Selector)
  /-- The object is owned by the player targeted in this slot (CR 127, 355.7). -/
  | ownedByPlayerTarget (i : Nat)
  /-- The current effect revealed this card (CR 425.3.a.1). -/
  | revealedByEffect
  /-- Gives Legends the ability to attach Equipment (it has the passive `legendsAttach`). -/
  | givesLegendsAttach
  /-- The card copies the text of the Unit it is attached to (it has `copiesUnitText`). -/
  | copiesText
  /-- The object was taken by a Unit of the same card as `self` (it goes back when that leaves). -/
  | takenByMyCard
  /-- The same, whoever controls the object now (it may have been given back already). -/
  | wasTakenByMyCard
  /-- Was banished by the Equipment that was attached to it as it died (The Zero Drive). -/
  | banishedWithMe
  /-- The card was played this turn from somewhere other than a hand. -/
  | playedFromElsewhere
  /-- The card was played this turn. -/
  | playedThisTurn
  /-- The card was played last: no card of any player was played after it. -/
  | playedLast
  /-- The card is in its owner's hand. -/
  | inHandZone
  /-- The card is in its owner's Trash. -/
  | inTrashZone
  /-- The object is Empowered (CR 442). -/
  | empowered
  /-- Units can be played to this Battlefield (it says no units can be played here: no). -/
  | unitsPlayable
  /-- The Battlefield where the player of `self` is attacking. -/
  | attackedByMine
  /-- Is a Battlefield where a unit of another player than the one the effect belongs to is. -/
  | enemyOccupied
  /-- Is a Battlefield where a unit of the player the effect belongs to is (Ambush). -/
  | myUnitsHere
  /-- Is a Battlefield where exactly one unit of the other players is, and no other of theirs
  (an enemy unit is alone there). -/
  | enemyAlone
  /-- Is a Battlefield its controller of the object the effect belongs to controls. -/
  | controlled
  /-- Is the object a selector names (`self`, a chosen object or a variable). -/
  | sameAs (s : Selector)
  /-- Is at the place the selector gives (a Battlefield, for example the one that was chosen). -/
  | at_ (s : Selector)
  /-- Is the only unit of its side in the combat ("alone"). -/
  | alone
  /-- Is attached to the object the selector names (`self`, a chosen object or a variable). -/
  | attachedTo (s : Selector)
  /-- Is attached to a unit: an Equipment that is not detached. -/
  | isAttached
  /-- Is a token. -/
  | token
  /-- Is a Chain item that chooses a friendly Unit or Gear. -/
  | choosesFriendly
  /-- Made its last move from a Battlefield. -/
  | fromBattlefield
  /-- Its Might is less than the Might of the object the selector names (`self`, a chosen object or a
  variable). -/
  | mightLtOf (s : Selector)
  /-- Has a tag the object the effect belongs to gained or was told to name (The List). -/
  | sharesGainedTag
  /-- The player of the object the effect belongs to has at least this much XP (Conscription: the
  Might of what it can choose depends on the XP it can spend). -/
  | xpAtLeast (n : Nat)
  /-- Is a spell or ability that chooses the object the selector names, and no other object of its
  controller (Repulse). -/
  | choosesOnly (s : Selector)
deriving DecidableEq, Repr, Hashable

/-- A list of filters. -/
inductive FilterList where
  /-- No filter. -/
  | nil
  /-- A filter, then the rest. -/
  | cons (f : Filter) (rest : FilterList)
deriving DecidableEq, Repr, Hashable

/-- Some objects of the game. -/
inductive Selector where
  /-- The object the effect belongs to ("me", "this"). -/
  | self
  /-- The object chosen into a slot when the card was played (Choose) (CR 355). -/
  | slot (i : Nat)
  /-- The objects chosen into the slots from the slot `i` on (a choice of several objects). -/
  | slotsFrom (i : Nat)
  /-- The object a `forEach` or a trigger is about. -/
  | it
  /-- A bound variable. -/
  | var (v : VarId)
  /-- Objects picked while the effect resolves, or all that match (Pick) (CR 355). -/
  | pick (q : Quantity) (side : Side) (place : Place) (fs : FilterList)
  /-- The revealed cards of this side that are still in their owners' Main Decks. -/
  | revealedDeck (side : Side)
  /-- The object another one is attached to. -/
  | attachedTo (s : Selector)
  /-- The objects attached to another one. -/
  | attachments (s : Selector)
  /-- The Battlefields the objects are at (a Unit in a Base is at none). -/
  | locationOf (s : Selector)
  /-- The objects recorded by the linked instruction that fired this ability. -/
  | eventObjects
deriving DecidableEq, Repr, Hashable

/-- A question about the game. -/
inductive Condition where
  /-- Always true. -/
  | always
  /-- Not. -/
  | not (c : Condition)
  /-- Both. -/
  | and (a b : Condition)
  /-- Either. -/
  | or (a b : Condition)
  /-- Two amounts compare. -/
  | cmp (op : Cmp) (a b : Amount)
  /-- At least one object matches the selector. -/
  | exists (s : Selector)
  /-- At least one opponent individually controls more Runes than the player. -/
  | fewerRunesThanOpponent
  /-- The object matches the filter. -/
  | matches (s : Selector) (f : Filter)
  /-- The unit is Empowered (CR 828). -/
  | empowered (s : Selector)
  /-- The source was Empowered when it left the Board, for its Deathknell (CR 828). -/
  | leftEmpowered
  /-- Legion: another card was played this turn (CR 812). -/
  | legion
  /-- An additional cost was paid when the object was played (CR 357.2). -/
  | paid
  /-- The optional discard cost of playing this card was paid (CR 357.2). -/
  | discardPaid
  /-- An object was shown off for this play (CR 832). -/
  | showedOff
  /-- The controller has played another card this turn, as the ability is used (CR 812). -/
  | playedAnother
  /-- The player finalized a card of this type this turn (CR 420.4.b). -/
  | finalizedType (kind : CardType)
  /-- An opponent finalized a Spell other than the selected Spell this turn (CR 420.4.b). -/
  | opponentFinalizedOtherSpell (target : Selector)
  /-- The selected permanent was the player's first resolved play of this type this turn
  (CR 383.1, 420.4.a). -/
  | firstResolvedType (kind : CardType) (played : Selector)
  /-- The player's Rune Pool can pay the cost. -/
  | canPay (c : Cost)
  /-- A unit of an opponent has died this turn. -/
  | enemyUnitDied
  /-- The object has been noted this turn for the player with the effect. -/
  | marked (e : TurnEffect)
  /-- The object came into play from Hidden. -/
  | fromHidden
  /-- The player assigned at least `n` excess damage to enemy Units in the Combat of this Conquer. -/
  | excessAtLeast (n : Nat)
  /-- The player has the effect noted this turn. -/
  | noted (e : TurnEffect)
  /-- The player or a teammate has the effect noted this turn (CR 491.8.e). -/
  | friendlyNoted (e : TurnEffect)
  /-- The player has a passive ability that lets them hide a card for one Energy (Swift Scout). -/
  | hidesWithEnergy
  /-- The player has a card in play, or a Legend, that is the card (Heimerdinger). -/
  | hasFriendlyCard (id : CardId)
  /-- The object an ability watches (its first slot) was noted with the effect for its player when
  it died, this turn. -/
  | diedWith (e : TurnEffect)
  /-- The player has discarded a card this turn. -/
  | discardedThisTurn
  /-- It is the turn of the player the effect belongs to. -/
  | yourTurn
  /-- It is the turn of an opponent of the player the effect belongs to (CR 491.8). -/
  | opponentTurn
  /-- A combat is going on. -/
  | inCombat
  /-- A combat is going on at the place `self` is (or was, if it has died there). -/
  | inCombatHere
  /-- The player has a Legend that is ready. -/
  | legendReady
  /-- The Battlefield the object is at was conquered this turn while it was open. -/
  | openConquered
  /-- The player controls a card face down (Hidden). -/
  | hasHidden
  /-- The player controls a facedown card at the source's Battlefield (CR 811). -/
  | hasHiddenHere
  /-- The player spent at least `n` Energy to play a Spell this turn. -/
  | spentOnSpell (n : Nat)
  /-- A showdown is going on. -/
  | inShowdown
  /-- The Beginning Phase is going on. -/
  | beginningPhase
  /-- A showdown is going on, at any Battlefield. -/
  | showdownNow
  /-- The player has drawn exactly `n` cards this turn. -/
  | drewCards (n : Nat)
  /-- The player the effect works for controls the Battlefield the object is at. -/
  | iControlHere
  /-- The point being scored comes from this source. -/
  | scoreFrom (src : ScoreSource)
  /-- At least one opponent is within the given number of points of the Victory Score. -/
  | opponentNearVictory (distance : Nat)
deriving DecidableEq, Repr, Hashable

end

end Riftbound

end
