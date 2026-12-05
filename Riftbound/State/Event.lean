module

public import Riftbound.State.Zone
public import Riftbound.State.Phase
public import Riftbound.Card.IR.Basic

/-!
# Events

What happened, as data: the record `step` returns next to the new state (design.md §6.6). The
stage where replacement effects rewrite an event before it is applied arrives with the engine
(milestone M2b) and the ability system (M6).
-/

@[expose] public section

namespace Riftbound

/-- Something that happened in the game. -/
inductive Event where
  /-- An object moved to a zone. It has the new identifier `new`. -/
  | moved (old new : ObjId) (dst : Zone)
  /-- A player banished a physical card. The owner and new identifier are recorded at the move
  (CR 428). -/
  | banished (actor owner : PlayerId) (card : ObjId)
  /-- A player gained points (CR 194). -/
  | pointsGained (p : PlayerId) (n : Nat)
  /-- A player burned out (CR 432). -/
  | burnedOut (p : PlayerId)
  /-- An instruction burned a Unit, recording its Might for the linked reflexive ability
  (CR 388-389, 441). The burned card's identifier is the one it has in the Trash. -/
  | burnedUnitFor (p : PlayerId) (source : ObjId) (card : CardId) (idx : Nat) (burned : ObjId)
    (might : Nat)
  /-- An instruction discarded a card with the type required by the linked reflexive ability. -/
  | discardedTypeFor (p : PlayerId) (source : ObjId) (card : CardId) (idx : Nat) (discarded : ObjId)
  /-- The linked damage instruction killed the Unit. -/
  | killedByLinkedDamage (p : PlayerId) (source : ObjId) (card : CardId) (idx : Nat) (unit : ObjId)
  /-- A linked Move completed, recording the Unit and its exact destination. -/
  | movedUnitFor (p : PlayerId) (source : ObjId) (card : CardId) (idx : Nat) (unit : ObjId)
    (location : BoardLocation)
  /-- Internal expiration boundary for the Cleanup following linked damage. -/
  | linkedDamageCleanupDone
  /-- An instruction of an effect could not be done and was skipped (design.md §7.1). The object
  is the card whose effect it was. -/
  | skipped (source : ObjId)
  /-- An object was dealt damage (CR 142). -/
  | damaged (target : ObjId) (amount : Nat)
  /-- Damage was healed from an object (CR 419). -/
  | healed (target : ObjId) (amount : Nat)
  /-- An object became ready (CR 416). -/
  | readied (target : ObjId)
  /-- An object became exhausted (CR 415). -/
  | exhausted (target : ObjId)
  /-- A completed action or instruction exhausted these Board objects together (CR 415). -/
  | exhaustBatch (who : Option PlayerId) (objects : List ObjId) (beforeMove : Bool)
  /-- A Unit made a Standard Move (CR 144) to a Battlefield (`some`) or to its Base (`none`). -/
  | standardMoved (unit : ObjId) (dest : Option ObjId)
  /-- A player took control of a Battlefield (`some`), or the Battlefield lost its controller
  (`none`) (CR 190.6). -/
  | controlChanged (battlefield : ObjId) (controller : Option PlayerId)
  /-- A player scored a Battlefield (CR 471): by Conquer (`true`) or by Hold (`false`). -/
  | scored (p : PlayerId) (battlefield : ObjId) (conquer : Bool)
  /-- A draw replaces the point that scoring this Battlefield would award (CR 367, 471). -/
  | scoreDraw (p : PlayerId) (battlefield : ObjId)
  /-- A Unit was Recalled to its controller's Base (CR 456). -/
  | recalled (unit : ObjId)
  /-- A player won the game (CR 323.1). -/
  | won (p : PlayerId)
  /-- A player used the ability at place `idx` of `source` (CR 361). An actual activation
  records its base Energy before any adjustments (CR 206.1). -/
  | activated (p : PlayerId) (source : ObjId) (idx : Nat) (baseEnergy : Option Nat := none)
  /-- A player played a card: the object it has become on the Base or on the Chain (CR 349-359). -/
  | played (p : PlayerId) (obj : ObjId)
  /-- A Spell completed its resolution, with its new identifier after leaving (CR 420.4.a). -/
  | spellResolved (p : PlayerId) (obj : ObjId)
  /-- An object was killed (CR 323.4, 419): the object it has become in the Trash, and the player
  who controlled it. -/
  | died (obj : ObjId) (controller : PlayerId)
  /-- A phase of the turn of a player began (CR 315-317). -/
  | phaseStarted (p : PlayerId) (ph : Phase)
  /-- An object was stunned (CR 424). -/
  | stunned (target : ObjId)
  /-- This player stunned the object (CR 412.4, 424). -/
  | stunnedBy (target : ObjId) (player : PlayerId)
  /-- An object got a buff (CR 701). -/
  | buffed (target : ObjId)
  /-- This player buffed the object (CR 412.4, 702.2.a). -/
  | buffedBy (target : ObjId) (player : PlayerId)
  /-- A Unit became Mighty: its Might was below 5 and is 5 or more now. -/
  | becameMighty (u : ObjId)
  /-- A Unit crossed a specified Might threshold from below (CR 383). -/
  | mightReached (u : ObjId) (threshold : Nat)
  /-- The player caused this Unit's current Might to decrease. -/
  | mightReduced (p : PlayerId) (u : ObjId) (amount : Nat)
  /-- An object gained an instance of Empowered (CR 442). -/
  | empowered (p : PlayerId) (target : ObjId)
  /-- The player looked at a card of their Main Deck (and did not draw it). -/
  | lookedAt (p : PlayerId) (card : ObjId)
  /-- A player publicly named a card while an effect resolved (CR 759-762). -/
  | namedCard (p : PlayerId) (source : ObjId) (card : CardId)
  /-- The player chose the object with a spell they played. -/
  | chosenBySpell (p : PlayerId) (target : ObjId)
  /-- The player chose the object with an ability of theirs. -/
  | chosenByAbility (p : PlayerId) (target : ObjId)
  /-- The player killed a unit with a spell. -/
  | killedBySpell (p : PlayerId)
  /-- The player recycled one or more cards. -/
  | recycled (p : PlayerId)
  /-- The conquer effects of a unit are activated by an effect. -/
  | conquerActivated (u : ObjId)
  /-- The player played a card from Hidden (CR 811). -/
  | hiddenPlayed (p : PlayerId)
  /-- The player drew a card. -/
  | drew (p : PlayerId)
  /-- The player completed a draw instruction that drew at least one card (CR 414).
  Count the other cards from before the first draw of this instruction. -/
  | drewGroup (p : PlayerId) (otherCards : Nat)
  /-- An effect of the player moved the unit (Blast Cone). -/
  | movedByEffect (p : PlayerId) (u : ObjId)
  /-- A player discarded a card: the object it has become in the Trash (CR 423). `last` is
  whether it ends the discarding of the effect: the abilities that wait for "one or more" cards
  to be discarded fire only then. -/
  | discarded (p : PlayerId) (obj : ObjId) (last : Bool)
  /-- An Equipment was attached to a unit. -/
  | attached (gear unit : ObjId)
  /-- A card was revealed from a deck (the owner, the card). -/
  | revealed (p : PlayerId) (card : ObjId)
  /-- The player revealed the cards currently in their hand (CR 425.3.a). -/
  | handRevealed (p : PlayerId) (cards : List ObjId)
  /-- A token was played (the player, the token). A token is not a card: what waits for a
  card to be played does not see it. -/
  | tokenPlayed (p : PlayerId) (token : ObjId)
  /-- A player spent a buff of a unit of theirs (CR 704). -/
  | buffSpent (p : PlayerId)
  /-- A Combat began at a Battlefield, with the Attacker (CR 466). -/
  | combatStarted (bf : ObjId) (attacker : PlayerId)
  /-- A watched Showdown opened at this Battlefield (CR 341-348). -/
  | showdownOpened (bf : ObjId)
  /-- Units entered a Combat for the first time after it began (CR 462.1). -/
  | combatJoined (bf : ObjId) (attacker : PlayerId) (units : List ObjId)
  /-- The Combat ended (CR 468.7). The list names the Unit objects that participated. -/
  | combatEnded (bf : ObjId) (units : List ObjId)
  /-- A Combat at a Battlefield ended and only the units of the player were left there: they won
  it (CR 468). -/
  | combatWon (bf : ObjId) (winner : PlayerId)
  /-- A linked Unit token instruction played these specific objects (CR 375, 388-389). -/
  | unitTokensFor (p : PlayerId) (source : ObjId) (card : CardId) (index : Nat)
      (target : Option ObjId) (tokens : List ObjId) (destination : Option ObjId)
deriving DecidableEq, Repr

end Riftbound

end
