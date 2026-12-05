module

public import Riftbound.Invariant.DamageWork

/-!
# Effect movement and fees (I12)
-/

@[expose] public section

namespace Riftbound

private theorem moveEffect_finite {effect : Effect} (move : Prim) {body : Effect} (paid : Bool)
    (dispatch : ∀ s p src env more, runEffect s p src env effect more effectAddPolicy =
      moveEffectStep s p src env move body more effectAddPolicy paid)
    (finite : body.ObservedFinite) : effect.ObservedFinite := by
  apply Effect.ObservedFinite.ofProgramOrDecision
  intro s p src env more
  dsimp only
  rw [dispatch]
  cases preview : applyPrim s p src env move with
  | none => exact Or.inl ⟨env, .nil, .nil, by simp only [moveEffectStep, preview]; rfl⟩
  | some result =>
    obtain ⟨next, events⟩ := result
    simp only [moveEffectStep, preview]
    split
    · exact Or.inr ⟨_, _, rfl, rfl⟩
    · split
      · exact Or.inl ⟨env, .cons body .nil, .cons finite .nil, rfl⟩
      · exact Or.inl ⟨env, .nil, .nil, rfl⟩

/-- An accepted movement payment rechecks the actual move and does not quote a second fee. -/
theorem Effect.ObservedFinite.moveAfterFee (move : Prim) {body : Effect} (finite : body.ObservedFinite) :
    (Effect.moveAfterFee move body).ObservedFinite :=
  moveEffect_finite move true (fun _ _ _ _ _ => rfl) finite

/-- Project further Adds only behind an explicit choice, or commit and then pay using the
original Move and its terminating follow-up. -/
theorem Effect.ObservedFinite.fundMoveFee (move : Prim) {body : Effect} (adds : List EffectAdd) (commit : Bool)
    (finite : body.ObservedFinite) : (Effect.fundMoveFee move body adds commit).ObservedFinite := by
  apply Effect.ObservedFinite.ofPrograms
  intro s p src env more
  simp only [runEffect, Effect.pickSel?, runEffect1, fundMoveFeeStep]
  cases funded : effectAddPolicy.applyAll s p adds with
  | none => exact ⟨.nil, .nil, rfl⟩
  | some result =>
    obtain ⟨board, events⟩ := result
    cases preview : applyPrim board p src env move with
    | none =>
      simp only [preview]
      exact ⟨.nil, .nil, rfl⟩
    | some arrivals =>
      obtain ⟨next, entered⟩ := arrivals
      simp only [preview]
      let fee := effectMoveFee board next p entered
      cases commit
      · exact ⟨.cons _ .nil, .cons (.eitherWithDecline _) .nil, rfl⟩
      · rw [ite_eq_left (show true = true from rfl)]
        by_cases unavailable : (board.symbolPayments p fee [] false).isEmpty = true
        · rw [ite_eq_left unavailable]
          exact ⟨.nil, .nil, rfl⟩
        · rw [ite_eq_right unavailable]
          exact ⟨.cons (.payThen fee (.moveAfterFee move body) false) .nil,
            .cons (.payThen fee false (.moveAfterFee move finite)) .nil, rfl⟩

private theorem Effect.ObservedFinite.moveDirect (targets : Selector) (destination : Dest)
    (direct : (Effect.prim (.move targets destination)).pickSel? = none) :
    (Effect.prim (.move targets destination)).ObservedFinite := by
  apply moveEffect_finite (.move targets destination) false _ Effect.SingleRun.nop.observed
  intro s p src env more
  simp only [runEffect, direct, runEffect1, runPrimEffect]

private def moveSourcePick : Selector → Nat
  | .pick .one .. => 1
  | _ => 0

private def moveDestinationPick : Dest → Nat
  | .at_ (.pick .one ..) => 1
  | _ => 0

private theorem moveBoundSelection (targets : Selector) (dest : Dest)
    (picks : (Effect.prim (.move targets dest)).pickSel? ≠ none) :
    ∃ nextTarget nextDest,
      (Effect.prim (.move targets dest)).withPick = .prim (.move nextTarget nextDest) ∧
      moveSourcePick nextTarget + moveDestinationPick nextDest <
        moveSourcePick targets + moveDestinationPick dest := by
  simp only [Effect.withPick, Prim.withSel]
  split
  · refine ⟨.var pickVar, _, rfl, ?_⟩
    simp only [moveSourcePick, Nat.zero_add]
    omega
  · refine ⟨_, .at_ (.var pickVar), rfl, ?_⟩
    simp [moveDestinationPick]
  · exfalso
    apply picks
    simp only [Effect.pickSel?, Prim.pickSel?]

/-- Bind the selected Unit or destination before applying the ordinary movement rules. -/
theorem Effect.ObservedFinite.move (targets : Selector) (dest : Dest) :
    (Effect.prim (.move targets dest)).ObservedFinite := by
  by_cases direct : (Effect.prim (.move targets dest)).pickSel? = none
  · exact .moveDirect targets dest direct
  · obtain ⟨nextTarget, nextDest, bound, fewer⟩ := moveBoundSelection targets dest direct
    apply Effect.ObservedFinite.withResolutionPick _ (Effect.ObservedFinite.moveDirect targets dest)
    · rw [bound]
      exact move nextTarget nextDest
    · intro _ _ _ _ impossible
      cases impossible
termination_by moveSourcePick targets + moveDestinationPick dest
decreasing_by exact fewer

/-- An effect that exchanges positions follows the same observed fee and movement rules. -/
theorem Effect.ObservedFinite.swapPlaces (first second : Selector) :
    (Effect.prim (.swapPlaces first second)).ObservedFinite :=
  moveEffect_finite (.swapPlaces first second) false (fun _ _ _ _ _ => rfl) Effect.SingleRun.nop.observed

/-- A linked instruction runs only after an actual movement event. -/
theorem Effect.ObservedFinite.moveThen (targets : Selector) (dest : Dest) {body : Effect}
    (finite : body.ObservedFinite) : (Effect.doThen (.prim (.move targets dest)) body).ObservedFinite :=
  moveEffect_finite (.move targets dest) false (fun _ _ _ _ _ => rfl) finite

/-- A Recall does not create an attachment replacement or a movement fee. -/
theorem Effect.ObservedFinite.recall (targets : Selector) (exhausted : Bool) :
    (Effect.prim (.recall targets exhausted)).ObservedFinite := by
  apply Effect.SingleRun.observed
  intro s p src env more
  have noAttach (result : GameState × List Event)
      (applied : applyPrim s p src env (.recall targets exhausted) = some result) : NoAttach result.2 := by
    simp only [applyPrim, onSelected] at applied
    obtain ⟨objects, _, rfl⟩ := Option.map_eq_some_iff.mp applied
    exact applyEach_noAttach (recallFx exhausted) (recallFx_noAttach exhausted) s objects
  simp only [runEffect, Effect.pickSel?, Prim.pickSel?, runEffect1, runPrimEffect,
    effectDamageBatch?, permanentPlayEffects]
  by_cases small : s.turnFx.length < 2
  all_goals
    simp only [small, ite_true, ite_false]
    cases applied : applyPrim s p src env (.recall targets exhausted) with
    | none => exact ⟨_, _, rfl⟩
    | some result =>
      change ∃ board emitted,
        (result.1, attachmentReplacementFrames result.1 result.2 ++ [.run p src env more], result.2) =
          (board, [.run p src env more], emitted)
      rw [(noAttach result applied).replacementFrames result.1, List.nil_append]
      exact ⟨_, _, rfl⟩

private theorem chosenMove_finite (s : GameState) (p : PlayerId) (src : ObjId) (env : Env)
    (slot : Nat) (allowBase : Bool) (fs : FilterList) {body : Effect}
    (afterNegatedMove : Bool) (finite : body.ObservedFinite) :
    (chosenMove s p src env slot allowBase fs body afterNegatedMove).2.ObservedFinite := by
  have skipped : Effect.nop.ObservedFinite := Effect.SingleRun.nop.observed
  have negated : (if afterNegatedMove then (env, body) else (env, Effect.nop)).2.ObservedFinite := by
    cases afterNegatedMove
    · exact skipped
    · exact finite
  have moved (dest : Dest) :
      (if afterNegatedMove then Effect.seqOf [.prim (.move (.slot slot) dest), body]
       else Effect.doThen (.prim (.move (.slot slot) dest)) body).ObservedFinite := by
    cases afterNegatedMove
    · exact .moveThen (.slot slot) dest finite
    · exact .seq (.cons (.move (.slot slot) dest) (.cons finite .nil))
  have recalled :
      (if afterNegatedMove then Effect.seqOf [.prim (.recall (.slot slot) false), body]
       else Effect.prim (.recall (.slot slot) false)).ObservedFinite := by
    cases afterNegatedMove
    · exact .recall (.slot slot) false
    · exact .seq (.cons (.recall (.slot slot) false) (.cons finite .nil))
  unfold chosenMove
  dsimp only
  split
  · split
    · split
      · exact skipped
      · split
        · exact negated
        · split
          · exact recalled
          · exact moved .base
    · split
      · exact skipped
      · split
        · exact negated
        · split
          · exact recalled
          · exact moved (.at_ (.var pickVar))
    · exact skipped
  · exact skipped

/-- A declared destination uses the actual Move, Recall, or negated follow-up for the current board. -/
theorem Effect.ObservedFinite.moveChoosing (slot : Nat) (allowBase : Bool) (fs : FilterList)
    (afterNegatedMove : Bool) {body : Effect} (finite : body.ObservedFinite) :
    (Effect.moveChoosing slot allowBase fs body afterNegatedMove).ObservedFinite := by
  apply Effect.ObservedFinite.ofProgramOrDecision
  intro s p src env more
  let chosen := chosenMove s p src env slot allowBase fs body afterNegatedMove
  exact Or.inl ⟨chosen.1, .cons chosen.2 .nil,
    .cons (chosenMove_finite s p src env slot allowBase fs afterNegatedMove finite) .nil, rfl⟩

/-- An instructed player chooses from the eligible movers, or the singleton moves using that player's
resources. A failed destination leaves the original continuation. -/
theorem Effect.ObservedFinite.forceMoveToBattlefield (who : PlayerSel) (destination : Selector) :
    (Effect.forceMoveToBattlefield who destination).ObservedFinite := by
  apply Effect.ObservedFinite.ofProgramOrDecision
  intro s p src env more
  simp only [runEffect, Effect.pickSel?, runEffect1, forceMoveToBattlefieldFrame]
  split
  · split
    · exact Or.inl ⟨env, .nil, .nil, rfl⟩
    · split
      · exact Or.inl ⟨env, .nil, .nil, rfl⟩
      · exact Or.inl ⟨_, .cons _ .nil, .cons (.eachPlayer (.move _ _)) .nil, rfl⟩
      · exact Or.inr ⟨_, _, rfl, rfl⟩
  · exact Or.inl ⟨env, .nil, .nil, rfl⟩


end Riftbound

end
