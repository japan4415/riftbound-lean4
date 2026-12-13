module

public import Riftbound.Invariant.RunWorkCore
import Riftbound.Invariant.OfferedPlayWork

/-!
# Work that reads card faces or asks for a name or type (I12)

Follow actual event observation and the nested resolution when a disclosure supplies cards to a body.
-/

@[expose] public section

namespace Riftbound

/-- Predict either waits for the first choice and emits the actual inspected cards,
or leaves an empty look to the rest of the program. -/
theorem Effect.ObservedFinite.predict (amount : Amount) :
    (Effect.prim (.predict amount)).ObservedFinite := by
  intro s p src env more rest keeps wf reads pending base inserted
  let live := env.withMight s.mightTable
  have skip (frames : (runEffect s p src live (.prim (.predict amount)) more effectAddPolicy).2.1 =
      [.run p src live more]) : AdvanceTo s (RunContinuation p src more keeps) := by
    apply advance_run_rule wf reads pending ?_ (fun _ keep q ne => keep.insert inserted q ne)
    dsimp only
    rw [frames]
    exact ⟨_, rest, rfl, base⟩
  cases evaluated : amount.evalS s p src live with
  | none =>
    apply skip
    simp only [runEffect, Effect.pickSel?, runEffect1, Prim.pickSel?, runPrimEffect, evaluated]
  | some count =>
    cases cards : (s.zone (.player p .mainDeck)).take count with
    | nil =>
      apply skip
      simp only [runEffect, Effect.pickSel?, runEffect1, Prim.pickSel?, runPrimEffect, evaluated, cards]
    | cons first remaining =>
      apply advance_run_decision wf reads pending
      simp only [runEffect, Effect.pickSel?, runEffect1, Prim.pickSel?, runPrimEffect,
        ← show live = env.withMight s.mightTable from rfl, evaluated, cards]
      rfl

/-- Vision's look emits the actual private observations before the rest of the effect. -/
theorem Effect.SingleRun.lookTop (count : Nat) : (Effect.prim (.lookTop count)).SingleRun := by
  intro s p src env more
  let inspected := (s.zone (.player p .mainDeck)).take count
  let events := inspected.map (Event.lookedAt p)
  have noReplacement : attachmentReplacementFrames s events = [] := by
    simp only [attachmentReplacementFrames, events, List.flatMap_map]
    apply List.flatMap_eq_nil_iff.mpr
    intro id _
    rfl
  refine ⟨s, events, ?_⟩
  simp only [runEffect, Effect.pickSel?, Prim.pickSel?, runEffect1, runPrimEffect, effectDamageBatch?,
    permanentPlayEffects]
  by_cases small : s.turnFx.length < 2
  all_goals
    simp only [small, ite_true, ite_false, applyPrim]
    change (s, attachmentReplacementFrames s events ++ [Frame.run p src env more], events) =
      (s, [Frame.run p src env more], events)
    rw [noReplacement, List.nil_append]

/-- A top-card Recycle rotates the affected decks and records the Recycle events. -/
theorem Effect.SingleRun.recycleTop (who : PlayerSel) : (Effect.prim (.recycleTop who)).SingleRun := by
  intro s p src env more
  let result : GameState × List Event :=
    match who.resolve s p env with
    | none => (s, [Event.skipped src])
    | some seats => (recycleTopAll s seats, seats.filterMap (fun q =>
        if (s.zone (.player q .mainDeck)).isEmpty then none else some (Event.recycled q)))
  refine ⟨result.1, result.2, ?_⟩
  simp only [runEffect, Effect.pickSel?, Prim.pickSel?, runEffect1, runPrimEffect,
    effectDamageBatch?, permanentPlayEffects]
  by_cases small : s.turnFx.length < 2
  all_goals
    simp only [small, ite_true, ite_false, applyPrim, result]
    cases resolved : who.resolve s p env with
    | none => rfl
    | some seats =>
      have noReplacement :
          attachmentReplacementFrames (recycleTopAll s seats)
            (seats.filterMap (fun q =>
              if (s.zone (.player q .mainDeck)).isEmpty then none else some (Event.recycled q))) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro event present
        obtain ⟨q, _, eq⟩ := List.mem_filterMap.mp present
        split at eq
        · contradiction
        · obtain rfl := Option.some.inj eq
          rfl
      simp only [Option.map_some, noReplacement, List.nil_append] <;> rfl

private theorem Effect.ObservedFinite.revealDirect (sel : Selector)
    (direct : (Effect.prim (.reveal sel)).pickSel? = none) :
    (Effect.prim (.reveal sel)).ObservedFinite := by
  apply Effect.ObservedFinite.ofPrograms
  intro s p src env more
  simp only [runEffect, direct, runEffect1, runPrimEffect]
  split
  · exact ⟨_, .cons (Effect.SingleRun.lookTop 1).observed
      (.cons (.may _) (.cons (.revealNow sel) .nil)), rfl⟩
  · split <;> exact ⟨.nil, .nil, rfl⟩

/-- A general Reveal reaches a selection, the optional preliminary Recycle, or its continuation. -/
theorem Effect.ObservedFinite.reveal (sel : Selector) : (Effect.prim (.reveal sel)).ObservedFinite := by
  apply Effect.ObservedFinite.withResolutionPick
  · exact .revealDirect sel
  · exact .revealDirect (.var pickVar) rfl
  · intro _ _ _ _ impossible
    cases impossible

/-- Revealing the top cards also respects the replacement that looks and offers Recycle first. -/
theorem Effect.ObservedFinite.revealTop (count : Nat) :
    (Effect.prim (.revealTop count)).ObservedFinite := by
  apply Effect.ObservedFinite.ofPrograms
  intro s p src env more
  simp only [runEffect, Effect.pickSel?, Prim.pickSel?, runEffect1, runPrimEffect]
  split
  · exact ⟨_, .cons (Effect.SingleRun.lookTop 1).observed
      (.cons (.may _) (.cons (Effect.SingleRun.revealTopNow count).observed .nil)), rfl⟩
  · split <;> exact ⟨.nil, .nil, rfl⟩

private theorem Effect.ObservedFinite.revealUntilUnitStage (afterLook : Bool)
    (replacement : afterLook = false → (Effect.revealUntilUnit true).ObservedFinite) :
    (Effect.revealUntilUnit afterLook).ObservedFinite := by
  apply Effect.ObservedFinite.ofDecisionOrForks
  intro s p src env more
  left
  change ∃ frames, (revealUntilUnitFrames s p src env afterLook more).1 =
    frames ++ [.run p src env more] ∧ ∀ f ∈ frames, f.FiniteRun
  unfold revealUntilUnitFrames
  dsimp only
  split
  · exact ⟨[], rfl, by simp⟩
  · split
    · rename_i applies
      have notYet := (Bool.and_eq_true_iff.mp applies).1
      have first : afterLook = false := by cases afterLook <;> simp_all
      refine ⟨[_], rfl, ?_⟩
      intro frame member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨_, _, _, _, rfl, .cons (Effect.SingleRun.lookTop 1).observed
        (.cons (.may _) (.cons (replacement first) .nil))⟩
    · split
      · refine ⟨[_], rfl, ?_⟩
        intro frame member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨_, _, _, _, rfl, .cons (.banishAndPlayCard _ _) (.cons .recycleLooked .nil)⟩
      · refine ⟨[_], rfl, ?_⟩
        intro frame member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨_, _, _, _, rfl, .cons .recycleLooked .nil⟩

/-- The reveal, optional preliminary look, and resulting Play and Recycle reach a decision
or return to the caller. -/
theorem Effect.ObservedFinite.revealUntilUnit (afterLook : Bool) :
    (Effect.revealUntilUnit afterLook).ObservedFinite := by
  apply Effect.ObservedFinite.revealUntilUnitStage
  intro _
  exact .revealUntilUnitStage true (fun impossible => by cases impossible)

/-- The name-card choice hands control to its decision, or continues if no candidate exists. -/
theorem Effect.ObservedFinite.nameCard (kind : CardType) : (Effect.nameCard kind).ObservedFinite := by
  intro s p src env more rest keeps wf reads pending base inserted
  cases listed : s.nameableCards kind with
  | nil =>
    apply advance_run_rule wf reads pending ?_ (fun _ kept q ne => kept.insert inserted q ne)
    refine ⟨env.withMight s.mightTable, rest, ?_, base⟩
    simp [runEffect, Effect.pickSel?, runEffect1, listed]
  | cons first others =>
    apply advance_run_decision wf reads pending
    simp [runEffect, Effect.pickSel?, runEffect1, listed] <;> rfl

/-- A selected name is recorded on the source and emits the corresponding event. -/
theorem Effect.ObservedFinite.rememberNamedCard (card : CardId) :
    (Effect.rememberNamedCard card).ObservedFinite :=
  Effect.SingleRun.observed (fun s p src _ _ =>
    ⟨s.modObj src (fun obj => { obj with namedCard := some card }), [.namedCard p src card], rfl⟩)

/-- A guess prompts the one selected player. If there is no single player, work continues. -/
theorem Effect.ObservedFinite.guessCardType (who : PlayerSel) (unit gear spell : Effect) :
    (Effect.guessCardType who unit gear spell).ObservedFinite := by
  intro s p src env more rest keeps wf reads pending base inserted
  let live := env.withMight s.mightTable
  have skip (frames : (runEffect s p src live (.guessCardType who unit gear spell) more effectAddPolicy).2.1 =
      [.run p src live more]) : AdvanceTo s (RunContinuation p src more keeps) := by
    apply advance_run_rule wf reads pending ?_ (fun _ kept q ne => kept.insert inserted q ne)
    refine ⟨live, rest, ?_, base⟩
    rw [frames]
    rfl
  cases resolved : who.resolve s p live with
  | none =>
    exact skip (by simp [runEffect, Effect.pickSel?, runEffect1, resolved])
  | some seats =>
    cases seats with
    | nil => exact skip (by simp [runEffect, Effect.pickSel?, runEffect1, resolved])
    | cons seat rest =>
      cases rest with
      | nil =>
        apply advance_run_decision wf reads pending
        simp [runEffect, Effect.pickSel?, runEffect1, ← show live = env.withMight s.mightTable from rfl,
          resolved] <;> rfl
      | cons another others =>
        exact skip (by simp [runEffect, Effect.pickSel?, runEffect1, resolved])

/-- Looking at a private prefix uses the inspected cards in the nested body, then restores
the outer environment. Its actual observation can open a decision earlier. -/
theorem Effect.ObservedFiniteWith.lookAtTop (count : Nat) {body : Effect} {admitted : CardDB → Prop}
    (finite : body.ObservedFiniteWith admitted) :
    (Effect.lookAtTop count body).ObservedFiniteWith admitted := by
  intro s p src env more rest keeps wf reads valid pending base inserted
  let inside := { env.withMight s.mightTable with lookedCards := (s.zone (.player p .mainDeck)).take count }
  exact advance_run_scoped_with (inside := inside) wf reads valid finite pending rfl base inserted

/-- A hand reveal scopes the disclosed cards to the body before returning to the original program. -/
theorem Effect.ObservedFiniteWith.revealHand (who : PlayerSel) {body : Effect} {admitted : CardDB → Prop}
    (finite : body.ObservedFiniteWith admitted) :
    (Effect.revealHand who body).ObservedFiniteWith admitted := by
  intro s p src env more rest keeps wf reads valid pending base inserted
  let live := env.withMight s.mightTable
  cases resolved : who.resolve s p live with
  | none =>
    apply advance_run_rule wf reads pending ?_ (fun _ tracked q ne => tracked.insert inserted q ne)
    refine ⟨live, rest, ?_, base⟩
    simp [runEffect, Effect.pickSel?, runEffect1, ← show live = env.withMight s.mightTable from rfl, resolved]
  | some players =>
    let cards := players.flatMap (fun q => s.zone (.player q .hand))
    let inside := { live with revealedCards := cards ++ live.revealedCards }
    apply advance_run_scoped_with (inside := inside) wf reads valid finite pending ?_ base inserted
    simp [runEffect, Effect.pickSel?, runEffect1, ← show live = env.withMight s.mightTable from rfl, resolved,
      inside, cards, List.flatMap_map]

/-- Revealing several deck tops makes the revealed cards available within its body. -/
theorem Effect.ObservedFiniteWith.revealDeckTops (who : PlayerSel) {body : Effect} {admitted : CardDB → Prop}
    (finite : body.ObservedFiniteWith admitted) :
    (Effect.revealDeckTops who body).ObservedFiniteWith admitted := by
  intro s p src env more rest keeps wf reads valid pending base inserted
  let live := env.withMight s.mightTable
  cases resolved : who.resolve s p live with
  | none =>
    apply advance_run_rule wf reads pending ?_ (fun _ tracked q ne => tracked.insert inserted q ne)
    refine ⟨live, rest, ?_, base⟩
    simp [runEffect, Effect.pickSel?, runEffect1, ← show live = env.withMight s.mightTable from rfl, resolved]
  | some players =>
    let tops := players.filterMap (fun q =>
      (s.zone (.player q .mainDeck)).head?.map (fun card => (q, card)))
    let cards := tops.map Prod.snd
    let inside := { live with lookedCards := cards, revealedCards := cards }
    apply advance_run_scoped_with (inside := inside) wf reads valid finite pending ?_ base inserted
    simp [runEffect, Effect.pickSel?, runEffect1, ← show live = env.withMight s.mightTable from rfl,
      resolved, inside, cards, tops]

/-- Looking at a private prefix executes a certified body with the inspected cards in scope. -/
theorem Effect.ObservedFinite.lookAtTop (count : Nat) {body : Effect} (finite : body.ObservedFinite) :
    (Effect.lookAtTop count body).ObservedFinite :=
  (Effect.ObservedFiniteWith.lookAtTop count (finite.withDatabase (fun _ => True))).unconditional

/-- Revealing a hand runs a certified body with the disclosed cards in scope. -/
theorem Effect.ObservedFinite.revealHand (who : PlayerSel) {body : Effect} (finite : body.ObservedFinite) :
    (Effect.revealHand who body).ObservedFinite :=
  (Effect.ObservedFiniteWith.revealHand who (finite.withDatabase (fun _ => True))).unconditional

/-- Revealing deck tops runs a certified body with the disclosed cards in scope. -/
theorem Effect.ObservedFinite.revealDeckTops (who : PlayerSel) {body : Effect} (finite : body.ObservedFinite) :
    (Effect.revealDeckTops who body).ObservedFinite :=
  (Effect.ObservedFiniteWith.revealDeckTops who (finite.withDatabase (fun _ => True))).unconditional

end Riftbound

end
