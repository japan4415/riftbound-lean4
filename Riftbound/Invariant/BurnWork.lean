module

public import Riftbound.Invariant.RunWorkCore

/-! # Burn work up to the next recorded decision (I12) -/

@[expose] public section

namespace Riftbound

private def burnInstruction (link : Option Nat) (who : PlayerSel) (amount : Amount) : Effect :=
  .prim (match link with
    | some index => .burnWithUnitTrigger amount index
    | none => .burn who amount)

private theorem runEffect_burnInstruction (s : GameState) (p : PlayerId) (src : ObjId)
    (env : Env) (who : PlayerSel) (amount : Amount) (more : EffectList) (link : Option Nat)
    (own : ∀ index, link = some index → who = .you) :
    runEffect s p src env (burnInstruction link who amount) more effectAddPolicy =
      burnEffect s p src env who amount more link := by
  cases link with
  | none => rfl
  | some index =>
    obtain rfl := own index rfl
    rfl

private theorem concrete_burn_finite (count : Nat) (link : Option Nat) :
    (burnInstruction link .you (.const count)).ObservedFinite := by
  apply Effect.ObservedFinite.ofDecisionOrForks
  intro s p src env more
  dsimp only
  rw [runEffect_burnInstruction _ _ _ _ _ _ _ _ (fun _ _ => rfl)]
  have evaluated : (Amount.const count).evalS s p src env = some count := rfl
  by_cases departed : p ∈ s.departures.seats
  · have seats : PlayerSel.you.resolve s p env = none := by simp [PlayerSel.resolve, departed]
    exact .inl ⟨[], by simp [burnEffect, seats], by simp⟩
  · have seats : PlayerSel.you.resolve s p env = some [p] := by simp [PlayerSel.resolve, departed]
    by_cases short : (s.zone (.player p .mainDeck)).length < count
    · simp only [burnEffect, seats, evaluated, short, ite_true]
      exact .inr ⟨_, _, rfl, rfl⟩
    · exact .inl ⟨[], by simp [burnEffect, seats, evaluated, short], by simp⟩

private theorem burnInstruction_finite (who : PlayerSel) (amount : Amount) (link : Option Nat)
    (own : ∀ index, link = some index → who = .you) :
    (burnInstruction link who amount).ObservedFinite := by
  apply Effect.ObservedFinite.ofDecisionOrForks
  intro s p src env more
  dsimp only
  rw [runEffect_burnInstruction s p src env who amount more link own]
  cases seats : who.resolve s p env with
  | none => exact .inl ⟨[], by simp [burnEffect, seats], by simp⟩
  | some players =>
    cases value : amount.evalS s p src env with
    | none => exact .inl ⟨[], by cases players <;> simp [burnEffect, seats, value], by simp⟩
    | some count =>
      cases players with
      | nil => exact .inl ⟨[], by simp [burnEffect, seats, value], by simp⟩
      | cons first later =>
        let forks := later.map (fun seat =>
          Frame.run seat src env (.cons (burnInstruction link .you (.const count)) .nil))
        by_cases short : (s.zone (.player first .mainDeck)).length < count
        · simp only [burnEffect, seats, value, short, ite_true]
          exact .inr ⟨_, _, rfl, rfl⟩
        · left
          refine ⟨forks, ?_, ?_⟩
          · simp only [burnEffect, seats, value, short, ite_false, forks, burnInstruction]
            rfl
          · intro f member
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
            exact ⟨_, _, _, _, rfl, .cons (concrete_burn_finite count link) .nil⟩

/-- Burn resolves in seat order, or stops for the recorded Trash order if a deck runs out. -/
theorem Effect.ObservedFinite.burn (who : PlayerSel) (amount : Amount) :
    (Effect.prim (.burn who amount)).ObservedFinite :=
  burnInstruction_finite who amount none (fun _ impossible => by cases impossible)

/-- A linked Burn preserves its reflexive trigger when the resumed effect burns more cards. -/
theorem Effect.ObservedFinite.burnWithUnitTrigger (amount : Amount) (index : Nat) :
    (Effect.prim (.burnWithUnitTrigger amount index)).ObservedFinite :=
  burnInstruction_finite .you amount (some index) (fun _ _ => rfl)

end Riftbound

end
