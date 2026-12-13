module

public import Riftbound.Invariant.RunWorkCore

/-! # Recording each player's chosen object (I12) -/

@[expose] public section

namespace Riftbound

/-- The controller's collection terminates after every automatic pick, or at another player's
choice. When it resumes, the remaining instructions run under the original controller. -/
theorem advance_collectOwnPicks (seats : List PlayerId) (place : Place) (filters : FilterList)
    {body : Effect} (finite : body.ObservedFinite) :
    ∀ {s : GameState} {actor controller : PlayerId} {src : ObjId} {env : Env} {more : EffectList}
      {capture : Bool} {rest : List Frame} {keeps : List Frame → Prop},
      s.WF → MightRead.database s.cards →
      s.pending = .run actor src env (.cons (.collectOwnPicks controller seats place filters body capture) more) :: rest →
      keeps rest → (∀ tail, keeps tail → ∀ q, q ≠ [] → keeps (insertTriggers q tail)) →
      AdvanceTo s (RunContinuation controller src more keeps) := by
  induction seats with
  | nil =>
    intro s actor controller src env more capture rest keeps wf reads pending base inserted
    let live := env.withMight s.mightTable
    let context := if capture then { live with slots := live.slots ++ (live.lookup pickVar).toList } else live
    have enter : AdvanceTo s (RunContinuation controller src (.cons body more) keeps) := by
      exact advance_run_rule wf reads pending ⟨context, rest, rfl, base⟩
        (fun _ held q ne => held.insert inserted q ne)
    exact enter.then reads (fun t safe known ⟨_, _, stack, tracks⟩ =>
      finite t controller src _ more _ keeps safe known stack tracks inserted)
  | cons seat later ih =>
    intro s actor controller src env more capture rest keeps wf reads pending base inserted
    let live := env.withMight s.mightTable
    let context := if capture then { live with slots := live.slots ++ (live.lookup pickVar).toList } else live
    let candidates := (s.pickCandidates seat src context .you place filters false).getD []
    let next := Effect.collectOwnPicks controller later place filters body false
    have resume (newEnv : Env) (frames : (runEffect s actor src live
        (.collectOwnPicks controller (seat :: later) place filters body capture) more effectAddPolicy).2.1 =
        [.run controller src newEnv (.cons next more)]) : AdvanceTo s (RunContinuation controller src more keeps) := by
      have entered : AdvanceTo s (RunContinuation controller src (.cons next more) keeps) := by
        apply advance_run_rule wf reads pending ?_ (fun _ held q ne => held.insert inserted q ne)
        dsimp only
        rw [frames]
        exact ⟨newEnv, rest, rfl, base⟩
      exact entered.then reads (fun _ safe known ⟨_, _, stack, held⟩ =>
        ih safe known stack held inserted)
    have shape : (runEffect s actor src live (.collectOwnPicks controller
        (seat :: later) place filters body capture) more effectAddPolicy).2.1 =
        match candidates with
        | [] => [.run controller src context (.cons next more)]
        | [id] => [.run controller src { context with slots := context.slots ++ [Value.obj id] } (.cons next more)]
        | first :: second :: others =>
          [.pickDo seat src context first (second :: others) (.collectOwnPicks controller later place filters body true) more] := by
      change [collectOwnPicksFrame s controller src live (seat :: later) place filters body capture more] = _
      change [match candidates with
        | [] => Frame.run controller src context (.cons next more)
        | [id] => Frame.run controller src { context with slots := context.slots ++ [Value.obj id] } (.cons next more)
        | first :: second :: others =>
          Frame.pickDo seat src context first (second :: others) (.collectOwnPicks controller later place filters body true) more] = _
      cases candidates with
      | nil => rfl
      | cons first rest => cases rest <;> rfl
    cases found : candidates with
    | nil => exact resume context (by rw [shape, found])
    | cons first rest =>
      cases rest with
      | nil => exact resume _ (by rw [shape, found])
      | cons second others =>
        apply advance_run_decision wf reads pending
        dsimp only
        rw [shape, found]
        rfl

private theorem ownPicks_finite {effect body : Effect} (finite : body.ObservedFinite)
    (seats : GameState → PlayerId → List PlayerId) (place : Place) (filters : FilterList)
    (route : ∀ s p src env more, (runEffect s p src env effect more effectAddPolicy).2.1 =
      [.run p src env (.cons (.collectOwnPicks p (seats s p) place filters body false) more)]) :
    effect.ObservedFinite := by
  intro s p src env more rest keeps wf reads pending base inserted
  let next := Effect.collectOwnPicks p (seats s p) place filters body false
  have entered : AdvanceTo s (RunContinuation p src (.cons next more) keeps) := by
    apply advance_run_rule wf reads pending ?_ (fun _ held q ne => held.insert inserted q ne)
    dsimp only
    rw [route]
    exact ⟨_, rest, rfl, base⟩
  exact entered.then reads (fun _ safe known ⟨_, _, stack, held⟩ =>
    advance_collectOwnPicks (seats s p) place filters finite safe known stack held inserted)

/-- Each seat supplies one of its eligible objects before the original body runs. -/
theorem Effect.ObservedFinite.pickOwn (place : Place) (filters : FilterList) {body : Effect}
    (finite : body.ObservedFinite) : (Effect.pickOwn place filters body).ObservedFinite :=
  ownPicks_finite finite (fun s _ => s.pickOrder) place filters (fun _ _ _ _ _ => rfl)

/-- A required pick for the effect controller is the one-seat case. -/
theorem Effect.ObservedFinite.pickRequired (place : Place) (filters : FilterList) {body : Effect}
    (finite : body.ObservedFinite) : (Effect.pickRequired place filters body).ObservedFinite :=
  ownPicks_finite finite (fun _ p => [p]) place filters (fun _ _ _ _ _ => rfl)

end Riftbound

end
