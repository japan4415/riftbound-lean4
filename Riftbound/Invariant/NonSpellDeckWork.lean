module
import all Init.Data.List.Control
public import Riftbound.Invariant.OfferedPlayWork
public import Riftbound.Invariant.AddObservation

/-! # Resolution picks that exclude Spells (I12) -/

@[expose] public section

namespace Riftbound

private theorem filterAuxM_members {α : Type} (check : α → Option Bool)
    (items : List α) {acc result : List α} (filtered : List.filterAuxM check items acc = some result) :
    ∀ id ∈ result, id ∈ acc ∨ (id ∈ items ∧ check id = some true) := by
  induction items generalizing acc result with
  | nil =>
    obtain rfl := Option.some.inj filtered
    exact fun _ member => .inl member
  | cons head later ih =>
    cases tested : check head with
    | none => simp [List.filterAuxM, tested] at filtered
    | some accepted =>
      cases accepted with
      | false =>
        intro id member
        simp only [List.filterAuxM, tested] at filtered
        rcases ih filtered id member with inAcc | ⟨inLater, holds⟩
        · exact .inl inAcc
        · exact .inr ⟨List.mem_cons_of_mem _ inLater, holds⟩
      | true =>
        intro id member
        simp only [List.filterAuxM, tested] at filtered
        rcases ih filtered id member with inAcc | ⟨inLater, holds⟩
        · rcases List.mem_cons.mp inAcc with rfl | already
          · exact .inr ⟨List.mem_cons_self, tested⟩
          · exact .inl already
        · exact .inr ⟨List.mem_cons_of_mem _ inLater, holds⟩

private theorem filterM_members {α : Type} (check : α → Option Bool)
    {items result : List α} (filtered : items.filterM check = some result) :
    ∀ id ∈ result, id ∈ items ∧ check id = some true := by
  unfold List.filterM at filtered
  change (List.filterAuxM check items []).bind (fun a => some a.reverse) = some result at filtered
  obtain ⟨acc, step, equal⟩ := Option.bind_eq_some_iff.mp filtered
  obtain rfl := Option.some.inj equal
  intro id member
  exact (filterAuxM_members check items step id (List.mem_reverse.mp member)).resolve_left (by simp)

private theorem deckPickCandidates_members {s : GameState} {p : PlayerId} {src : ObjId} {env : Env}
    {side : Side} {filters : FilterList} {result : List ObjId}
    (picked : s.pickCandidates p src env side .inMainDeck filters true = some result) :
    ∀ id ∈ result, (∃ seat, id ∈ s.zone (.player seat .mainDeck)) ∧
      filters.holds s src env id = some true := by
  let kept (id : ObjId) := (∃ seat, id ∈ s.zone (.player seat .mainDeck)) ∧ filters.holds s src env id = some true
  let next (acc : Option (List ObjId)) (seat : PlayerId) := acc.bind (fun prior =>
    ((s.zone (.player seat .mainDeck)).filterM (fun id => filters.holds s src env id)).map (prior ++ ·))
  have sound (seats : List PlayerId) (current : Option (List ObjId))
      (prior : ∀ ids, current = some ids → ∀ id ∈ ids, kept id)
      (done : seats.foldl next current = some result) : ∀ id ∈ result, kept id := by
    induction seats generalizing current with
    | nil => exact prior result done
    | cons seat seats ih =>
      apply ih (next current seat) ?_ done
      intro ids joined id member
      obtain ⟨old, available, found⟩ := Option.bind_eq_some_iff.mp joined
      obtain ⟨added, accepted, rfl⟩ := Option.map_eq_some_iff.mp found
      rcases List.mem_append.mp member with before | after
      · exact prior old available id before
      · obtain ⟨inDeck, passes⟩ := filterM_members _ accepted id after
        exact ⟨⟨seat, inDeck⟩, passes⟩
  exact sound _ (some []) (by intro ids equal; obtain rfl := Option.some.inj equal; simp) picked

/-- A conjunction that contains an explicit exclusion of Spells. -/
def FilterList.excludesSpell : FilterList → Bool
  | .nil => false
  | .cons (.not (.ofType .spell)) _ => true
  | .cons _ rest => excludesSpell rest

private theorem excludesSpell_sound {s : GameState} {src id : ObjId} {env : Env}
    {filters : FilterList} (excludes : filters.excludesSpell = true)
    (holds : filters.holds s src env id = some true) :
    (s.cardDef? id).any (·.hasType .spell) = false := by
  cases filters with
  | nil => cases excludes
  | cons first rest =>
    change ((first.holds s src env id).bind fun a =>
      (rest.holds s src env id).bind fun b => some (a && b)) = some true at holds
    obtain ⟨a, picked, checks⟩ := Option.bind_eq_some_iff.mp holds
    obtain ⟨b, following, success⟩ := Option.bind_eq_some_iff.mp checks
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp (Option.some.inj success)
    by_cases direct : first = .not (.ofType .spell)
    · subst first
      cases defn : s.cardDef? id <;> simp_all [Filter.holds]
    · have other : rest.excludesSpell = true := by
        cases first <;> try exact excludes
        case not filter =>
          cases filter <;> try exact excludes
          case ofType type => cases type <;> first | exact excludes | exact False.elim (direct rfl)
      exact excludesSpell_sound other following
termination_by structural filters

private theorem boundNonSpell_routes (s : GameState) (p : PlayerId) (src id : ObjId) (env : Env)
    (more : EffectList) (picked : env.lookup pickVar = some (.obj id))
    (nonSpell : (s.cardDef? id).any (·.hasType .spell) = false) :
    playSpellStep s p src env (.var pickVar) more effectAddPolicy = none ∨
      ∃ result, playSpellStep s p src env (.var pickVar) more effectAddPolicy = some result ∧
        result.2.1 = [.run p src env more] := by
  unfold playSpellStep
  simp only [Selector.eval, picked]
  cases present : (s.obj? id).isSome with
  | false => exact .inl rfl
  | true =>
    simp only [ite_true]
    by_cases deferred : (s.cardDef? id).any (·.spellObjectCost.isSome) = true
    · exact .inr ⟨castLimitedStep s p src env id .ignoreBase .normal more effectAddPolicy,
        by simp only [deferred, ite_true], castLimitedStep_resume s p src env id .ignoreBase .normal more⟩
    · left
      rw [ite_eq_right deferred]
      cases definition : s.cardDef? id with
      | none => rfl
      | some d =>
        have noSpell : d.hasType .spell = false := by simpa only [definition, Option.any_some] using nonSpell
        simp only [Option.bind_some]
        cases chosen : d.spellEffect.bind (·.forPick .plain) with
        | none => rfl
        | some body => simp [noSpell]

private theorem advance_boundNonSpell {s : GameState} {p : PlayerId} {src id : ObjId} {env : Env}
    {more : EffectList} {rest : List Frame} {keeps : List Frame → Prop}
    (wf : s.WF) (reads : MightRead.database s.cards)
    (pending : s.pending = .run p src env (.cons (.prim (.play (.var pickVar))) more) :: rest)
    (picked : env.lookup pickVar = some (.obj id)) (nonSpell : (s.cardDef? id).any (·.hasType .spell) = false)
    (base : keeps rest) (inserted : ∀ tail, keeps tail → ∀ q, q ≠ [] → keeps (insertTriggers q tail)) :
    AdvanceTo s (RunContinuation p src more keeps) := by
  let live := env.withMight s.mightTable
  have selected : live.lookup pickVar = some (.obj id) := picked
  rcases boundNonSpell_routes s p src id live more selected nonSpell with quiet | ⟨result, deferred, rolls⟩
  · exact advance_run_playPermanent wf reads pending rfl quiet base inserted
  · apply advance_run_rule wf reads pending ?_ (fun _ tracked q ne => tracked.insert inserted q ne)
    change RunContinuation p src more keeps
      ((runEffect s p src live (.prim (.play (.var pickVar))) more effectAddPolicy).2.1 ++ rest)
    simp only [runEffect, Effect.pickSel?, Prim.pickSel?, runEffect1, runPrimEffect, deferred, rolls]
    exact ⟨live, rest, rfl, base⟩

/-- A private deck pick that excludes Spells can resume without an inline Spell recursion.
An automatic singleton binds the same card without emitting a target event. -/
theorem Effect.ObservedFinite.playNonSpellFromDeck (side : Side) (filters : FilterList)
    (restricted : filters.excludesSpell = true) :
    (Effect.prim (.play (.pick .one side .inMainDeck filters))).ObservedFinite := by
  intro s p src env more rest keeps wf reads pending base inserted
  let live := env.withMight s.mightTable
  let play := Effect.prim (.play (.pick .one side .inMainDeck filters))
  let candidates := s.pickCandidates p src live side .inMainDeck filters true
  have shape : runEffect s p src live play more effectAddPolicy =
      match candidates with
      | some [id] =>
        (s, [.run p src (live.bindPick id (play.pickIsTarget s id)) (.cons (.prim (.play (.var pickVar))) more)],
          play.pickEvents s p src id)
      | some (a :: b :: later) => (s, [.pickDo p src live a (b :: later) (.prim (.play (.var pickVar))) more], [])
      | _ => (s, [.run p src live more], [.skipped src]) := by
    simp only [runEffect, play, Effect.pickSel?, Prim.pickSel?, requiredPlayCandidates,
      Effect.isLinkedCost, Bool.not_false, Effect.withPick, Prim.withSel]
    change (match candidates with
      | some [id] =>
        (s, [Frame.run p src (live.bindPick id (play.pickIsTarget s id))
          (.cons (.prim (.play (.var pickVar))) more)], play.pickEvents s p src id)
      | some (a :: b :: later) => (s, [Frame.pickDo p src live a (b :: later) (.prim (.play (.var pickVar))) more], [])
      | _ => (s, [Frame.run p src live more], [.skipped src])) = _
    rfl
  have skip (noObject : candidates = none ∨ candidates = some []) :
      AdvanceTo s (RunContinuation p src more keeps) := by
    apply advance_run_rule wf reads pending ?_ (fun _ held q ne => held.insert inserted q ne)
    change RunContinuation p src more keeps ((runEffect s p src live play more effectAddPolicy).2.1 ++ rest)
    rw [shape]
    rcases noObject with found | found <;> rw [found] <;> exact ⟨live, rest, rfl, base⟩
  cases found : candidates with
  | none => exact skip (.inl found)
  | some choices =>
    cases choices with
    | nil => exact skip (.inr found)
    | cons first choices =>
      cases choices with
      | cons second later =>
        apply advance_run_decision wf reads pending
        change NonNeutralDecision ((runEffect s p src live play more effectAddPolicy).2.1 ++ rest)
        rw [shape, found]
        rfl
      | nil =>
        obtain ⟨⟨seat, member⟩, selected⟩ := deckPickCandidates_members found first List.mem_cons_self
        have privateDeck : s.locate first = some (.player seat .mainDeck) :=
          GameState.locate_eq wf (GameState.zone_valid_of_mem wf member) member
        have noTarget : play.pickIsTarget s first = false := by
          simp [Effect.pickIsTarget, privateDeck]
        let nextEnv := live.bindPick first false
        let nextProgram := EffectList.cons (.prim (.play (.var pickVar))) more
        let raw := { s with pending := .run p src nextEnv nextProgram :: rest }
        have ready : raw.pending = .run p src nextEnv nextProgram :: rest := rfl
        have same : SameMightReads s raw := (SameMightReads.refl s).replacePending _ (by
          change raw.combatNow = s.combatNow
          unfold GameState.combatNow
          rw [pending]
          rfl)
        have quiet := workTransitionEvents_run_quiet wf reads same pending
        have empty : play.pickEvents s p src first = [] := by simp [Effect.pickEvents, noTarget]
        have step : workStep s = some (raw, []) := by
          simp only [workStep, pending, microStep, microStep0, Option.map_some]
          change some (({ (runEffect s p src live play more effectAddPolicy).1 with
            pending := (runEffect s p src live play more effectAddPolicy).2.1 ++ rest }).withTriggers
            ((runEffect s p src live play more effectAddPolicy).2.2 ++ s.workTransitionEvents
              { (runEffect s p src live play more effectAddPolicy).1 with
                pending := (runEffect s p src live play more effectAddPolicy).2.1 ++ rest }),
            (runEffect s p src live play more effectAddPolicy).2.2) = _
          rw [shape, found]
          simp only [noTarget, empty, List.cons_append, List.nil_append]
          change some (raw.withTriggers (s.workTransitionEvents raw), []) = some (raw, [])
          rw [quiet, withTriggers_nil]
        have read : nextEnv.lookup pickVar = some (.obj first) := Env.lookup_bind _ _ _
        have notSpell : (raw.cardDef? first).any (·.hasType .spell) = false := by
          rw [same.cardDef]
          exact excludesSpell_sound restricted selected
        obtain ⟨t, used, events, path, stopped⟩ := advance_boundNonSpell (workStep_wf wf step)
          reads ready read notSpell base inserted
        exact ⟨t, used + 1, events, path.prepend pending rfl step, stopped⟩

end Riftbound

end
