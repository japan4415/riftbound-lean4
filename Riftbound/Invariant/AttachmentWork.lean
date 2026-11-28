module

public import Riftbound.Invariant.RunWork

/-!
# Observed attachment work (I12)

Check the database's attachment replacements once. Attached Equipment can only call those
certified bodies, even when an object's effective definition comes from copying or animation.
-/

@[expose] public section

namespace Riftbound

/-- Check the body of a replacement that can run when its source becomes attached. -/
def Ability.attachmentWorkSupported : Ability → Bool
  | .replacement .attach _ definition => definition.body.observedWorkSupported
  | _ => true

/-- All written attachment replacements in a database use the certified effect fragment. -/
def CardDB.attachmentWorkSupported (db : CardDB) : Bool :=
  db.cards.all (fun card => card.abilities.all Ability.attachmentWorkSupported)

private theorem CardDef.keywordAttachmentWorkSupported (card : CardDef) :
    card.keywordAbilities.all Ability.attachmentWorkSupported = true := by
  simp only [CardDef.keywordAbilities, CardDef.printedKeywordAbilities, List.all_append,
    Bool.and_eq_true, List.all_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro entry _
    obtain ⟨keyword, arg⟩ := entry
    cases keyword <;> cases arg <;> try rfl
    cases card.equipXP <;> rfl
  · apply List.all_eq_true.mpr
    intro entry _
    obtain ⟨keyword, arg⟩ := entry
    cases keyword <;> cases arg <;> try rfl
    by_cases disabled : (card.status == .todo || card.abilities.any Ability.isEmpower) = true <;>
      simp [disabled, Ability.empower, Ability.attachmentWorkSupported]
  · unfold CardDef.championPlay
    split
    · split <;> rfl
    · rfl
  · unfold CardDef.legendAbilities
    split <;> rfl

private theorem GameState.attachmentAbilitySupported {s : GameState} {id : ObjId} {definition : CardDef}
    (certified : s.cards.attachmentWorkSupported = true) (found : s.cardDef? id = some definition) :
    definition.fullAbilities.all Ability.attachmentWorkSupported = true := by
  change ((s.obj? id).bind fun obj =>
    (((s.attachmentCopyOf id obj).map (·.card)) <|> obj.kind.cardId?).bind fun key =>
      (s.cards.find? key).bind fun printed =>
        some ((obj.unitGearEffects.head?.map Prod.snd).elim printed printed.withUnitGearMight)) =
    some definition at found
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
  obtain ⟨obj, _, key, _, printed, lookup, rfl⟩ := found
  have selected := List.all_eq_true.mp certified printed (CardDB.find?_mem lookup)
  have written : ((obj.unitGearEffects.head?.map Prod.snd).elim printed
      printed.withUnitGearMight).abilities.all Ability.attachmentWorkSupported = true := by
    cases animated : obj.unitGearEffects.head?.map Prod.snd
    · exact selected
    · exact selected
  rw [CardDef.fullAbilities, List.all_append, written, Bool.true_and]
  exact CardDef.keywordAttachmentWorkSupported _

/-- Every queued attachment replacement is a certified Run if the database passed its check. -/
theorem attachmentReplacementFrames_finite {s : GameState} {events : List Event} {f : Frame}
    (certified : s.cards.attachmentWorkSupported = true)
    (member : f ∈ attachmentReplacementFrames s events) : f.FiniteRun := by
  unfold attachmentReplacementFrames at member
  obtain ⟨event, eventMem, added⟩ := List.mem_flatMap.mp member
  clear member eventMem
  cases event <;> try (simp at added; done)
  case attached gear unit =>
    cases object : s.obj? gear <;> cases lookup : s.cardDef? gear
    all_goals simp only [object, lookup, List.not_mem_nil] at added
    case some.some host definition =>
      obtain ⟨effect, generated, rfl⟩ := List.mem_map.mp added
      obtain ⟨ability, present, body⟩ := List.mem_filterMap.mp generated
      have supported := List.all_eq_true.mp (s.attachmentAbilitySupported certified lookup) ability present
      clear generated added present
      cases ability <;> try cases body
      case replacement point condition definition =>
        cases point <;> try cases body
        let env : Env := { slots := [.obj unit] }
        change (if condition.eval s host.controller gear env == some true then some definition.body
          else none) = some effect at body
        split at body
        · obtain rfl := Option.some.inj body
          exact ⟨_, _, _, _, rfl, .cons (definition.body.observedFinite_of_supported supported) .nil⟩
        · cases body

/-- The primitive attaches Equipment either directly or after a Weaponmaster payment. -/
def Prim.isAttachmentWork : Prim → Bool
  | .attach .. | .attachPaying .. => true
  | _ => false

private theorem attachmentDispatch (s : GameState) (p : PlayerId) (src : ObjId) (env : Env)
    (pr : Prim) (more : EffectList) (attaches : pr.isAttachmentWork = true) :
    runEffect s p src env (.prim pr) more effectAddPolicy =
      match applyPrim s p src env pr with
      | none => (s, [.run p src env more], [.skipped src])
      | some (board, events) => (board, attachmentReplacementFrames board events ++ [.run p src env more], events) := by
  cases pr <;> try (simp [Prim.isAttachmentWork] at attaches; done)
  all_goals
    simp only [runEffect, Effect.pickSel?, Prim.pickSel?, runEffect1, runPrimEffect,
      effectDamageBatch?, permanentPlayEffects]
    by_cases small : s.turnFx.length < 2
    all_goals
      simp only [small, ite_true, ite_false, bind, Option.bind]
      cases applyPrim s p src env _ <;> rfl

/-- An Attach or paid Attach in a checked database runs its replacements before resuming. -/
theorem advance_attachment_instruction {s : GameState} {p : PlayerId} {src : ObjId} {env : Env}
    {pr : Prim} {more : EffectList} {rest : List Frame} {keeps : List Frame → Prop}
    (wf : s.WF) (reads : MightRead.database s.cards) (certified : s.cards.attachmentWorkSupported = true)
    (attaches : pr.isAttachmentWork = true)
    (pending : s.pending = .run p src env (.cons (.prim pr) more) :: rest)
    (base : keeps rest) (inserted : ∀ tail, keeps tail → ∀ q, q ≠ [] → keeps (insertTriggers q tail)) :
    AdvanceTo s (RunContinuation p src more keeps) := by
  let live := env.withMight s.mightTable
  cases applied : applyPrim s p src live pr with
  | none =>
    apply advance_run_forks (frames := []) wf reads pending
    · change (runEffect s p src live (.prim pr) more effectAddPolicy).2.1 = _
      rw [attachmentDispatch s p src live pr more attaches, applied] <;> rfl
    · simp
    · exact base
    · exact inserted
  | some result =>
    obtain ⟨board, emitted⟩ := result
    have same := (applyPrim_safe applied).same
    unfold SameMeta at same
    have cards : board.cards = s.cards := by
      have projected := congrArg GameState.cards same
      exact projected
    apply advance_run_forks (frames := attachmentReplacementFrames board emitted) wf reads pending
    · change (runEffect s p src live (.prim pr) more effectAddPolicy).2.1 = _
      rw [attachmentDispatch s p src live pr more attaches, applied] <;> rfl
    · exact fun _ member => attachmentReplacementFrames_finite (cards.symm ▸ certified) member
    · exact base
    · exact inserted

mutual

/-- Check ordinary effects and the attachment instructions justified by a database certificate.
Carry the certificate into nested effects and each invocation scheduled by the instruction. -/
def Effect.attachmentWorkSupported : Effect → Bool
  | .prim pr => pr.isAttachmentWork || (Effect.prim pr).observedWorkSupported
  | .seq program => program.attachmentWorkSupported
  | .ifThen _ yes no => yes.attachmentWorkSupported && no.attachmentWorkSupported
  | .doThen (.prim pr) body =>
    (pr.linkedCostSupported && body.attachmentWorkSupported) ||
      (Effect.doThen (.prim pr) body).observedWorkSupported
  | .bind _ _ body | .forEach _ body | .eachPlayer _ body | .repeatN _ body =>
    body.attachmentWorkSupported
  | .lookAtTop _ body | .revealHand _ body | .revealDeckTops _ body => body.attachmentWorkSupported
  | .equipWithCost .. => true
  | effect => effect.observedWorkSupported
termination_by structural effect => effect

/-- Check each instruction in a Run under the same database certificate. -/
def EffectList.attachmentWorkSupported : EffectList → Bool
  | .nil => true
  | .cons effect more => effect.attachmentWorkSupported && more.attachmentWorkSupported
termination_by structural program => program

end

private abbrev Effect.AttachmentFinite (effect : Effect) :=
  effect.ObservedFiniteWith (fun db => db.attachmentWorkSupported = true)

private theorem advance_attachment_schedule {s : GameState} {p : PlayerId} {src : ObjId}
    {env nextEnv : Env} {effect : Effect} {more program : EffectList} {rest : List Frame}
    {keeps : List Frame → Prop} (wf : s.WF) (reads : MightRead.database s.cards)
    (pending : s.pending = .run p src env (.cons effect more) :: rest)
    (starts : (runEffect s p src (env.withMight s.mightTable) effect more effectAddPolicy).2.1 =
      [.run p src nextEnv program])
    (base : keeps rest) (inserted : ∀ tail, keeps tail → ∀ q, q ≠ [] → keeps (insertTriggers q tail)) :
    AdvanceTo s (RunContinuation p src program keeps) := by
  apply advance_run_rule wf reads pending ?_ (fun _ tracked q ne => tracked.insert inserted q ne)
  dsimp only
  rw [starts]
  exact ⟨nextEnv, rest, rfl, base⟩

private theorem advance_attachment_body {s : GameState} {p : PlayerId} {src : ObjId}
    {env nextEnv : Env} {effect body : Effect} {more : EffectList} {rest : List Frame}
    {keeps : List Frame → Prop} (wf : s.WF) (reads : MightRead.database s.cards)
    (certificate : s.cards.attachmentWorkSupported = true)
    (pending : s.pending = .run p src env (.cons effect more) :: rest)
    (starts : (runEffect s p src (env.withMight s.mightTable) effect more effectAddPolicy).2.1 =
      [.run p src nextEnv (.cons body more)])
    (finite : body.AttachmentFinite) (base : keeps rest)
    (inserted : ∀ tail, keeps tail → ∀ q, q ≠ [] → keeps (insertTriggers q tail)) :
    AdvanceTo s (RunContinuation p src more keeps) := by
  apply (advance_attachment_schedule wf reads pending starts base inserted).thenCards reads
  intro t safe known cards continued
  obtain ⟨_, _, stack, tracked⟩ := continued
  exact finite t p src _ more _ keeps safe known (cards.symm ▸ certificate) stack tracked inserted

private theorem Effect.AttachmentFinite.conditional (test : Condition) {yes no : Effect}
    (onYes : yes.AttachmentFinite) (onNo : no.AttachmentFinite) :
    (Effect.ifThen test yes no).AttachmentFinite := by
  intro s p src env more rest keeps wf reads certificate pending base inserted
  let live := env.withMight s.mightTable
  have refreshed : live.withMight s.mightTable = live := rfl
  cases result : test.eval s p src live with
  | none =>
    apply advance_attachment_schedule wf reads pending (nextEnv := live) ?_ base inserted
    simp only [runEffect, Effect.pickSel?, runEffect1, ← show live = env.withMight s.mightTable from rfl,
      refreshed, result]
  | some answer =>
    have finite : (if answer then yes else no).AttachmentFinite := by cases answer <;> assumption
    apply advance_attachment_body wf reads certificate pending (nextEnv := live) ?_ finite base inserted
    simp only [runEffect, Effect.pickSel?, runEffect1, ← show live = env.withMight s.mightTable from rfl,
      refreshed, result]

private theorem Effect.AttachmentFinite.linkedDirect (cost : Prim) {body : Effect}
    (supported : cost.linkedCostSupported = true)
    (direct : (Effect.doThen (.prim cost) body).pickSel? = none) (finite : body.AttachmentFinite) :
    (Effect.doThen (.prim cost) body).AttachmentFinite := by
  intro s p src env more rest keeps wf reads certificate pending base inserted
  let live := env.withMight s.mightTable
  cases paid : (linkedAction s p src live cost).2.1 with
  | false =>
    apply advance_attachment_schedule wf reads pending (nextEnv := live) ?_ base inserted
    rw [runEffect_linkedCost s p src live cost body more supported direct, paid]
    rfl
  | true =>
    apply advance_attachment_body wf reads certificate pending (nextEnv := live) ?_ finite base inserted
    rw [runEffect_linkedCost s p src live cost body more supported direct, paid]
    rfl

private theorem Effect.AttachmentFinite.linked (cost : Prim) {body : Effect}
    (supported : cost.linkedCostSupported = true) (finite : body.AttachmentFinite) :
    (Effect.doThen (.prim cost) body).AttachmentFinite := by
  apply Effect.ObservedFiniteWith.withResolutionPick
  · exact fun direct => Effect.AttachmentFinite.linkedDirect cost supported direct finite
  · change (Effect.doThen (.prim (cost.withSel (.var pickVar))) body).AttachmentFinite
    refine Effect.AttachmentFinite.linkedDirect _ ?_ ?_ finite
    · cases cost <;> simp_all [Prim.linkedCostSupported, Prim.withSel]
    · cases cost <;> simp_all [Prim.linkedCostSupported, Prim.withSel, Effect.pickSel?]
  · intro _ _ _ _ impossible
    cases impossible

private theorem Effect.AttachmentFinite.primitive {pr : Prim} (attaches : pr.isAttachmentWork = true) :
    (Effect.prim pr).AttachmentFinite :=
  fun _ _ _ _ _ _ _ wf reads certificate pending base inserted =>
    advance_attachment_instruction wf reads certificate attaches pending base inserted

private theorem Effect.AttachmentFinite.equipWithCost (gear recipient : Selector) (discount : Nat) :
    (Effect.equipWithCost gear recipient discount).AttachmentFinite := by
  intro s p src env more rest keeps wf reads certificate pending base inserted
  let live := env.withMight s.mightTable
  let payment := Effect.prim (.attachPaying gear recipient discount)
  let next := equipWithCostFrame s p src live gear recipient discount more
  have starts : (runEffect s p src live (.equipWithCost gear recipient discount) more effectAddPolicy).2.1 =
      [next] := rfl
  have route : next = .run p src live more ∨ next = .run p src live (.cons payment more) ∨
      ∃ first second, next = .eitherDo p src live first second more := by
    dsimp only [next, equipWithCostFrame]
    split
    · split
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
          · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
  rcases route with skipped | paid | ⟨first, second, choice⟩
  · exact advance_attachment_schedule wf reads pending (starts.trans (congrArg (· :: []) skipped)) base inserted
  · exact advance_attachment_body wf reads certificate pending (starts.trans (congrArg (· :: []) paid))
      (Effect.AttachmentFinite.primitive rfl) base inserted
  · apply advance_run_decision wf reads pending
    change NonNeutralDecision ((runEffect s p src live (.equipWithCost gear recipient discount) more
      effectAddPolicy).2.1 ++ rest)
    rw [starts, choice]
    rfl

mutual

private theorem Effect.attachmentFinite_of_supported (effect : Effect)
    (supported : effect.attachmentWorkSupported = true) : effect.AttachmentFinite := by
  cases effect <;> try (exact (Effect.observedFinite_of_supported _ supported).withDatabase _)
  case prim pr =>
    rcases Bool.or_eq_true_iff.mp supported with attaches | ordinary
    · exact .primitive attaches
    · exact (Effect.observedFinite_of_supported _ ordinary).withDatabase _
  case ifThen test yes no =>
    obtain ⟨positive, negative⟩ := Bool.and_eq_true_iff.mp supported
    exact .conditional test (yes.attachmentFinite_of_supported positive) (no.attachmentFinite_of_supported negative)
  case bind _ _ body => exact .bind (body.attachmentFinite_of_supported supported)
  case forEach _ body => exact .forEach (body.attachmentFinite_of_supported supported)
  case eachPlayer _ body => exact .eachPlayer (body.attachmentFinite_of_supported supported)
  case repeatN _ body => exact .repeatN (body.attachmentFinite_of_supported supported)
  case lookAtTop count body => exact .lookAtTop count (body.attachmentFinite_of_supported supported)
  case revealHand who body => exact .revealHand who (body.attachmentFinite_of_supported supported)
  case revealDeckTops who body => exact .revealDeckTops who (body.attachmentFinite_of_supported supported)
  case equipWithCost gear recipient discount => exact .equipWithCost gear recipient discount
  case seq program =>
    intro s p src env more rest keeps wf reads certificate pending base inserted
    have starts : (runEffect s p src (env.withMight s.mightTable) (.seq program) more effectAddPolicy).2.1 =
      [.run p src (env.withMight s.mightTable) (program.append more)] := rfl
    apply (advance_attachment_schedule wf reads pending starts base inserted).thenCards reads
    intro t safe known cards continued
    obtain ⟨_, _, stack, tracked⟩ := continued
    exact advance_attachment_appended program safe known (cards.symm ▸ certificate) supported stack tracked inserted
  case doThen first body =>
    cases first <;> try (exact (Effect.observedFinite_of_supported _ supported).withDatabase _)
    case prim pr =>
      rcases Bool.or_eq_true_iff.mp supported with paid | ordinary
      · obtain ⟨cost, following⟩ := Bool.and_eq_true_iff.mp paid
        exact .linked pr cost (body.attachmentFinite_of_supported following)
      · exact (Effect.observedFinite_of_supported _ ordinary).withDatabase _
termination_by structural effect

private theorem advance_attachment_appended (program : EffectList)
    {s : GameState} {p : PlayerId} {src : ObjId} {env : Env} {more : EffectList}
    {rest : List Frame} {keeps : List Frame → Prop}
    (wf : s.WF) (reads : MightRead.database s.cards) (certificate : s.cards.attachmentWorkSupported = true)
    (supported : program.attachmentWorkSupported = true)
    (pending : s.pending = .run p src env (program.append more) :: rest)
    (base : keeps rest) (inserted : ∀ tail, keeps tail → ∀ q, q ≠ [] → keeps (insertTriggers q tail)) :
    AdvanceTo s (RunContinuation p src more keeps) := by
  cases program with
  | nil => exact .resume wf ⟨env, rest, pending, base⟩
  | cons effect earlier =>
    obtain ⟨first, remaining⟩ := Bool.and_eq_true_iff.mp supported
    have step := effect.attachmentFinite_of_supported first s p src env (earlier.append more)
      rest keeps wf reads certificate pending base inserted
    apply step.thenCards reads
    intro t safe known cards continued
    obtain ⟨_, _, stack, tracked⟩ := continued
    exact advance_attachment_appended earlier safe known (cards.symm ▸ certificate) remaining stack tracked inserted
termination_by structural program

end

/-- Execute a Run with the current database's certificate and resume or yield to input. -/
theorem advance_attachment_program {s : GameState} {p : PlayerId} {src : ObjId} {env : Env}
    {program : EffectList} {rest : List Frame} {keeps : List Frame → Prop}
    (wf : s.WF) (reads : MightRead.database s.cards) (certificate : s.cards.attachmentWorkSupported = true)
    (supported : program.attachmentWorkSupported = true)
    (pending : s.pending = .run p src env program :: rest)
    (base : keeps rest) (inserted : ∀ tail, keeps tail → ∀ q, q ≠ [] → keeps (insertTriggers q tail)) :
    AdvanceTo s keeps := by
  have full : s.pending = .run p src env (program.append .nil) :: rest := by
    simpa only [EffectList.append_nil] using pending
  apply (advance_attachment_appended program wf reads certificate supported full base inserted).then reads
  intro t safe known continued
  obtain ⟨_, _, stack, tracked⟩ := continued
  exact advance_run_program safe known stack .nil keeps tracked inserted

/-- Check the current Run's program with attachment instructions treated as certified work. -/
def attachmentRunSupported (s : GameState) : Bool :=
  match s.pending with
  | .run _ _ _ program :: _ => program.attachmentWorkSupported
  | _ => false

/-- Execute the current Run with the fixed database certificate reused at each attachment. -/
theorem advance_attachmentRun_checked {s : GameState} {keeps : List Frame → Prop}
    (wf : s.WF) (reads : MightRead.database s.cards) (certified : s.cards.attachmentWorkSupported = true)
    (supported : attachmentRunSupported s = true) (base : keeps s.pending.tail)
    (inserted : ∀ tail, keeps tail → ∀ q, q ≠ [] → keeps (insertTriggers q tail)) : AdvanceTo s keeps := by
  cases pending : s.pending with
  | nil => simp [attachmentRunSupported, pending] at supported
  | cons frame tail =>
    cases frame <;> try (simp [attachmentRunSupported, pending] at supported; done)
    exact advance_attachment_program wf reads certified
      (by simpa only [attachmentRunSupported, pending] using supported) pending
      (by simpa only [pending, List.tail_cons] using base) inserted

end Riftbound

end
