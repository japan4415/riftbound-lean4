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

/-- Check each instruction in a Run that can contain both attachment and ordinary work. -/
def EffectList.attachmentWorkSupported : EffectList → Bool
  | .nil => true
  | .cons effect more =>
    let attaches := match effect with
      | .prim pr => pr.isAttachmentWork
      | _ => false
    (effect.observedWorkSupported || attaches) && more.attachmentWorkSupported

/-- A Run can use the database's certificate for each attachment before resuming its tail. -/
theorem advance_attachment_program {s : GameState} {p : PlayerId} {src : ObjId} {env : Env}
    {program : EffectList} {rest : List Frame} {keeps : List Frame → Prop}
    (wf : s.WF) (reads : MightRead.database s.cards) (certified : s.cards.attachmentWorkSupported = true)
    (supported : program.attachmentWorkSupported = true)
    (pending : s.pending = .run p src env program :: rest)
    (base : keeps rest) (inserted : ∀ tail, keeps tail → ∀ q, q ≠ [] → keeps (insertTriggers q tail)) :
    AdvanceTo s keeps := by
  cases program with
  | nil => exact advance_run_program wf reads pending .nil keeps base inserted
  | cons effect more =>
    obtain ⟨first, remaining⟩ := Bool.and_eq_true_iff.mp supported
    have step : AdvanceTo s (RunContinuation p src more keeps) := by
      rcases Bool.or_eq_true_iff.mp first with ordinary | attachment
      · exact effect.observedFinite_of_supported ordinary s p src env more rest keeps
          wf reads pending base inserted
      · cases effect <;> try (cases attachment)
        exact advance_attachment_instruction wf reads certified attachment pending base inserted
    obtain ⟨next, used, events, path, boundary | ⟨continued, safe, cards⟩⟩ := step
    · exact ⟨next, used, events, path, Or.inl boundary⟩
    · obtain ⟨_, _, stack, tracked⟩ := continued
      obtain ⟨t, later, moreEvents, continuation, ready⟩ :=
        advance_attachment_program safe (cards.symm ▸ reads) (cards.symm ▸ certified)
          remaining stack tracked inserted
      exact ⟨t, used + later, events ++ moreEvents, path.append continuation,
        ready.imp_right (fun ⟨kept, safe, known⟩ => ⟨kept, safe, known.trans cards⟩)⟩
termination_by structural program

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
