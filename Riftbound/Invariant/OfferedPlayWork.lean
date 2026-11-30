module

public import Riftbound.Invariant.RunWorkCore

/-! # Selection and funding for cards played during resolution (I12) -/

@[expose] public section

namespace Riftbound

/-- Deferred Spell play queues the declaration and keeps the caller's Run unchanged. -/
theorem castLimitedStep_resume (s : GameState) (p : PlayerId) (src : ObjId)
    (env : Env) (card : ObjId) (price : EffectPlayPrice) (exit : LimitedSpellExit) (more : EffectList) :
    (castLimitedStep s p src env card price exit more effectAddPolicy).2.1 = [.run p src env more] := by
  unfold castLimitedStep
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- An eligible optional offer asks whether to play, while an exhausted offer resumes its caller. -/
theorem Effect.ObservedFinite.offerNextCardPlay (cards : List ObjId) (remaining : Nat)
    (price : EffectPlayPrice) : (Effect.offerNextCardPlay cards remaining price).ObservedFinite := by
  apply Effect.ObservedFinite.ofProgramOrDecision
  intro s p src env more
  cases remaining with
  | zero => exact .inl ⟨env, .nil, .nil, rfl⟩
  | succ remaining =>
    cases available : cards.filter (fun card => effectCardPlayable s p card env price effectAddPolicy) with
    | nil =>
      exact .inl ⟨env, .nil, .nil, by simp [runEffect, Effect.pickSel?, runEffect1, available, EffectList.append]⟩
    | cons first others =>
      refine .inr ⟨.mayDo p src env (.chooseOfferedPlay cards (remaining + 1) price first others) more,
        [], ?_, rfl⟩
      simp [runEffect, Effect.pickSel?, runEffect1, available]

/-- After accepting the offer, choose a physical card to play. -/
theorem Effect.ObservedFinite.chooseOfferedPlay (cards : List ObjId) (remaining : Nat)
    (price : EffectPlayPrice) (first : ObjId) (others : List ObjId) :
    (Effect.chooseOfferedPlay cards remaining price first others).ObservedFinite := by
  intro s p src env more rest keeps wf reads pending _ _
  exact advance_run_decision wf reads pending rfl

/-- Continue a multi-card offer with the actual remaining limit and remaining candidates. -/
theorem Effect.ObservedFinite.afterOfferedPlay (card : ObjId) (cards : List ObjId) (remaining : Nat)
    (price : EffectPlayPrice) : (Effect.afterOfferedPlay card cards remaining price).ObservedFinite := by
  apply Effect.ObservedFinite.ofPrograms
  intro s p src env more
  let count := if env.lookup pickVar == some (.obj card) then remaining else remaining - 1
  exact ⟨.cons (.offerNextCardPlay cards count price) .nil, .cons (.offerNextCardPlay cards count price) .nil, rfl⟩

/-- A selected Spell is queued for its declaration. A permanent follows its funded plans. -/
theorem Effect.ObservedFinite.playOfferedCard (cards : List ObjId) (remaining : Nat)
    (price : EffectPlayPrice) (baseOnly : Bool) :
    (Effect.playOfferedCard cards remaining price baseOnly).ObservedFinite := by
  apply Effect.ObservedFinite.ofPrograms
  intro s p src env more
  cases lookup : env.lookup pickVar with
  | none => exact ⟨.nil, .nil, by simp [runEffect, Effect.pickSel?, runEffect1, lookup, EffectList.append]⟩
  | some value =>
    cases value
    case obj card =>
      by_cases spell : (s.cardDef? card).any (·.hasType .spell) = true
      · exact ⟨.nil, .nil, by simp only [runEffect, Effect.pickSel?, runEffect1, lookup, spell, ite_true,
          castLimitedStep_resume, EffectList.append]⟩
      · let terms := env.permanentPlayTerms price none baseOnly
        let options := effectPermanentFinalizations s p card env price effectAddPolicy baseOnly
        have available : options.ObservedFinite :=
          fundedPermanentOptions_observedFinite s p card terms effectAddPolicy
        let after := Effect.afterOfferedPlay card (cards.erase card) remaining price
        cases baseOnly with
        | false => exact ⟨.cons options (.cons after .nil), .cons available (.cons (.afterOfferedPlay card (cards.erase card) remaining price) .nil),
            by simp only [runEffect, Effect.pickSel?, runEffect1, lookup, ite_eq_right spell,
              Bool.false_eq_true, ite_false, EffectList.append, options, after]⟩
        | true => exact ⟨.cons options .nil, .cons available .nil, by
            simp only [runEffect, Effect.pickSel?, runEffect1, lookup, ite_eq_right spell,
              ite_true, EffectList.append, options]⟩
    all_goals
      exact ⟨.nil, .nil, by simp [runEffect, Effect.pickSel?, runEffect1, lookup, EffectList.append]⟩

/-- Required Play selects among legal candidates and binds a singleton automatically. -/
theorem Effect.ObservedFinite.playCard (selector : Selector) (price : EffectPlayPrice)
    (baseOnly : Bool) : (Effect.playCard selector price baseOnly).ObservedFinite := by
  apply Effect.ObservedFinite.ofProgramOrDecision
  intro s p src env more
  let cards := (effectPlayCandidates s p src env selector).filter (fun id =>
    (s.obj? id).any (·.kind.phys?.isSome) && effectCardPlayable s p id env price effectAddPolicy baseOnly)
  change (∃ (nextEnv : Env) (program : EffectList), program.ObservedFinite ∧
      [requiredCardPlayFrame s p src env selector price effectAddPolicy more baseOnly] =
        [.run p src nextEnv (program.append more)]) ∨
    (∃ f tail, [requiredCardPlayFrame s p src env selector price effectAddPolicy more baseOnly] = f :: tail ∧
      NonNeutralDecision (f :: tail))
  have frame : requiredCardPlayFrame s p src env selector price effectAddPolicy more baseOnly =
      match cards with
      | [] => .run p src env more
      | [card] => .run p src (env.bindPick card false) (.cons (.playOfferedCard cards 1 price baseOnly) more)
      | first :: later => .pickDo p src env first later (.playOfferedCard cards 1 price baseOnly) more := rfl
  cases selected : cards with
  | nil => exact .inl ⟨env, .nil, .nil, by rw [frame, selected]; rfl⟩
  | cons first remaining =>
    cases remaining with
    | nil =>
      let play := Effect.playOfferedCard [first] 1 price baseOnly
      refine .inl ⟨env.bindPick first false, .cons play .nil,
        .cons (.playOfferedCard [first] 1 price baseOnly) .nil, ?_⟩
      rw [frame, selected]
      rfl
    | cons second later =>
      refine .inr ⟨.pickDo p src env first (second :: later) (.playOfferedCard cards 1 price baseOnly) more,
        [], ?_, rfl⟩
      rw [frame, selected]

/-- Banishing a card runs the required Play on the new identity, then restores the caller. -/
theorem Effect.ObservedFinite.banishAndPlayCard (selector : Selector) (price : EffectPlayPrice) :
    (Effect.banishAndPlayCard selector price).ObservedFinite := by
  intro s p src env more rest keeps wf reads pending base inserted
  let live := env.withMight s.mightTable
  have skip (frames : (runEffect s p src live (.banishAndPlayCard selector price) more effectAddPolicy).2.1 =
      [.run p src live more]) : AdvanceTo s (RunContinuation p src more keeps) :=
    advance_run_forks (frames := []) wf reads pending frames (by simp) base inserted
  cases chosen : selector.eval s p src live with
  | none => exact skip (by simp [runEffect, Effect.pickSel?, runEffect1, chosen])
  | some ids =>
    cases ids with
    | nil => exact skip (by simp [runEffect, Effect.pickSel?, runEffect1, chosen])
    | cons id others =>
      cases others with
      | nil =>
        cases banished : banishedPlayId (banishObj p s id).2 with
        | none => exact skip (by simp [runEffect, Effect.pickSel?, runEffect1, chosen, banished])
        | some card =>
          let inside := live.bindPick card false
          apply advance_run_scoped_with (inside := inside) (admitted := fun _ => True) wf reads True.intro
            ((Effect.ObservedFinite.playCard (.var pickVar) price false).withDatabase _) pending ?_ base inserted
          change (runEffect s p src live (.banishAndPlayCard selector price) more effectAddPolicy).2.1 = _
          simp [runEffect, Effect.pickSel?, runEffect1, chosen, banished, inside]
          rfl
      | cons other later => exact skip (by simp [runEffect, Effect.pickSel?, runEffect1, chosen])

/-- Optional Play computes its actual candidates before issuing the first offer. -/
theorem Effect.ObservedFinite.mayPlayCard (selector : Selector) (price : EffectPlayPrice) :
    (Effect.mayPlayCard selector price).ObservedFinite := by
  apply Effect.ObservedFinite.ofPrograms
  intro s p src env _
  let cards := effectPlayCandidates s p src env selector
  exact ⟨.cons (.offerNextCardPlay cards 1 price) .nil, .cons (.offerNextCardPlay cards 1 price) .nil, rfl⟩

/-- Optional permanent plays retain the controller's maximum across separate offers. -/
theorem Effect.ObservedFinite.mayPlayPermanents (selector : Selector) (maximum : Nat)
    (price : EffectPlayPrice) : (Effect.mayPlayPermanents selector maximum price).ObservedFinite := by
  apply Effect.ObservedFinite.ofPrograms
  intro s p src env _
  let cards := (effectPlayCandidates s p src env selector).filter (fun card =>
    (s.cardDef? card).any (fun d => !d.hasType .spell && (d.hasType .unit || d.hasType .gear)))
  exact ⟨.cons (.offerNextCardPlay cards maximum price) .nil,
    .cons (.offerNextCardPlay cards maximum price) .nil, rfl⟩

/-- From the Trash, queue the Spell with its designated exit or use the permanent funding plans. -/
theorem Effect.ObservedFinite.playSelfFromTrash (cost : Cost) (exit : LimitedSpellExit) :
    (Effect.playSelfFromTrash cost exit).ObservedFinite := by
  apply Effect.ObservedFinite.ofPrograms
  intro s p src env more
  by_cases member : src ∈ s.zone (.player p .trash)
  · by_cases spell : (s.cardDef? src).any (·.hasType .spell) = true
    · exact ⟨.nil, .nil, by simp [runEffect, Effect.pickSel?, runEffect1, member, spell, castLimitedStep_resume, EffectList.append]⟩
    · let price := EffectPlayPrice.alternateBase cost
      let options := effectPermanentFinalizations s p src env price effectAddPolicy
      let terms := env.permanentPlayTerms price none
      exact ⟨.cons options .nil, .cons (fundedPermanentOptions_observedFinite s p src terms _) .nil,
        by simp [runEffect, Effect.pickSel?, runEffect1, member, spell, EffectList.append, options, price]⟩
  · exact ⟨.nil, .nil, by simp [runEffect, Effect.pickSel?, runEffect1, member, EffectList.append]⟩

/-- A nonempty private look offers a choice; an empty offer resumes the outer instructions. -/
theorem Effect.ObservedFinite.banishAndPlayLooked (discount : Nat) (filters : FilterList) :
    (Effect.banishAndPlayLooked discount filters).ObservedFinite := by
  apply Effect.ObservedFinite.ofProgramOrDecision
  intro s p src env more
  cases candidates : lookedPlayCandidates s p src env discount filters effectAddPolicy with
  | nil => exact .inl ⟨env, .nil, .nil,
      by simp only [runEffect, Effect.pickSel?, runEffect1, candidates, EffectList.append]⟩
  | cons first later =>
    exact .inr ⟨.mayDo p src env (.chooseLookedToPlay discount first later) more, [],
      by simp only [runEffect, Effect.pickSel?, runEffect1, candidates], rfl⟩

/-- Accepting the private look offer opens its recorded card choice. -/
theorem Effect.ObservedFinite.chooseLookedToPlay (discount : Nat) (first : ObjId) (later : List ObjId) :
    (Effect.chooseLookedToPlay discount first later).ObservedFinite := by
  intro s p src env more rest keeps wf reads pending _ _
  exact advance_run_decision wf reads pending rfl

private theorem lookedPlans_finite
    (card : ObjId) (terms : EffectPlayTerms) (options : List (ReducedPermanentPlay × Bool)) :
    (Effect.eitherOf (EffectList.ofList
      (if options.any Prod.snd then
        options.map (fun (plan, _) => Effect.fundPermanentFromEffect card terms plan [])
      else options.map (fun (plan, _) => Effect.finishFundedPermanent card terms plan [])))).ObservedFinite := by
  apply Effect.ObservedFinite.eitherOf
  apply EffectList.ObservedFinite.ofList
  intro e member
  split at member
  · obtain ⟨⟨plan, _⟩, _, rfl⟩ := List.mem_map.mp member
    exact .fundPermanentFromEffect card terms plan []
  · obtain ⟨⟨plan, _⟩, _, rfl⟩ := List.mem_map.mp member
    exact .finishFundedPermanent card terms plan []

/-- The selected looked-at card, if still present, follows the projected Banish and funding plans. -/
theorem Effect.ObservedFinite.banishLookedForPlay (discount : Nat) :
    (Effect.banishLookedForPlay discount).ObservedFinite := by
  apply Effect.ObservedFinite.ofPrograms
  intro s p src env more
  cases selected : env.lookup pickVar with
  | none => exact ⟨.nil, .nil,
      by simp only [runEffect, Effect.pickSel?, runEffect1, banishLookedStep, selected, EffectList.append]⟩
  | some value =>
    cases value
    case obj card =>
      by_cases present : (env.lookedCards.contains card && (s.zone (.player p .mainDeck)).contains card) = true
      · let r := banishObj p s card
        let terms : EffectPlayTerms := { price := .reduceEnergy discount, banishBeforeFunding := true }
        let options := (banishedPlayId r.2).toList.flatMap (fun id =>
          fundablePermanentChoices r.1 p id terms effectAddPolicy)
        exact ⟨_, .cons (lookedPlans_finite card terms options) .nil, by
          simp only [runEffect, Effect.pickSel?, runEffect1, banishLookedStep, selected, present, ite_true,
            EffectList.append, options, r, terms]⟩
      · exact ⟨.nil, .nil, by
          simp only [runEffect, Effect.pickSel?, runEffect1, banishLookedStep, selected, ite_eq_right present,
            EffectList.append]⟩
    all_goals exact ⟨.nil, .nil, by
      simp only [runEffect, Effect.pickSel?, runEffect1, banishLookedStep, selected, EffectList.append]⟩

end Riftbound

end
