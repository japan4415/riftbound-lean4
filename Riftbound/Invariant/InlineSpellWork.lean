module

public import Riftbound.Invariant.RunWork

/-! # One registry certificate for the Spells that can run inline (I12) -/

@[expose] public section

namespace Riftbound

/-- Object-cost Spells use a deferred declaration. Any other Spell with an inline body must
have a terminating body under the ordinary dispatcher rules. -/
def CardDef.inlineSpellWorkSupported (defn : CardDef) : Bool :=
  if defn.spellObjectCost.isSome then true else
  match defn.spellEffect.bind (·.forPick .plain) with
  | none => true
  | some effect =>
    !(defn.hasType .spell && effect.choices.isEmpty && effect.playerTarget.isNone) ||
      effect.body.observedWorkSupported

/-- Check inline Spell bodies once over the registered definitions. -/
def CardDB.inlineSpellWorkSupported (db : CardDB) : Bool :=
  db.cards.all CardDef.inlineSpellWorkSupported

private theorem CardDef.supported_inline_body {defn : CardDef} {effect : EffectDef}
    (supported : defn.inlineSpellWorkSupported = true)
    (ordinary : defn.spellObjectCost.isSome = false)
    (selected : defn.spellEffect.bind (·.forPick .plain) = some effect)
    (eligible : (defn.hasType .spell && effect.choices.isEmpty && effect.playerTarget.isNone) = true) :
    effect.body.ObservedFinite := by
  apply Effect.observedFinite_of_supported
  simpa only [CardDef.inlineSpellWorkSupported, ordinary, Bool.false_eq_true, ite_false,
    selected, eligible, Bool.not_true, Bool.false_or] using supported

private theorem CardDef.inlineSpellWorkSupported_animated (defn : CardDef) (might : Nat) :
    (defn.withUnitGearMight might).inlineSpellWorkSupported = defn.inlineSpellWorkSupported := by
  have spell : (defn.withUnitGearMight might).hasType .spell = defn.hasType .spell := by
    unfold CardDef.hasType CardDef.withUnitGearMight
    dsimp only
    split <;> simp
  simp only [CardDef.inlineSpellWorkSupported, CardDef.spellObjectCost, spell] <;> rfl

private theorem GameState.inlineSpellWorkSupported_of_lookup {s : GameState} {id : ObjId} {defn : CardDef}
    (certified : s.cards.inlineSpellWorkSupported = true) (found : s.cardDef? id = some defn) :
    defn.inlineSpellWorkSupported = true := by
  change ((s.obj? id).bind fun obj =>
    (((s.attachmentCopyOf id obj).map (·.card)) <|> obj.kind.cardId?).bind fun key =>
      (s.cards.find? key).bind fun printed =>
        some ((obj.unitGearEffects.head?.map Prod.snd).elim printed printed.withUnitGearMight)) =
    some defn at found
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
  obtain ⟨obj, _, key, _, printed, lookup, rfl⟩ := found
  have supported := List.all_eq_true.mp certified printed (CardDB.find?_mem lookup)
  cases animated : obj.unitGearEffects.head?.map Prod.snd with
  | none => exact supported
  | some might =>
    simpa only [Option.elim_some, CardDef.inlineSpellWorkSupported_animated] using supported

private theorem playSpellStep_certified_routes {s : GameState} {p : PlayerId} {src : ObjId}
    {env : Env} {selector : Selector} {more : EffectList} {result : GameState × List Frame × List Event}
    (certified : s.cards.inlineSpellWorkSupported = true)
    (cast : playSpellStep s p src env selector more effectAddPolicy = some result) :
    result.2.1 = [.run p src env more] ∨
      ∃ item body, result.2.1 = [.run p item {} body, .cleanup, .run p src env more] ∧ body.ObservedFinite := by
  unfold playSpellStep at cast
  split at cast
  · rename_i id rest selected
    split at cast
    · obtain rfl := Option.some.inj cast
      exact .inl (castLimitedStep_resume _ _ _ _ _ _ _ _)
    · rename_i ordinary
      split at cast
      · rename_i defn effect found
        split at cast
        · rename_i eligible
          have defnLookup : s.cardDef? id = some defn := by
            cases lookup : s.cardDef? id <;> simp only [lookup, Option.bind_none, Option.bind_some] at found
            · contradiction
            · cases inner : (‹CardDef›.spellEffect.bind (·.forPick .plain)) <;> simp_all
          have declared : defn.spellEffect.bind (·.forPick .plain) = some effect := by
            cases printed : defn.spellEffect with
            | none => simp [defnLookup, printed] at found
            | some authored =>
              cases resolved : authored.forPick .plain with
              | none => simp [defnLookup, printed, resolved] at found
              | some resolvedBody =>
                simpa [defnLookup, printed, resolved] using found
          have notDeferred : defn.spellObjectCost.isSome = false := by
            simpa only [defnLookup, Option.any_some, Bool.not_eq_true] using ordinary
          have ready : (defn.hasType .spell && effect.choices.isEmpty && effect.playerTarget.isNone) = true := by
            simp only [Bool.and_eq_true] at eligible ⊢
            exact eligible.1
          have body := CardDef.supported_inline_body (s.inlineSpellWorkSupported_of_lookup certified defnLookup)
            notDeferred declared ready
          obtain ⟨⟨board, item⟩, moved, rfl⟩ := Option.map_eq_some_iff.mp cast
          exact .inr ⟨item, _, rfl, .cons body (.cons (.bin .self) .nil)⟩
        · contradiction
      · contradiction
  · contradiction

private theorem Effect.ObservedFiniteWith.playDirect (selector : Selector)
    (direct : (Effect.prim (.play selector)).pickSel? = none) :
    (Effect.prim (.play selector)).ObservedFiniteWith (fun db => db.inlineSpellWorkSupported = true) := by
  intro s p src env more rest keeps wf reads certified pending base inserted
  let live := env.withMight s.mightTable
  cases cast : playSpellStep s p src live selector more effectAddPolicy with
  | none => exact advance_run_playPermanent wf reads pending direct cast base inserted
  | some result =>
    rcases playSpellStep_certified_routes certified cast with deferred | ⟨item, body, frames, finite⟩
    · apply advance_run_rule wf reads pending ?_ (fun _ held q ne => held.insert inserted q ne)
      change RunContinuation p src more keeps
        ((runEffect s p src live (.prim (.play selector)) more effectAddPolicy).2.1 ++ rest)
      simp only [runEffect, direct, runEffect1, runPrimEffect, cast, deferred]
      exact ⟨live, rest, rfl, base⟩
    · obtain ⟨board, frames', events⟩ := result
      change frames' = _ at frames
      subst frames'
      have frontier := advance_run_inlineSpell_prefix wf reads pending direct cast finite base inserted
      exact frontier.then reads (fun _ safe _ ⟨tail, stack, held⟩ =>
        .resume safe ⟨live, tail, stack, held⟩)

/-- Every Play in the caller can use the fixed database certificate, including after an
automatic selection refreshed the state. -/
theorem Effect.ObservedFiniteWith.play (selector : Selector) :
    (Effect.prim (.play selector)).ObservedFiniteWith (fun db => db.inlineSpellWorkSupported = true) :=
  .withResolutionPick _ (.playDirect selector) (.playDirect (.var pickVar) rfl)
    (fun _ _ _ _ impossible => by cases impossible)

end Riftbound

end
