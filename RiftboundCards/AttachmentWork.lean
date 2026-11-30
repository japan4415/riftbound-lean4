module

public import Riftbound.Invariant.AttachmentWork
public import Riftbound.Rules.TeamSetup
public import RiftboundCards.Registry

/-! # Certified effect work in the registered card pool -/

public section

namespace RiftboundCards

open Riftbound

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Every attachment replacement in the registry uses certified effect work. -/
theorem db_attachmentWorkSupported : db.attachmentWorkSupported = true := by decide

/-- Limited's blank Battlefield preserves the registered attachment certificate. -/
theorem db_limited_attachmentWorkSupported : db.withLimitedBlank.attachmentWorkSupported = true := by
  unfold CardDB.withLimitedBlank
  split
  · exact db_attachmentWorkSupported
  · change (db.cards ++ [limitedBlankBattlefield]).all
        (fun card => card.abilities.all Ability.attachmentWorkSupported) = true
    rw [List.all_append]
    change (db.attachmentWorkSupported && true) = true
    simp only [db_attachmentWorkSupported, Bool.true_and]

/-- The ability-free Battlefield supplied when a seat concedes preserves the certificate. -/
theorem attachmentWorkSupported_withConcessionBattlefield {db : CardDB}
    (supported : db.attachmentWorkSupported = true) :
    db.withConcessionBattlefield.attachmentWorkSupported = true := by
  unfold CardDB.withConcessionBattlefield
  split
  · exact supported
  · change (db.cards ++ [concessionBattlefieldToken]).all
        (fun card => card.abilities.all Ability.attachmentWorkSupported) = true
    rw [List.all_append]
    change (db.attachmentWorkSupported && true) = true
    simp only [supported, Bool.true_and]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Every registered Spell that can resolve inline has a certified body. -/
theorem db_inlineSpellWorkSupported : db.inlineSpellWorkSupported = true := by decide

/-- Limited's blank Battlefield adds no inline Spell. -/
theorem db_limited_inlineSpellWorkSupported : db.withLimitedBlank.inlineSpellWorkSupported = true := by
  unfold CardDB.withLimitedBlank
  split
  · exact db_inlineSpellWorkSupported
  · change (db.cards ++ [limitedBlankBattlefield]).all CardDef.inlineSpellWorkSupported = true
    rw [List.all_append]
    change (db.inlineSpellWorkSupported && true) = true
    simp only [db_inlineSpellWorkSupported, Bool.true_and]

/-- The Battlefield supplied for concession adds no inline Spell. -/
theorem inlineSpellWorkSupported_withConcessionBattlefield {db : CardDB}
    (supported : db.inlineSpellWorkSupported = true) :
    db.withConcessionBattlefield.inlineSpellWorkSupported = true := by
  unfold CardDB.withConcessionBattlefield
  split
  · exact supported
  · change (db.cards ++ [concessionBattlefieldToken]).all CardDef.inlineSpellWorkSupported = true
    rw [List.all_append]
    change (db.inlineSpellWorkSupported && true) = true
    simp only [supported, Bool.true_and]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- The selectable bodies of every fully implemented registered card pass the program check. -/
theorem db_fullProgramWorkSupported :
    (db.cards.filter (·.status == .full)).all (fun card =>
      (card.spellEffect.toList ++ card.allAbilities.filterMap Ability.effectDef).all (fun definition =>
        (if definition.modes.isEmpty then [definition.body] else definition.modes.map SpellMode.body).all
          (·.programWorkSupported true))) = true := by decide

/-- A fully implemented card's ordinary body or one of its listed modes passes the program check. -/
theorem fullCardProgramWorkSupported {card : CardDef} {definition : EffectDef} {body : Effect}
    (registered : card ∈ db.cards) (full : card.status = .full)
    (declared : definition ∈ card.spellEffect.toList ++ card.allAbilities.filterMap Ability.effectDef)
    (selected : (definition.modes.isEmpty = true ∧ body = definition.body) ∨
      ∃ mode ∈ definition.modes, body = mode.body) :
    body.programWorkSupported true = true := by
  have fullMember : card ∈ db.cards.filter (·.status == .full) := List.mem_filter.mpr ⟨registered, by simp [full]⟩
  have cardSupported := List.all_eq_true.mp db_fullProgramWorkSupported card fullMember
  have definitionSupported := List.all_eq_true.mp cardSupported definition declared
  apply List.all_eq_true.mp definitionSupported
  split <;> rename_i empty
  · rcases selected with ⟨_, rfl⟩ | ⟨mode, member, _⟩
    · simp
    · have : definition.modes = [] := List.isEmpty_iff.mp empty
      simp [this] at member
  · rcases selected with ⟨contrary, _⟩ | ⟨mode, member, rfl⟩
    · contradiction
    · exact List.mem_map.mpr ⟨mode, member, rfl⟩

end RiftboundCards

end
