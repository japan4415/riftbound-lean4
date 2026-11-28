module

import RiftboundTest.CardLab
meta import RiftboundTest.CardLab

/-! # The alternative Equip costs of Blade of the Exile -/

namespace RiftboundTest

open Riftbound

private meta def radianceCase (f : GameState → Option Bool) : Bool :=
  (lab.bind f).getD false

-- The card's play cost uses one Power of its Domain. Equip can instead use one Power
-- of any Domain or exhaust a friendly Unit independently of the Equip target.
#guard radianceCase fun s => do
  let p := s.me
  let (s, blade) ← put s p "RAD-150" .base
  let (s, payer) ← put s p "RAD-011" .base
  let (s, target) ← put s p "RAD-011" .base
  let (s, enemy) ← put s s.you "RAD-011" .base
  let s := s.fund p 0 (fury := 1)
  let d ← s.cardDef? blade
  let resources := ActionKind.activate blade 0 ⟨0, [.fury], none⟩ [target]
  let exhaust (id : ObjId) := ActionKind.activate blade 1 ⟨0, [], none⟩ [target] [] none none (some id)
  let (resourceChain, _) ← (step 100 s ⟨.player p, resources⟩).toOption
  let (exhaustChain, _) ← (step 100 s ⟨.player p, exhaust payer⟩).toOption
  let triedEnemy := step 100 s ⟨.player p, exhaust enemy⟩
  let tired := s.modObj payer (fun obj => { obj with exhausted := true })
  let triedTired := step 100 tired ⟨.player p, exhaust payer⟩
  let byResources := settleChain {} 15 resourceChain
  let byExhaust := settleChain {} 15 exhaustChain
  return d.cost == some ⟨3, [.own]⟩ && d.supertypes.contains .signature &&
    triedEnemy.toOption.isNone && triedTired.toOption.isNone &&
    (byResources.poolOf p).total == 0 && (byExhaust.poolOf p).fury == 1 &&
    (exhaustChain.obj? payer).any (·.exhausted) && (byExhaust.obj? target).any (fun obj => !obj.exhausted) &&
    !(byResources.obj? payer).any (·.exhausted) &&
    (byResources.obj? blade).any (·.attached == some target) &&
    (byExhaust.obj? blade).any (·.attached == some target) && byExhaust.hasKw target .ganking

-- Weaponmaster discounts the resource alternative to zero and still offers the Exhaust alternative.
#guard radianceCase fun s => do
  let p := s.me
  let (s, blade) ← put s p "RAD-150" .base
  let (s, payer) ← put s p "RAD-011" .base
  let (s, _) ← put s p "VEN-074" .base
  let (s, chef) ← put s p "SFD-092" .hand
  let (queued, _) ← (step 100 (s.fund p 5) ⟨.player p, .playCard chef ⟨5, []⟩ []⟩).toOption
  let select ← (legalFrameActions queued).find? (fun action => match action.kind with
    | .putTrigger _ [target] (.pay ..) => target == blade
    | _ => false)
  let (item, _) ← (step 100 queued select).toOption
  let (passed, _) ← (step 100 item ⟨.player p, .pass⟩).toOption
  let last : Action := ⟨.player s.you, .pass⟩
  let (opening, _) ← applyDeclaredAction passed last
  let (resolving, _) ← workStep opening
  let (offer, _) ← (step 100 passed last).toOption
  let pay : Action := ⟨.player p, .decide true⟩
  let exhaust : Action := ⟨.player p, .decide false⟩
  let (byResources, _) ← (step 100 offer pay).toOption
  let (choosePayer, _) ← (step 100 offer exhaust).toOption
  let choose : Action := ⟨.player p, .choose payer⟩
  let (charged, _) ← applyDeclaredAction choosePayer choose
  let (run, steps, prefixEvents) ← chainActionRunPrefix? 8 choosePayer choose
  let .run _ _ _ (.cons (.prim (.attach ..)) _) :: .finishSpell _ :: _ := run.pending
    | none
  let (byExhaust, events) ← (step 100 choosePayer choose).toOption
  let chef' ← (byExhaust.zone (.player p .base)).find? (fun id =>
    (byExhaust.cardDef? id).any (fun d => d.id.code == "SFD-092"))
  return attachmentRunSupported resolving && attachmentRunSupported charged &&
    (chainActionRunPrefix? 8 offer pay).isSome &&
    steps > 0 && (chainActionRunPrefix? (steps - 1) choosePayer choose).isNone &&
    prefixEvents.contains (.exhausted payer) && !prefixEvents.contains (.attached blade chef') &&
    events.take prefixEvents.length == prefixEvents && events.contains (.attached blade chef') &&
    (byResources.obj? blade).any (·.attached == some chef') &&
    (byExhaust.obj? blade).any (·.attached == some chef') &&
    !(byResources.obj? payer).any (·.exhausted) && (byExhaust.obj? payer).any (·.exhausted) &&
    byExhaust.hasKw chef' .ganking && (byResources.poolOf p).total == 0 && (byExhaust.poolOf p).total == 0

-- Nested control flow retains the certificate through a copy and a linked exhaustion cost.
#guard radianceCase fun s => do
  let p := s.me
  let (s, spectacles) ← put s p "VEN-137" .base
  let (s, blade) ← put s p "RAD-150" .base
  let (s, wearer) ← put s p "VEN-074" .base
  let (s, model) ← put s p "RAD-011" .base
  let env : Env := { slots := [.obj spectacles, .obj blade, .obj wearer, .obj model] }
  let first := Effect.prim (.attach (.slot 0) (.slot 2))
  let second := Effect.doThen (.prim (.exhaust (.slot 3))) (.prim (.attach (.slot 1) (.slot 2)))
  let program := EffectList.cons (.seqOf [.ifThen .always first .nop, second]) .nil
  let running := { (s.fund p 0) with pending := [.run p spectacles env program, .priority p] }
  let (finished, events) ← (advance 100 running []).toOption
  let (unpaid, skipped) ← (advance 100 (running.tire model) []).toOption
  let attached := events.filterMap (fun | .attached gear unit => some (gear, unit) | _ => none)
  return attachmentRunSupported running && !generatedRunsSupported running &&
    attached == [(spectacles, wearer), (blade, wearer)] &&
    events.contains (.exhausted model) && !skipped.contains (.attached blade wearer) &&
    (unpaid.obj? blade).any (·.attached.isNone) &&
    (finished.cardDef? model).any (fun copied =>
      (finished.cardDef? wearer).any (·.id == copied.id) && finished.hasKw wearer .ganking)

-- Each seat looks, reveals, and attaches its own Equipment in target order.
#guard radianceCase fun s => do
  let p := s.me
  let q := s.you
  let (s, blade) ← put s p "RAD-150" .base
  let (s, first) ← put s p "SFD-042" .base
  let (s, second) ← put s q "SFD-042" .base
  let (s, ally) ← put s p "VEN-074" .base
  let (s, opponent) ← put s q "VEN-074" .base
  let copies : VarId := ⟨"copies"⟩
  let equipment := Selector.all .you .atBase [.tag ⟨"Equipment"⟩]
  let unit := Selector.all .you .atBase [.ofType .unit]
  let attach := Effect.forEach equipment (.prim (.attach .it unit))
  let detach := Effect.forEach equipment (.prim (.detach .it))
  let repeated := Effect.repeatN (.var copies) (.seqOf [attach, detach])
  let disclose := Effect.lookAtTop 1 (.revealHand .you (.revealDeckTops .you repeated))
  let program := EffectList.cons (.eachPlayer .eachPlayer (.bind copies (.const 2)
    (.seqOf [disclose, attach]))) .nil
  let running := { s with pending := [.run p blade {} program, .priority p] }
  let (finished, events) ← (advance 150 running []).toOption
  let recorded := events.filter (fun
    | .lookedAt .. | .handRevealed .. | .revealed .. | .attached .. => true
    | _ => false)
  let expected := s.pickOrder.flatMap (fun seat =>
    let top := (s.zone (.player seat .mainDeck)).take 1
    let attached := if seat == p then [Event.attached first ally, .attached blade ally]
      else [.attached second opponent]
    top.map (.lookedAt seat) ++ [.handRevealed seat (s.zone (.player seat .hand))] ++
      top.map (.revealed seat) ++ attached ++ attached ++ attached)
  return attachmentRunSupported running && recorded == expected &&
    (finished.obj? blade).any (·.attached == some ally) &&
    (finished.obj? first).any (·.attached == some ally) &&
    (finished.obj? second).any (·.attached == some opponent)

-- A written replacement that recreates its own attachment needs a stronger certificate.
#guard !(CardDB.mk [{
  id := cid "LAB-ATTACH-CYCLE", name := "Attachment cycle fixture", types := [.gear],
  abilities := [.replacement .attach .always (.of [] (.seqOf [
    .prim (.detach .self), .prim (.attach .self (.slot 0))]))]
}]).attachmentWorkSupported

end RiftboundTest
