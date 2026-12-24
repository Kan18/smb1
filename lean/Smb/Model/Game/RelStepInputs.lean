import Smb.Model.Game.RelStep
import Smb.Model.Game.ExtTimers

/-! # Covering the hidden RAM inputs of the head-hit updater -/
namespace Smb.Model.Game
open Smb.Plan Smb.Model.Play Smb.Sim Smb.Exec.Play

private def scanCells : List UInt16 := (List.range 0x1A0).map fun k => 0x500 + k.toUInt16

private theorem hitInputs_scan (r : Ram) (s c : Bool) {a : UInt16} (ha : a ∈ scanCells) :
    hitInputs r s c a = r a := by
  have clean : ∀ i ∈ scanCells, i ≠ 0x3EE ∧ i ≠ 0x6BC ∧ i ≠ 0x79D := by decide +kernel
  obtain ⟨x,y,z⟩ := clean a ha
  simp [hitInputs, Ram.set,x,y,z]

private theorem find_congr_on {α} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons,h a (by simp),ih (fun i hi => h i (by simp [hi]))]

/-- Pick the slot parity and coin-brick condition actually observed by the ROM.
The original BGC result and every scanned metatile survive the substitution. -/
theorem ctrlE_choice (f : Ram → Ram) (e : Ext) (r : Ram) :
    ∃ choice ∈ hitChoices,
      ctrlE (fun _ => f r) e (hitInputs r choice.1 choice.2) = ctrlE f e r := by
  let s := r 0x3EE &&& 1 != 0
  let b := r 0x6BC == 0 || r 0x79D != 0
  refine ⟨(s,b), by cases s <;> cases b <;> decide, ?_⟩
  have scan : hitCell (fun _ => f r) (hitInputs r s b) = hitCell f r := by
    unfold hitCell
    apply find_congr_on _ _ _
    intro i hi
    rw [hitInputs_scan r s b hi]
  have slot : (hitInputs r s b 0x3EE &&& 1 == 0) = (r 0x3EE &&& 1 == 0) := by
    by_cases h : r 0x3EE &&& 1 = 0 <;> simp [hitInputs,Ram.set,s,h]
  have coin : (hitInputs r s b 0x6BC == 0 || hitInputs r s b 0x79D != 0) = b := by
    cases b <;> simp [hitInputs,Ram.set]
  have mt (m : UInt8) : bumpMetatile (hitInputs r s b) m = bumpMetatile r m := by
    simp only [bumpMetatile,coin]
    rfl
  have pu (k : Nat) : spawnPU (hitInputs r s b) k = spawnPU r k := rfl
  change ctrlE _ e (hitInputs r s b) = _
  simp only [ctrlE,scan]
  cases hc : hitCell f r with
  | none => rfl
  | some i =>
    unfold hitCell at hc
    have hi := hitInputs_scan r s b (a := i) (List.mem_of_find?_eq_some (p := fun a => r a != 0x23 && f r a == 0x23) hc)
    simp only [hi,slot,mt,pu]
    rfl

/-- At a task-3 collision site, agreement on the canonical input and on
the block buffer after BGC is sufficient for the game updater to cover the
ROM updater, even when the slot and coin-timer bytes of the two inputs differ. -/
theorem ctrlE_canonical_choice (w : WideRows) (e : Ext) {r t : Ram}
    (mode : r 0x770 = 1) (task : r 0x772 = 3) (eq : canon r = canon t)
    (post : AgreeM (w.rom.d.full.bgc r) (w.rom.d.full.bgc t)) :
    ∃ choice ∈ hitChoices, (w.gameFns choice.1 choice.2).ctrlE e t = w.handler.ctrlE e r := by
  obtain ⟨⟨s,b⟩,member,cover⟩ := ctrlE_choice w.rom.d.full.bgc e r
  refine ⟨(s,b),member,Eq.trans ?_ cover⟩
  let f := w.rom.d.full.bgc
  change ctrlE (fun _ => f t) e (hitInputs t s b) = ctrlE (fun _ => f r) e (hitInputs r s b)
  have buf : ∀ a ∈ scanCells, Sim.Mcell a = true ∧ ¬ (0x300 ≤ a ∧ a < 0x400) ∧
      a ≠ 0xD4 ∧ a ≠ 0x41C ∧ joyCell a = false := by decide +kernel
  have pre (a : UInt16) (ha : a ∈ scanCells) : hitInputs t s b a = hitInputs r s b a := by
    rw [hitInputs_scan t s b ha,hitInputs_scan r s b ha]
    obtain ⟨hm,hv,hy,hs,hj⟩ := buf a ha
    exact ((canon_eq_iff.mp eq) _ (by simp [track,mode,task,hm,hj,hv,hy,hs])).symm
  have scan : hitCell (fun _ => f t) (hitInputs t s b) = hitCell (fun _ => f r) (hitInputs r s b) := by
    unfold hitCell
    apply find_congr_on _ _ _
    intro i hi
    have out : f t i = f r i := (post i (buf i hi).1).symm
    simp only [pre i hi,out]
  have same (a : UInt16) (ha : a ∈ ([0x754,0x756,0x6D,0x86,0x714,0xCE] : List UInt16)) :
      hitInputs t s b a = hitInputs r s b a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply Eq.symm <;> apply canon_eq_iff.mp eq <;> simp [track,mode,task] <;> decide
  have mt (v : UInt8) : bumpMetatile (hitInputs t s b) v = bumpMetatile (hitInputs r s b) v := by
    simp only [bumpMetatile,same 0x754 (by decide)]
    rfl
  have pu (k : Nat) : spawnPU (hitInputs t s b) k = spawnPU (hitInputs r s b) k := by
    simp only [spawnPU,same 0x756 (by decide),same 0x6D (by decide),same 0x86 (by decide),
      same 0x714 (by decide),same 0x754 (by decide),same 0xCE (by decide)]
  simp only [ctrlE,scan]
  cases hc : hitCell (fun _ => f r) (hitInputs r s b) with
  | none => rfl
  | some i =>
    unfold hitCell at hc
    have hi : i ∈ scanCells := List.mem_of_find?_eq_some hc
    simp only [pre i hi,mt,pu,same 0x754 (by decide)]
    rfl

/-- A zero-filled coin-brick control retains $58. Setting the untracked
control byte to one makes the same head hit schedule $C4. -/
theorem coinBrick_counterexample :
    let r : Ram := fun a => if a = 0x770 then 1 else if a = 0x772 then 3 else 0
    let t := r.set 0x6BC 1
    canon r = canon t ∧ bumpMetatile r 0x58 = 0x58 ∧ bumpMetatile t 0x58 = 0xC4 := by
  intro r t
  refine ⟨canon_of_agreeM ?_, by decide +revert, by decide +revert⟩
  intro i hi
  have ne : i ≠ 0x6BC := by rintro rfl; exact absurd hi (by decide)
  simp [t,Ram.set,ne]

private theorem track_flag_substep (r : Ram) : track r 0x41C = false := by
  by_cases m : r 0x770 = 1 <;> by_cases k : r 0x772 = 0 <;> simp [track,m,k] <;> decide

/-- On a live slide, the deterministic ROM flag row may inspect any of the
256 substep bytes. The two game flag outcomes cover its canonical result. -/
theorem flag_slide_choice (w : WideRows) (r : Ram) (e : Ext)
    (sl : flagSliding r = true) (hd : flagDone r = false) (s b : Bool) :
    ∃ o ∈ (w.gameFns s b).flag e r, canon o.1 = canon (w.handler.full.d.flag r) ∧ o.2 = e := by
  have sh : flagHere r = true := by
    simp only [flagSliding,Bool.and_eq_true] at sl
    exact sl.1.1
  have same (v : UInt8) : flagHere (r.set 0x41C v) = true ∧
      flagSliding (r.set 0x41C v) = true ∧ flagDone (r.set 0x41C v) = false := ⟨sh,sl,hd⟩
  have fn (x : Ram) (h : flagHere x = true) (l : flagSliding x = true) (d : flagDone x = false) :
      w.handler.full.d.flag x = flagStep (setR x 8 5) := by
    change (if flagHere x = true then (if (flagSliding x && flagDone x && !flagOk x) = true
      then w.rom.d.flag x else flagApply x) else x) = _
    simp [flagApply,h,l,d]
  let v : UInt8 := if r 0x41C = 0 then 0 else 1
  refine ⟨(w.handler.full.d.flag (r.set 0x41C v), e), ?_, ?_, rfl⟩
  · change _ ∈ [(_,e),(_,e)]
    by_cases z : r 0x41C = 0 <;> simp [v,z]
  · rw [fn _ (same v).1 (same v).2.1 (same v).2.2, fn _ sh sl hd]
    apply canon_congr
    intro a ha
    have ne : a ≠ 0x41C := by rintro rfl; rw [track_flag_substep] at ha; contradiction
    change flagStep (setR (r.set 0x41C v) 8 5) a = flagStep (setR r 8 5) a
    unfold flagStep
    have sub : (setR (r.set 0x41C v) 8 5 0x41C ≠ 0) ↔ setR r 8 5 0x41C ≠ 0 := by
      change (v ≠ 0 ↔ r 0x41C ≠ 0)
      by_cases z : r 0x41C = 0 <;> simp [v,z]
    have unchanged : setR (r.set 0x41C v) 8 5 a = setR r 8 5 a := by
      simp only [setR,Ram.set,ne,ite_false]
    simp only [ne,ite_false,sub,unchanged]
    rfl

/-- A live star flag in task 4 has an interval timer of two. The unpaused
long timer loop changes it to one, requiring the extension update before
the engine runs. This is a local counterexample under ExtRel alone. -/
theorem timer_extension_counterexample :
    ∃ (r : Ram) (e : Ext), ExtRel r e ∧ ¬ ExtRel (timersApply r) e ∧
      ExtRel (timersApply r) (timersE e r) := by
  let r : Ram := fun a =>
    if a = 0x770 || a = 0x0F then 1 else if a = 0x772 then 3 else
    if a = 0x16 then 0x31 else if a = 0x746 then 4 else if a = 0x796 then 2 else 0
  let e : Ext := { starFlag := some (0,0,2) }
  have before : ExtRel r e := by dsimp only [r,e]; decide
  refine ⟨r,e,before,?_,extRel_timers before⟩
  dsimp only [r,e]
  decide

#print axioms timer_extension_counterexample
#print axioms flag_slide_choice
#print axioms ctrlE_canonical_choice
#print axioms ctrlE_choice
#print axioms coinBrick_counterexample
end Smb.Model.Game
