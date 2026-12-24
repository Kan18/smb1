import Smb.Boot.Taint
import Smb.Boot.WatchRun

/-!
# The boot theorem: `BootSpec`

Part 1 (runs of at most 32 frames) is `Taint.startup32` with
`cpuFault` from `WatchSim.cpuFault_of_unmodelled`.

Part 2 (the first handler entry of frame 32) runs the same tainted machine on from the frame-32
states `Taint.bootLs.getD 25 []`, one instruction at a time, until the handler is entered
(`entryRun`), and checks the entry state of each representative (`entryOkT`) by `native_decide`.
`entryRun_sound` carries this to every concrete state the representatives stand for.
-/
namespace Smb.Boot
open Smb Smb.Goal Smb.Plan Smb.Routine.TaintNes Smb.Boot.Taint

/-- Step the tainted machine from `t` until the handler entry, one exact instruction at a time.
Every state on the way must be inside the frame, in the model and outside play mode. Returns
the number of instructions and the entry state. -/
def entryRun : Nat → TN → Option (Nat × TN)
  | 0, _ => none
  | k + 1, t =>
    if t.n.frameDone || t.n.unmodelled || !cellIs t 0x770 0 then none
    else if t.n.pc == entryPC then some (0, t)
    else match absStep t with
      | some [t'] => (entryRun k t').map fun r => (r.1 + 1, r.2)
      | _ => none

theorem agree_pc {t : TN} {c : NES} (h : Agree t c) : c.pc = t.n.pc := by rw [← h.gr]

theorem agree_regs {t : TN} {c : NES} (h : Agree t c) : Bus.regs c = Bus.regs t.n := by
  rw [← h.gr]; rfl

theorem agree_ctrl {t : TN} {c : NES} (h : Agree t c) : c.ctrl = t.n.ctrl := by rw [← h.gr]

theorem agree_prg {t : TN} {c : NES} (h : Agree t c) : c.prg = t.n.prg := by rw [← h.gr]

/-- What `entryRun` gives for every state the start stands for. -/
theorem entryRun_sound : ∀ (k : Nat) (t : TN) (c : NES) (n : Nat) (u : TN), Agree t c →
    entryRun k t = some (n, u) →
    (∀ j, j ≤ n → (stepN j c).frameDone = false ∧ (stepN j c).unmodelled = false ∧
      (stepN j c).ram.get! 0x770 = 0) ∧
    (∀ j, j < n → (stepN j c).pc ≠ entryPC) ∧ (stepN n c).pc = entryPC ∧ Agree u (stepN n c) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k ih =>
    intro t c n u hat h
    simp only [entryRun] at h
    split at h
    · cases h
    · rename_i hg
      simp only [Bool.or_eq_true, Bool.not_eq_true, not_or] at hg
      obtain ⟨⟨hd, hu⟩, hc⟩ := hg
      have hd' : c.frameDone = false := by rw [frameDone_eq hat]; simpa using hd
      have hu' : c.unmodelled = false := by rw [agree_unmodelled hat]; simpa using hu
      have h7 : c.ram.get! 0x770 = 0 := agree_cell hat (by decide) (by simpa using hc)
      split at h
      · rename_i hp
        cases h
        refine ⟨fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, hat⟩
        · have : j = 0 := by omega
          subst this; exact ⟨hd', hu', h7⟩
        · show c.pc = entryPC; rw [agree_pc hat]; simpa using hp
      · rename_i hp
        split at h
        · rename_i t' hs
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨n', u'⟩, hr, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨t'', ht'', hat'⟩ := absStep_sound hat hs
          rw [List.mem_singleton] at ht''
          subst ht''
          obtain ⟨a1, a2, a3, a4⟩ := ih _ _ _ _ hat' hr
          refine ⟨fun j hj => ?_, fun j hj => ?_, a3, a4⟩
          · cases j with
            | zero => exact ⟨hd', hu', h7⟩
            | succ j => exact a1 j (by omega)
          · cases j with
            | zero => show c.pc ≠ entryPC; rw [agree_pc hat]; simpa using hp
            | succ j => exact a2 j (by omega)
        · cases h

/-- The entry state of a representative meets `Start`, on every cell it fixes. -/
def entryOkT (u : TN) : Bool :=
  !u.n.unmodelled && Bus.regs u.n == entryRegs && u.n.ctrl == entryCtrl &&
  (List.range 0x8000).all (fun i => u.n.prg.get! i == prg.get! i) &&
  (List.range 0x800).all (fun i => freeCells.contains i.toUInt16 || cellIs u i (entryRam i.toUInt16))

def entryOk (t : TN) : Bool :=
  match entryRun 41 (prepT t) with
  | some (n, u) => decide (n ≤ 40) && entryOkT u
  | none => false

theorem entry_check : (bootLs.getD 25 []).all entryOk = true := by native_decide

theorem start_of_agree {u : TN} {c : NES} (h : Agree u c) (ok : entryOkT u = true) :
    Start (Replay.coreOf c) := by
  simp only [entryOkT, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨_, hr⟩, hc⟩, hp⟩, hm⟩ := ok
  refine ⟨?_, ?_, rfl, fun a ha => ?_, fun a ha hf => ?_⟩
  · show Bus.regs c = entryRegs; rw [agree_regs h, hr]
  · show c.ctrl = entryCtrl; rw [agree_ctrl h, hc]
  · show c.prg.get! a.toNat = prg.get! a.toNat
    rw [agree_prg h]
    have := List.all_eq_true.mp hp a.toNat (List.mem_range.mpr (UInt16.lt_iff_toNat_lt.mp ha))
    simpa using this
  · have hlt : a.toNat < 0x800 := UInt16.lt_iff_toNat_lt.mp ha
    have := List.all_eq_true.mp hm a.toNat (List.mem_range.mpr hlt)
    simp only [UInt16.ofNat_toNat, Bool.or_eq_true] at this
    rcases this with h' | h'
    · exact absurd (List.elem_iff.mp h') hf
    · exact agree_cell h hlt h'

/-- The frame setup on a representative stands for the frame setup on the concrete state. -/
theorem agree_prep {t : TN} {c : NES} (hat : Agree t c) (b : UInt8) :
    Agree (prepT t) (startFrame b c) := by
  refine ⟨?_, hat.nsize, hat.csize, hat.tsize, hat.ram, fun h => nomatch h⟩
  show graft { t.n with pad1 := 0, polls := 0, frameDone := false }
    { c with pad0 := b, pad1 := 0, polls := 0, frameDone := false } =
    { c with pad0 := b, pad1 := 0, polls := 0, frameDone := false }
  conv => rhs; rw [← hat.gr]

/-- **The boot theorem.** -/
theorem boot : BootSpec := by
  refine ⟨fun inputs hl => ?_, fun pre hl b => ?_⟩
  · obtain ⟨hu, h0, _⟩ := startup32 inputs hl
    refine ⟨?_, hu, WatchSim.cpuFault_of_unmodelled inputs hu⟩
    unfold left inGame
    rw [h0]; rfl
  · have hsplit : pre = pre.take 7 ++ pre.drop 7 := (List.take_append_drop 7 pre).symm
    have hl7 : (pre.take 7).length = 7 := by simp; omega
    have hd : (pre.drop 7).length = 25 := by simp; omega
    obtain ⟨t, ht, hat⟩ := boot_agree _ hl7 25 _ hd (by omega) (by omega)
    rw [← hsplit] at hat
    have ok := List.all_eq_true.mp entry_check t ht
    unfold entryOk at ok
    split at ok
    · rename_i n u hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨a1, a2, a3, a4⟩ := entryRun_sound 41 _ _ n u (agree_prep hat b) hr
      exact ⟨n, ok.1, a1, a2, a3, start_of_agree a4 ok.2⟩
    · cases ok

end Smb.Boot
