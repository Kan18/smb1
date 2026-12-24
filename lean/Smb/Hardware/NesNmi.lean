import Smb.Hardware.Ppu.All

/-!
# The NMI fields across a bus cycle, from the contract

`Qv v`: NMIs off in `ctrl`, nothing pending, nothing polled. A dot keeps `ctrl` and the NMI
fields; a cycle that is not a write to PPU register 0 keeps `Qv` (`cyc_Q`); a write to register
0 from `Qv` leaves nothing polled, and anything pending has NMIs on (`cyc_ctrl`). On NES states
with `PpuOk` (`Ppu.Spec`), every read (with its sprite DMA), idle cycle and write to another
address keeps `Q` (`rdS_Q`, `tickS_Q`, `wrS_Q`); `wrS_ctrl` is the write to register 0.
-/
namespace Smb.Hardware.NesNmi
open Smb NES Ppu

theorem dot_nm {v v' : TV} (h : Dot v v') :
    v'.ctrl = v.ctrl ∧ v'.nmiPending = v.nmiPending ∧ v'.nmiLine = v.nmiLine ∧ v'.nmiPolled = v.nmiPolled := by
  unfold Dot at h
  dsimp only at h
  split at h
  · subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · split at h
    · subst h; exact ⟨rfl, rfl, rfl, rfl⟩
    · split at h
      · rcases h with h | h <;> subst h <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · split at h <;> subst h <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A write to PPU register 0 (or a mirror). -/
def CtrlA (a : UInt16) : Prop := 0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0

/-- Not a write to PPU register 0. -/
def NotCtrl : Kind → Prop
  | .write a _ => ¬ CtrlA a
  | _ => True

def Qv (v : TV) : Prop := v.ctrl &&& 0x80 = 0 ∧ v.nmiPending = false ∧ v.nmiPolled = false

def Q (s : NES) : Prop := Qv (tv s)

theorem acc_nm (k : Kind) (v : TV) (hk : NotCtrl k) :
    (acc k v).ctrl = v.ctrl ∧ (acc k v).nmiPending = v.nmiPending ∧ (acc k v).nmiLine = v.nmiLine ∧
    (acc k v).nmiPolled = v.nmiPolled := by
  cases k with
  | read a => simp only [acc]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | write a b =>
    simp only [acc]
    split
    · rename_i h; exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hk
    · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | idle => exact ⟨rfl, rfl, rfl, rfl⟩

theorem cyc_Q {k : Kind} {v v' : TV} (h : CycK k v v') (hk : NotCtrl k) (q : Qv v) : Qv v' := by
  obtain ⟨v1, v2, d1, d2, d3⟩ := h
  have e1 := dot_nm d1
  have ea := acc_nm k v1 hk
  have e2 := dot_nm d2
  have e3 := dot_nm d3
  obtain ⟨q1, q2, q3⟩ := q
  simp only [nmiSample] at e3
  have c2 : v2.ctrl = v.ctrl := by rw [e2.1, ea.1, e1.1]
  have p2 : v2.nmiPending = false := by rw [e2.2.1, ea.2.1, e1.2.1]; exact q2
  refine ⟨?_, ?_, ?_⟩
  · rw [e3.1, c2]; exact q1
  · rw [e3.2.1, p2, c2, q1]; simp
  · rw [e3.2.2.2]; exact p2

theorem cyc_ctrl {a : UInt16} {b : UInt8} {v v' : TV} (h : CycK (.write a b) v v') (q : Qv v) :
    v'.nmiPolled = false ∧ (v'.nmiPending = true → v'.ctrl &&& 0x80 ≠ 0) := by
  obtain ⟨v1, v2, d1, d2, d3⟩ := h
  have e1 := dot_nm d1
  have e2 := dot_nm d2
  have e3 := dot_nm d3
  simp only [nmiSample] at e3
  have pa : (acc (.write a b) v1).nmiPending = v1.nmiPending := by
    simp only [acc]; split
    · rfl
    · split <;> rfl
  have p2 : v2.nmiPending = false := by rw [e2.2.1, pa, e1.2.1]; exact q.2.1
  refine ⟨by rw [e3.2.2.2]; exact p2, fun hp hc => ?_⟩
  rw [e3.2.1, p2, Bool.false_or] at hp
  rw [e3.1] at hc
  simp [hc] at hp

theorem chain_Q {l : List Kind} {v v' : TV} (h : Chain l v v') (hl : ∀ k ∈ l, NotCtrl k) (q : Qv v) : Qv v' := by
  induction h with
  | nil => exact q
  | cons hc _ ih =>
    exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) (cyc_Q hc (hl _ List.mem_cons_self) q)

theorem rdS_Q (s : NES) (a : UInt16) (ok : PpuOk s) (q : Q s) : Q (rdS s a).2 := by
  cases hd : s.dmaPending
  · exact cyc_Q (all_holds.read s a ok hd).2 trivial q
  · obtain ⟨_, l, _, hk, hc⟩ := all_holds.readDma s a ok hd
    refine chain_Q hc (fun k hm => ?_) q
    rcases hk k hm with e | ⟨i, _, e⟩ | ⟨b, e⟩ <;> subst e
    · trivial
    · trivial
    · intro h; have := h.2.2; revert this; decide

theorem tickS_Q (s : NES) (ok : PpuOk s) (q : Q s) : Q (tickS s) := cyc_Q (all_holds.tick s ok).2 trivial q

theorem wrS_Q (s : NES) (a : UInt16) (b : UInt8) (ok : PpuOk s) (hc : ¬ CtrlA a) (q : Q s) :
    Q (wrS s a b) := cyc_Q (all_holds.write s a b ok).2 hc q

theorem wrS_ctrl (s : NES) (a : UInt16) (b : UInt8) (ok : PpuOk s) (q : Q s) :
    (wrS s a b).nmiPolled = false ∧ ((wrS s a b).nmiPending = true → (wrS s a b).ctrl &&& 0x80 ≠ 0) :=
  cyc_ctrl (all_holds.write s a b ok).2 q

end Smb.Hardware.NesNmi
