import Smb.Hardware.CycHyp
import Smb.Hardware.PpuReach

/-!
# `HClock` and `HVblUp`, from the reference step

`KD v0 d v`: after `d` dots from the view `v0` (inside a frame), the frame length is one of
the two, and either the frame has not ended and the position is `v0`'s plus `d` (and `vbl`, if
set, was set at the start or the position passed 342), or it has ended once and the position
is `v0`'s plus `d` minus a frame length. One dot keeps it while `d` is well below a frame; a bus
cycle is three dots (and one `cyc`); a sprite DMA is a chain of cycles. Counting bus cycles on
`Cnt NES` bounds an instruction (with an NMI) at 15 cycles, so at 15 · 515 CPU cycles.
-/
namespace Smb.Hardware.Clock
open Smb Ppu

def KD (v0 : TV) (d : Nat) (v : TV) : Prop :=
  (v.flen = 89341 ∨ v.flen = 89342) ∧
  (v.frameDone = false → v.fpos.toNat = v0.fpos.toNat + d ∧ v.fpos < v.flen ∧
    (v.vbl = true → v0.vbl = true ∨ v0.fpos.toNat < 342)) ∧
  (v.frameDone = true → v.fpos.toNat ≤ d ∧
    ∃ L, 89341 ≤ L ∧ L ≤ 89342 ∧ v.fpos.toNat + L = v0.fpos.toNat + d)

def KC (v0 : TV) (E : Nat) (v : TV) : Prop :=
  v.cyc = v0.cyc + UInt64.ofNat E ∧ KD v0 (3 * E) v

theorem u32 {a b : UInt32} : a = b ↔ a.toNat = b.toNat := UInt32.toNat_inj.symm

theorem dot_cyc {v v' : TV} (h : Dot v v') : v'.cyc = v.cyc := by
  unfold Dot at h; dsimp only at h
  split at h
  · subst h; rfl
  split at h
  · subst h; rfl
  split at h
  · rcases h with h | h <;> subst h <;> rfl
  split at h
  · subst h; rfl
  · subst h; rfl

theorem lt_iff {a b : UInt32} : a < b ↔ a.toNat < b.toNat := UInt32.lt_iff_toNat_lt

/-- A dot that does not end the frame. -/
theorem gen {v0 v v' : TV} {d : Nat} (hk : KD v0 d v) (hfd : v'.frameDone = v.frameDone)
    (hpos : v'.fpos.toNat = v.fpos.toNat + 1) (hfl : v'.flen = 89341 ∨ v'.flen = 89342)
    (hlt : v.frameDone = false → v'.fpos < v'.flen)
    (hv : v.frameDone = false → v'.vbl = true → v.vbl = true ∨ v0.fpos.toNat + d + 1 = 342) :
    KD v0 (d + 1) v' := by
  obtain ⟨_, hn, hy⟩ := hk
  refine ⟨hfl, fun hf => ?_, fun hf => ?_⟩
  · rw [hfd] at hf
    obtain ⟨a, _, c⟩ := hn hf
    refine ⟨by omega, hlt hf, fun hv' => ?_⟩
    rcases hv hf hv' with e | e
    · exact c e
    · exact Or.inr (by omega)
  · rw [hfd] at hf
    obtain ⟨a, L, b, c, e⟩ := hy hf
    exact ⟨by omega, L, b, c, by omega⟩

theorem dot {v0 v v' : TV} {d : Nat} (hk : KD v0 d v) (h : Dot v v') (hd : d + 1 < 89000) :
    KD v0 (d + 1) v' := by
  have hk' := hk
  obtain ⟨hl, hn, hy⟩ := hk
  have fl : v.flen.toNat = 89341 ∨ v.flen.toNat = 89342 := by
    rcases hl with e | e <;> rw [e] <;> decide
  have small : v.fpos.toNat < 89342 := by
    cases hf : v.frameDone
    · have := (hn hf).2.1; rw [lt_iff] at this; omega
    · have := (hy hf).1; omega
  have hp : (v.fpos + 1).toNat = v.fpos.toNat + 1 := by
    rw [UInt32.toNat_add]; simp; omega
  have lt1 : ∀ n : Nat, n < 89341 → v.fpos.toNat + 1 = n → v.fpos + 1 < v.flen := by
    intro n hn1 hn2; rw [lt_iff, hp]; omega
  have fpn : v.frameDone = false → v.fpos.toNat = v0.fpos.toNat + d := fun hf => (hn hf).1
  unfold Dot at h; dsimp only at h
  split at h
  · rename_i h1; subst h
    have h1' : v.fpos.toNat + 1 = 342 := by rw [← hp, h1]; rfl
    exact gen hk' rfl hp hl (fun _ => lt1 342 (by omega) h1') (fun hf _ => Or.inr (by rw [← fpn hf]; omega))
  split at h
  · rename_i _ h1; subst h
    have h1' : v.fpos.toNat + 1 = 7162 := by rw [← hp, h1]; rfl
    exact gen hk' rfl hp hl (fun _ => lt1 7162 (by omega) h1') (fun _ e => by simp at e)
  split at h
  · rename_i _ _ h1
    have h1' : v.fpos.toNat + 1 = 7500 := by rw [← hp, h1]; rfl
    rcases h with h | h <;> subst h
    · exact gen hk' rfl hp (Or.inl rfl) (fun _ => by show v.fpos + 1 < 89341; rw [lt_iff, hp]; show v.fpos.toNat + 1 < 89341; omega) (fun _ e => Or.inl e)
    · exact gen hk' rfl hp (Or.inr rfl) (fun _ => by show v.fpos + 1 < 89342; rw [lt_iff, hp]; show v.fpos.toNat + 1 < 89342; omega) (fun _ e => Or.inl e)
  split at h
  · rename_i _ _ _ h1; subst h
    have h1' : v.fpos.toNat + 1 = v.flen.toNat := by rw [← hp, h1]
    cases hf : v.frameDone
    · refine ⟨Or.inr rfl, fun e => by simp at e, fun _ => ⟨by show 0 ≤ d + 1; omega, v.flen.toNat, by omega, by omega, ?_⟩⟩
      have := fpn hf; show 0 + v.flen.toNat = _; omega
    · have := (hy hf).1; omega
  · rename_i _ _ _ h1; subst h
    have h1' : v.fpos.toNat + 1 ≠ v.flen.toNat := fun e => h1 (u32.mpr (by rw [hp]; exact e))
    refine gen hk' rfl hp hl (fun hf => ?_) (fun _ e => Or.inl e)
    have := (hn hf).2.1; show v.fpos + 1 < v.flen; rw [lt_iff] at this ⊢; rw [hp]; omega

theorem acc_kd {v0 v : TV} {d : Nat} (k : Kind) (h : KD v0 d v) : KD v0 d (acc k v) := by
  obtain ⟨a, b, c⟩ := h
  cases k <;> simp only [acc]
  · split
    · refine ⟨a, fun hf => ⟨(b hf).1, (b hf).2.1, fun e => by simp at e⟩, c⟩
    · exact ⟨a, b, c⟩
  · split
    · exact ⟨a, b, c⟩
    · split
      · exact ⟨a, b, c⟩
      · exact ⟨a, b, c⟩
  · exact ⟨a, b, c⟩

theorem acc_cyc (k : Kind) (v : TV) : (acc k v).cyc = v.cyc := by
  cases k <;> simp only [acc] <;> (try split) <;> (try split) <;> rfl

theorem cyc {v0 v v' : TV} {E : Nat} {k : Kind} (h : KC v0 E v) (hc : CycK k v v') (hE : 3 * E + 3 < 89000) :
    KC v0 (E + 1) v' := by
  obtain ⟨v1, v2, d1, d2, d3⟩ := hc
  obtain ⟨hcy, hk⟩ := h
  have k1 := dot (v := { v with cyc := v.cyc + 1 }) hk d1 (by omega)
  have k2 := dot (acc_kd k k1) d2 (by omega)
  have k3 := dot (v := nmiSample v2) k2 d3 (by omega)
  refine ⟨?_, by rw [show 3 * (E + 1) = 3 * E + 1 + 1 + 1 by omega]; exact k3⟩
  rw [dot_cyc d3, show (nmiSample v2).cyc = v2.cyc from rfl, dot_cyc d2, acc_cyc, dot_cyc d1,
    CycHyp.ofNat_succ]
  show v.cyc + 1 = _; rw [hcy]

theorem chain {v0 v v' : TV} {E : Nat} {l : List Kind} (h : KC v0 E v) (hc : Chain l v v')
    (hE : 3 * (E + l.length) < 89000) : KC v0 (E + l.length) v' := by
  induction hc generalizing E with
  | nil => exact h
  | @cons k l' _ _ _ hk _ ih =>
    simp only [List.length_cons] at hE ⊢
    rw [show E + (l'.length + 1) = (E + 1) + l'.length by omega]
    exact ih (cyc h hk (by omega)) (by omega)

/-! ## Counting on `Cnt NES` -/

def J (v0 : TV) (x : Cnt NES) : Prop :=
  PpuOk x.s ∧ ∃ E, x.n ≤ E ∧ E ≤ 515 * x.n ∧ (x.n ≤ 15 → KC v0 E (tv x.s))

theorem one {v0 : TV} {s s' : NES} {n : Nat} {k : Kind} (ok : PpuOk s') (h : J v0 ⟨s, n⟩) (hc : CycK k (tv s) (tv s')) :
    J v0 ⟨s', n + 1⟩ := by
  obtain ⟨_, E, h1, h2, h3⟩ := h
  refine ⟨ok, E + 1, by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega, fun hn => ?_⟩
  simp only at hn h2
  exact cyc (h3 (by simp only; omega)) hc (by omega)

theorem presJ (v0 : TV) : CycHyp.Pres (J v0) where
  setRegs := by
    rintro ⟨s, n⟩ r ⟨ok, h⟩
    obtain ⟨⟨o1, o2⟩, _⟩ := all_holds.free s r false 0 ok
    exact ⟨o1, by show ∃ E, _ ∧ _ ∧ (_ → KC v0 E (tv (Bus.setRegs s r))); rw [o2]; exact h⟩
  unsupported := by
    rintro ⟨s, n⟩ ⟨ok, h⟩
    obtain ⟨_, ⟨o1, o2⟩, _⟩ := all_holds.free s (Bus.regs s) false 0 ok
    exact ⟨o1, by show ∃ E, _ ∧ _ ∧ (_ → KC v0 E (tv (Bus.unsupported s))); rw [o2]; exact h⟩
  clearNmiPending := by
    rintro ⟨s, n⟩ ⟨ok, h⟩
    obtain ⟨_, _, ⟨o1, o2⟩, _⟩ := all_holds.free s (Bus.regs s) false 0 ok
    exact ⟨o1, by show ∃ E, _ ∧ _ ∧ (_ → KC v0 E (tv (Bus.clearNmiPending s))); rw [o2]; exact h⟩
  setNmiPolled := by
    rintro ⟨s, n⟩ b ⟨ok, h⟩
    obtain ⟨_, _, _, ⟨o1, o2⟩, _⟩ := all_holds.free s (Bus.regs s) b 0 ok
    exact ⟨o1, by show ∃ E, _ ∧ _ ∧ (_ → KC v0 E (tv (Bus.setNmiPolled s b))); rw [o2]; exact h⟩
  write := by
    rintro ⟨s, n⟩ a b h
    have w := all_holds.write s a b h.1
    exact one w.1 h w.2
  idle := by
    rintro ⟨s, n⟩ h
    have w := all_holds.tick s h.1
    exact one w.1 h w.2
  read := by
    rintro ⟨s, n⟩ a h
    show J v0 ⟨(NES.rdS s a).2, n + 1⟩
    cases hd : s.dmaPending
    · have w := all_holds.read s a h.1 hd
      exact one w.1 h w.2
    · obtain ⟨ok', l, hl, _, hc⟩ := all_holds.readDma s a h.1 hd
      obtain ⟨_, E, h1, h2, h3⟩ := h
      have dl : dmaLen s ≤ 514 := by unfold dmaLen; split <;> omega
      refine ⟨ok', E + l.length, by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega, fun hn => ?_⟩
      simp only at hn h2
      obtain ⟨c1, c2⟩ := h3 (by simp only; omega)
      exact chain (v := { tv s with dmaPending := false }) ⟨c1, c2⟩ hc (by omega)

theorem start {s : NES} (ok : PpuOk s) (hf : s.frameDone = false) : J (tv s) ⟨s, 0⟩ := by
  obtain ⟨b1, b2, _⟩ := all_holds.bounds s ok
  refine ⟨ok, 0, Nat.le_refl _, by omega, fun _ => ⟨by simp, b2, fun _ => ⟨by simp, b1, fun e => Or.inl e⟩,
    fun e => ?_⟩⟩
  have : s.frameDone = true := e
  rw [hf] at this; cases this

/-- One instruction (with the NMI, if taken), from a state with the invariant inside a frame. -/
theorem run {s : NES} (ok : PpuOk s) (hf : s.frameDone = false) :
    ∃ E, 2 ≤ E ∧ E ≤ 7725 ∧ KC (tv s) E (tv (CPU.step.run s).2) := by
  let x0 : Cnt NES := ⟨s, 0⟩
  have hJ : J (tv s) (CPU.step.run x0).2 := CycHyp.pres_step (presJ (tv s)) (start ok hf)
  have e2 : (CPU.step.run x0).2.s = (CPU.step.run s).2 := (Hom.step_run Cnt.hom x0).symm
  have c1 := (Cnt.stepQ_cost (σ := NES)).h x0
  have c2 : (TapeSim.stepQ.run x0).2.n ≤ (CPU.step.run x0).2.n ∧
      (CPU.step.run x0).2.n ≤ (TapeSim.stepQ.run x0).2.n + 7 := by
    rw [step_split]
    split
    · have := (Cnt.nmi_cost (σ := NES)).h (TapeSim.stepQ.run x0).2; omega
    · omega
  have hx0 : x0.n = 0 := rfl
  obtain ⟨_, E, h1, h2, h3⟩ := hJ
  refine ⟨E, by omega, by omega, ?_⟩
  rw [← e2]; exact h3 (by omega)

theorem small (E : Nat) (h : E ≤ 7725) (c : UInt64) : (c + UInt64.ofNat E - c).toNat = E := by
  rw [CycHyp.addsub, CycHyp.toNat_ofNat_small]; omega

end Smb.Hardware.Clock

namespace Smb.Hardware
open Ppu Clock

/-- **`HClock`.** -/
theorem hClock : HClock := by
  intro s hR hf
  have ok := PpuReach.reach_ok hR
  obtain ⟨b1, b2, _⟩ := all_holds.bounds s ok
  obtain ⟨E, e1, e2, hcy, _, hn, hy⟩ := run ok hf
  have hD : ((CPU.step.run s).2.cyc - s.cyc).toNat = E := by
    have : (CPU.step.run s).2.cyc = s.cyc + UInt64.ofNat E := hcy
    rw [this]; exact small E e2 _
  simp only [hD]
  have fl : s.flen.toNat = 89341 ∨ s.flen.toNat = 89342 := by rcases b2 with e | e <;> rw [e] <;> decide
  refine ⟨?_, by omega, by omega, by omega, by omega, fun h => (hn h).1, fun h => ?_⟩
  · unfold fp; rw [lt_iff] at b1; exact b1
  · obtain ⟨_, L, a, b, c⟩ := hy h
    exact ⟨L, a, b, c⟩

/-- **`HVblUp`.** -/
theorem hVblUp : HVblUp := by
  intro s hR hf hv hv'
  have ok := PpuReach.reach_ok hR
  obtain ⟨E, _, _, _, _, hn, _⟩ := run ok hf
  cases h : (CPU.step.run s).2.frameDone
  · left
    rcases (hn h).2.2 hv' with e | e
    · have : s.vbl = true := e; rw [hv] at this; cases this
    · exact e
  · right; rfl

end Smb.Hardware
