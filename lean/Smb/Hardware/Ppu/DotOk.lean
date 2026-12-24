import Smb.Hardware.Ppu.Dot

/-!
# `Spec.DotOk`: one dot keeps `PpuOk`, drops no event, and follows `Dot` on the view
-/
namespace Smb.Hardware.Ppu
open Smb NES
set_option maxRecDepth 20000

theorem adv_eq (s : NES) : advancePpu s 1 = ppuEvents.go 64 { s with fpos := s.fpos + 1 } := by
  unfold advancePpu ppuEvents
  dsimp only
  split
  · rfl
  · rename_i h; simp only [ppuEvents.go]; rw [if_neg h]

/-- The frame length is not one of the fixed event positions. -/
theorem Spec.Bounds_aux (s : NES) (h : PpuOk s) :
    s.flen ≠ 342 ∧ s.flen ≠ 21 * 341 + 1 ∧ s.flen ≠ 21 * 341 + 339 := by
  have hk := h.skip; rw [h.flen]; revert hk; generalize s.skipped = k
  bv_decide

theorem mu_le (x : NES) : mu x ≤ 3 := by
  unfold mu; split <;> split <;> split <;> omega

/-- Where the phase events sit relative to the position, from `PpuOk`. -/
theorem ph_at (s : NES) (h : PpuOk s) :
    let p := s.fpos + 1
    s.fpos ≤ 89341 ∧
    (p = 342 → s.evIdx = 0) ∧ (p = 21 * 341 + 1 → s.evIdx = 1) ∧ (p = 21 * 341 + 339 → s.evIdx = 3) ∧
    (p = s.flen → s.evIdx = 7) ∧
    (phPos s s.evIdx = p → s.evIdx = 0 ∨ s.evIdx = 1 ∨ s.evIdx = 3 ∨ s.evIdx = 7 ∨
      (p ≠ 342 ∧ p ≠ 21 * 341 + 1 ∧ p ≠ 21 * 341 + 339 ∧ p ≠ s.flen)) := by
  have hlt := h.lt; have hlo := h.lo; have hk := h.skip; have hfl := h.flen
  have hph : phPos s s.evIdx ≥ s.nextEv := by
    have := (min3 (phPos s s.evIdx) s.hitPos s.overflowPos).1; rw [← h.next] at this; exact this
  dsimp only
  rcases h.idx with e | e | e | e | e | e | e <;> rw [e] at hlo hph <;> simp only [e, phLo, phPos] at hlo hph ⊢
  · refine ⟨?_, fun _ => by simp, ?_, ?_, ?_, fun _ => by simp⟩ <;>
      (revert hlt hlo hph hk hfl; generalize s.fpos = f; generalize s.nextEv = n; generalize s.flen = L;
       generalize s.skipped = k; bv_decide)
  · refine ⟨?_, ?_, fun _ => by simp, ?_, ?_, fun _ => by simp⟩ <;>
      (revert hlt hlo hph hk hfl; generalize s.fpos = f; generalize s.nextEv = n; generalize s.flen = L;
       generalize s.skipped = k; bv_decide)
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun hp => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩ <;>
      (try revert hp) <;>
      (revert hlt hlo hph hk hfl; generalize s.fpos = f; generalize s.nextEv = n; generalize s.flen = L;
       generalize s.skipped = k; bv_decide)
  · refine ⟨?_, ?_, ?_, fun _ => by simp, ?_, fun _ => by simp⟩ <;>
      (revert hlt hlo hph hk hfl; generalize s.fpos = f; generalize s.nextEv = n; generalize s.flen = L;
       generalize s.skipped = k; bv_decide)
  · have hl := h.lineL (Or.inl e)
    simp only [line0] at hlo hph ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, fun hp => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩ <;>
      (try revert hp) <;>
      (revert hlt hlo hph hk hfl hl; split <;>
       (rename_i h0; revert h0; generalize s.fpos = f; generalize s.nextEv = n; generalize s.flen = L;
        generalize s.skipped = k; generalize s.line = l; bv_decide))
  · have hl := h.lineL (Or.inr e)
    simp only [line0] at hlo hph ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, fun hp => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩ <;>
      (try revert hp) <;>
      (revert hlt hlo hph hk hfl hl; generalize s.fpos = f; generalize s.nextEv = n; generalize s.flen = L;
        generalize s.skipped = k; generalize s.line = l; bv_decide)
  · simp only [line0] at hlo hph ⊢
    refine ⟨?_, ?_, ?_, ?_, fun _ => by simp, fun _ => by simp⟩ <;>
      (revert hlt hlo hph hk hfl; generalize s.fpos = f; generalize s.nextEv = n; generalize s.flen = L;
        generalize s.skipped = k; bv_decide)

theorem w_of_ok (s : NES) (h : PpuOk s) : W { s with fpos := s.fpos + 1 } := by
  have hf := (ph_at s h).1
  have hlt := h.lt
  exact
    { idx := h.idx, skip := h.skip, flen := h.flen, skip0 := h.skip0, line240 := h.line240,
      line0 := h.line0, lineL := h.lineL,
      lo := (by have := h.lo; show phLo s s.evIdx ≤ s.fpos + 1
                revert this hf; generalize phLo s s.evIdx = q; generalize s.fpos = f; bv_decide),
      vbl := h.vbl, next := h.next,
      le := (by show s.fpos + 1 ≤ s.nextEv
                revert hlt hf; generalize s.nextEv = q; generalize s.fpos = f; bv_decide),
      hle := (by show s.fpos + 1 ≤ s.hitPos; have := h.hit
                 revert this hf; generalize s.hitPos = q; generalize s.fpos = f; bv_decide),
      ole := (by show s.fpos + 1 ≤ s.overflowPos; have := h.ovf
                 revert this hf; generalize s.overflowPos = q; generalize s.fpos = f; bv_decide),
      supp := fun hs => Or.inr ⟨by show s.fpos + 1 = 342; rw [h.supp hs]; decide,
                                (ph_at s h).2.1 (by rw [h.supp hs]; decide)⟩ }

@[simp] theorem tv_fpos (s : NES) : (tv s).fpos = s.fpos := rfl
@[simp] theorem tv_flen (s : NES) : (tv s).flen = s.flen := rfl

theorem dotOk_holds : Spec.DotOk := by
  intro s h
  have hw := w_of_ok s h
  have hm := mu_le { s with fpos := s.fpos + 1 }
  obtain ⟨n, hn, ed, ok, dr⟩ := loop 64 _ hw (by omega)
  rw [adv_eq]
  refine ⟨⟨n, by omega, ed⟩, ok, ?_⟩
  obtain ⟨_, h0, h1, h3, h7, hph⟩ := ph_at s h
  unfold Dot
  dsimp only
  generalize ppuEvents.go 64 { s with fpos := s.fpos + 1 } = r at dr
  have p0 : phPos s 0 = 342 := rfl
  have p1 : phPos s 1 = 21 * 341 + 1 := rfl
  have p3 : phPos s 3 = 21 * 341 + 339 := rfl
  have p7 : phPos s 7 = s.flen := rfl
  rcases dr with ⟨d1, d2⟩ | ⟨d1, d2⟩
  · have d2' : phPos s s.evIdx ≠ s.fpos + 1 := d2
    have n0 : (tv s).fpos + 1 ≠ 342 := fun e => d2' (by rw [h0 e, p0]; exact e.symm)
    have n1 : (tv s).fpos + 1 ≠ 21 * 341 + 1 := fun e => d2' (by rw [h1 e, p1]; exact e.symm)
    have n3 : (tv s).fpos + 1 ≠ 21 * 341 + 339 := fun e => d2' (by rw [h3 e, p3]; exact e.symm)
    have n7 : (tv s).fpos + 1 ≠ (tv s).flen := fun e => d2' (by rw [h7 e, p7]; exact e.symm)
    rw [if_neg n0, if_neg n1, if_neg n3, if_neg n7, d1]; rfl
  · have d1' : phPos s s.evIdx = s.fpos + 1 := d1
    have d2' : PhR s.evIdx (tv { s with fpos := s.fpos + 1 }) (tv r) := d2
    rcases hph d1' with e | e | e | e | ⟨n0, n1, n3, n7⟩
    · rw [e, p0] at d1'
      have q : (tv s).fpos + 1 = 342 := d1'.symm
      rw [if_pos q]
      simp only [PhR, e, if_true] at d2'
      rw [d2']; rfl
    · rw [e, p1] at d1'
      have q : (tv s).fpos + 1 = 21 * 341 + 1 := d1'.symm
      rw [if_neg (by rw [q]; decide), if_pos q]
      simp only [PhR, e] at d2'
      rw [d2']; rfl
    · rw [e, p3] at d1'
      have q : (tv s).fpos + 1 = 21 * 341 + 339 := d1'.symm
      rw [if_neg (by rw [q]; decide), if_neg (by rw [q]; decide), if_pos q]
      simp only [PhR, e] at d2'
      rcases d2' with d | d <;> rw [d]
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [e, p7] at d1'
      have q : (tv s).fpos + 1 = (tv s).flen := d1'.symm
      have hfl := Spec.Bounds_aux s h
      rw [if_neg (by rw [q]; exact hfl.1), if_neg (by rw [q]; exact hfl.2.1),
        if_neg (by rw [q]; exact hfl.2.2), if_pos q]
      simp only [PhR, e] at d2'
      rw [d2']
      have q' : s.fpos + 1 - s.flen = 0 := by rw [← d1']; simp
      simp only [tv, TV.mk.injEq, q', and_self]
    · have e0 : s.evIdx ≠ 0 := fun e => n0 (by rw [← d1', e, p0])
      have e1 : s.evIdx ≠ 1 := fun e => n1 (by rw [← d1', e, p1])
      have e3 : s.evIdx ≠ 3 := fun e => n3 (by rw [← d1', e, p3])
      have e7 : s.evIdx ≠ 7 := fun e => n7 (by rw [← d1', e, p7])
      have m0 : (tv s).fpos + 1 ≠ 342 := n0
      have m1 : (tv s).fpos + 1 ≠ 21 * 341 + 1 := n1
      have m3 : (tv s).fpos + 1 ≠ 21 * 341 + 339 := n3
      have m7 : (tv s).fpos + 1 ≠ (tv s).flen := n7
      rw [if_neg m0, if_neg m1, if_neg m3, if_neg m7]
      simp only [PhR, e0, e1, e3, e7, if_false] at d2'
      rw [d2']; rfl

end Smb.Hardware.Ppu
