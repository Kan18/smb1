import Smb.Hardware.Ppu.Event

/-!
# One PPU dot: at most three events, none dropped (`Spec.DotOk`)
-/
namespace Smb.Hardware.Ppu
open Smb NES
set_option maxRecDepth 20000

theorem beq32 {a b : UInt32} (h : (a == b) = true) : a = b := by simpa using h

theorem due_eq (x : NES) (hw : W x) (hd : x.nextEv ≤ x.fpos) : x.nextEv = x.fpos := by
  have := hw.le; revert hd this; generalize x.nextEv = n; generalize x.fpos = f; bv_decide

theorem fpos_le_ph (x : NES) (hw : W x) : x.fpos ≤ phPos x x.evIdx := by
  have h1 := hw.le; have h2 := hw.next
  have := (min3 (phPos x x.evIdx) x.hitPos x.overflowPos).1
  rw [← h2] at this
  revert h1 this; generalize x.fpos = f; generalize x.nextEv = n; generalize phPos x x.evIdx = q
  bv_decide

theorem none_ne (x : NES) (hw : W x) : NONE ≠ x.fpos := by
  have := fpos_le x hw; unfold NONE; intro e; rw [← e] at this; exact absurd this (by decide)

/-- A sprite event: the view and the phase are untouched. -/
def Keeps (x y : NES) : Prop :=
  tv y = tv x ∧ y.evIdx = x.evIdx ∧ phPos y y.evIdx = phPos x x.evIdx ∧ y.fpos = x.fpos

theorem step_hit (x : NES) (hw : W x) (hd : x.nextEv ≤ x.fpos) (hh : (x.hitPos == x.nextEv) = true) :
    W (handleEv x) ∧ mu (handleEv x) < mu x ∧ Keeps x (handleEv x) := by
  have hn := due_eq x hw hd
  have hp := fpos_le_ph x hw
  have hne := none_ne x hw
  have a : x.hitPos = x.fpos := (beq32 hh).trans hn
  have hpre : Pre { x with spr0 := true, hitPos := NONE } := hw.toPre.congr rfl rfl rfl rfl rfl rfl
  have hu : handleEv x = sched { x with spr0 := true, hitPos := NONE } := by
    unfold handleEv; rw [if_pos hh]
  rw [hu, sched_of _ hpre]
  refine ⟨{ toPre := hpre.congr rfl rfl rfl rfl rfl rfl, next := rfl, le := ?_, hle := ?_,
              ole := hw.ole, supp := hw.supp }, ?_, rfl, rfl, rfl, rfl⟩
  · show x.fpos ≤ min (phPos x x.evIdx) (min NONE x.overflowPos)
    have := hw.ole
    revert hp this; unfold NONE; generalize x.fpos = f; generalize phPos x x.evIdx = q
    generalize x.overflowPos = o; bv_decide
  · show x.fpos ≤ NONE
    unfold NONE; generalize x.fpos = f; bv_decide
  · have hm : ∀ y : NES, y.hitPos = NONE → y.overflowPos = x.overflowPos → y.fpos = x.fpos →
        phPos y y.evIdx = phPos x x.evIdx → mu y < mu x := by
      intro y e1 e2 e3 e4; simp only [mu, e1, e2, e3, e4, a, hne, if_true, if_false]; omega
    exact hm _ rfl rfl rfl (phPos_congr rfl rfl rfl rfl)

theorem step_ovf (x : NES) (hw : W x) (hd : x.nextEv ≤ x.fpos) (hh : ¬ (x.hitPos == x.nextEv) = true)
    (ho : (x.overflowPos == x.nextEv) = true) :
    W (handleEv x) ∧ mu (handleEv x) < mu x ∧ Keeps x (handleEv x) := by
  have hn := due_eq x hw hd
  have hp := fpos_le_ph x hw
  have hne := none_ne x hw
  have a : x.overflowPos = x.fpos := (beq32 ho).trans hn
  have hpre : Pre { x with ovf := true, overflowPos := NONE } := hw.toPre.congr rfl rfl rfl rfl rfl rfl
  have hu : handleEv x = sched { x with ovf := true, overflowPos := NONE } := by
    unfold handleEv; rw [if_neg hh, if_pos ho]
  rw [hu, sched_of _ hpre]
  refine ⟨{ toPre := hpre.congr rfl rfl rfl rfl rfl rfl, next := rfl, le := ?_, hle := hw.hle,
              ole := ?_, supp := hw.supp }, ?_, rfl, rfl, rfl, rfl⟩
  · show x.fpos ≤ min (phPos x x.evIdx) (min x.hitPos NONE)
    have := hw.hle
    revert hp this; unfold NONE; generalize x.fpos = f; generalize phPos x x.evIdx = q
    generalize x.hitPos = o; bv_decide
  · show x.fpos ≤ NONE
    unfold NONE; generalize x.fpos = f; bv_decide
  · have hm : ∀ y : NES, y.hitPos = x.hitPos → y.overflowPos = NONE → y.fpos = x.fpos →
        phPos y y.evIdx = phPos x x.evIdx → mu y < mu x := by
      intro y e1 e2 e3 e4; simp only [mu, e1, e2, e3, e4, a, hne, if_true, if_false]; omega
    exact hm _ rfl rfl rfl (phPos_congr rfl rfl rfl rfl)

theorem step_phase (x : NES) (hw : W x) (hd : x.nextEv ≤ x.fpos) (hh : ¬ (x.hitPos == x.nextEv) = true)
    (ho : ¬ (x.overflowPos == x.nextEv) = true) :
    W (handleEv x) ∧ mu (handleEv x) < mu x ∧
      (phPos x x.evIdx = x.fpos ∧ PhR x.evIdx (tv x) (tv (handleEv x)) ∧ mu (handleEv x) = 0) := by
  have hn := due_eq x hw hd
  have n1 : x.hitPos ≠ x.nextEv := fun e => hh (by simp [e])
  have n2 : x.overflowPos ≠ x.nextEv := fun e => ho (by simp [e])
  have hph : x.nextEv = phPos x x.evIdx := by
    rcases (min3 (phPos x x.evIdx) x.hitPos x.overflowPos).2.2.2 with e | e | e
    · rw [hw.next, e]
    · rw [← hw.next] at e; exact absurd e.symm n1
    · rw [← hw.next] at e; exact absurd e.symm n2
  have hit : x.fpos < x.hitPos := by
    have := hw.hle; rw [hn] at n1; revert this n1; generalize x.fpos = f; generalize x.hitPos = q; bv_decide
  have ovf : x.fpos < x.overflowPos := by
    have := hw.ole; rw [hn] at n2; revert this n2; generalize x.fpos = f; generalize x.overflowPos = q; bv_decide
  have pa : PhaseAt x := ⟨hw, by rw [← hph, hn], hit, ovf, hh, ho⟩
  have hpos : phPos x x.evIdx = x.fpos := pa.pos.symm
  have r : W (handleEv x) ∧ mu (handleEv x) = 0 ∧ PhR x.evIdx (tv x) (tv (handleEv x)) := by
    rcases hw.idx with e | e | e | e | e | e | e
    · exact phase0 x pa e
    · exact phase1 x pa e
    · exact phase2 x pa e
    · exact phase3 x pa e
    · exact phase4 x pa e
    · exact phase6 x pa e
    · exact phase7 x pa e
  have hm : 0 < mu x := by simp only [mu, hpos, if_true]; omega
  exact ⟨r.1, by rw [r.2.1]; exact hm, hpos, r.2.2, r.2.1⟩

/-- `W` with nothing due is `PpuOk`. -/
theorem ok_of_w (x : NES) (hw : W x) (hd : ¬ x.nextEv ≤ x.fpos) : PpuOk x := by
  have hlt : x.fpos < x.nextEv := by revert hd; generalize x.fpos = f; generalize x.nextEv = n; bv_decide
  have m := min3 (phPos x x.evIdx) x.hitPos x.overflowPos
  rw [← hw.next] at m
  exact
    { idx := hw.idx, skip := hw.skip, flen := hw.flen, skip0 := hw.skip0, next := hw.next, lt := hlt,
      hit := (by have := m.2.1; revert hlt this; generalize x.fpos = f; generalize x.nextEv = n; generalize x.hitPos = q; bv_decide),
      ovf := (by have := m.2.2.1; revert hlt this; generalize x.fpos = f; generalize x.nextEv = n; generalize x.overflowPos = q; bv_decide),
      line240 := hw.line240, line0 := hw.line0, lineL := hw.lineL, lo := hw.lo, vbl := hw.vbl,
      supp := fun hs => by
        rcases hw.supp hs with e | ⟨e1, e2⟩
        · exact e
        · exfalso; apply hd
          have := m.1; rw [e2] at this; simp only [phPos] at this; rw [e1]; exact this }

/-- `mu = 0` is "nothing due" under `W`. -/
theorem due_mu (x : NES) (hw : W x) (hd : x.nextEv ≤ x.fpos) : 0 < mu x := by
  have hn := due_eq x hw hd
  rcases (min3 (phPos x x.evIdx) x.hitPos x.overflowPos).2.2.2 with e | e | e <;> rw [← hw.next, hn] at e
  · simp only [mu, ← e, if_true]; omega
  · simp only [mu, ← e, if_true]; omega
  · simp only [mu, ← e, if_true]; omega

/-- What the events at one position did to the view. -/
def DotR (x r : NES) : Prop :=
  (tv r = tv x ∧ phPos x x.evIdx ≠ x.fpos) ∨ (phPos x x.evIdx = x.fpos ∧ PhR x.evIdx (tv x) (tv r))

theorem loop (k : Nat) : ∀ x : NES, W x → mu x < k →
    ∃ n ≤ mu x, Spec.EvDone n x (ppuEvents.go k x) ∧ PpuOk (ppuEvents.go k x) ∧ DotR x (ppuEvents.go k x) := by
  induction k with
  | zero => intro x _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hw hk
    simp only [ppuEvents.go]
    split
    · rename_i hd
      have hd' : x.nextEv ≤ x.fpos := hd
      have step : W (handleEv x) ∧ mu (handleEv x) < mu x ∧
          (Keeps x (handleEv x) ∨ (phPos x x.evIdx = x.fpos ∧ PhR x.evIdx (tv x) (tv (handleEv x)) ∧
            mu (handleEv x) = 0)) := by
        by_cases hh : (x.hitPos == x.nextEv) = true
        · have r := step_hit x hw hd' hh; exact ⟨r.1, r.2.1, Or.inl r.2.2⟩
        · by_cases ho : (x.overflowPos == x.nextEv) = true
          · have r := step_ovf x hw hd' hh ho; exact ⟨r.1, r.2.1, Or.inl r.2.2⟩
          · have r := step_phase x hw hd' hh ho; exact ⟨r.1, r.2.1, Or.inr r.2.2⟩
      obtain ⟨n, hn, ⟨e1, e2, e3⟩, ok, dr⟩ := ih (handleEv x) step.1 (by omega)
      refine ⟨n + 1, by omega, ⟨e1, ?_, e3⟩, ok, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hd'
        | succ i => exact e2 i (by omega)
      · rcases step.2.2 with ⟨t1, t2, t3, _⟩ | ⟨p1, p2, p3⟩
        · rcases dr with ⟨d1, d2⟩ | ⟨d1, d2⟩
          · exact Or.inl ⟨d1.trans t1, by rw [← t3, t2]; rw [t2] at d2; rw [‹(handleEv x).fpos = x.fpos›] at d2; exact d2⟩
          · right; rw [t3, ‹(handleEv x).fpos = x.fpos›] at d1; rw [t2, t1] at d2; exact ⟨d1, d2⟩
        · -- after a phase event nothing is due: the loop stopped
          have hnd : ¬ (handleEv x).nextEv ≤ (handleEv x).fpos := fun h' => by
            have := due_mu _ step.1 h'; omega
          have : n = 0 := by omega
          subst this
          have : ppuEvents.go k (handleEv x) = handleEv x := by
            cases k with
            | zero => omega
            | succ k => simp only [ppuEvents.go]; rw [if_neg hnd]
          rw [this]
          exact Or.inr ⟨p1, p2⟩
    · rename_i hd
      refine ⟨0, Nat.zero_le _, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩, ok_of_w x hw hd, ?_⟩
      · revert hd; generalize x.fpos = f; generalize x.nextEv = n; bv_decide
      · left; refine ⟨rfl, fun e => hd ?_⟩
        have := hw.le; have h2 := (min3 (phPos x x.evIdx) x.hitPos x.overflowPos).1
        rw [← hw.next, e] at h2; exact h2

end Smb.Hardware.Ppu
