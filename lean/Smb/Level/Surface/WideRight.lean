import Smb.Level.Play.SeeFrame
import Smb.Level.Play.LockSpeed
import Smb.Level.Surface.WideInside

/-!
# How far right of the screen's left edge he gets, in any area

With the scroll lock off and `$755` his place on the screen, the screen follows him as soon as he is 112 pixels from its left edge, but not while the timer `$785` of a push counts down
(`scroll_c`). So he only gets further than 112 pixels behind a push, and there he is slow: what he gains on the screen he has lost before against 640 a frame. `Far a k r` says it: `a` is
where he was at frame 0 (in 1/256 pixels), `640 k + a - place` what he has lost, and the distance is at most 112 pixels and the loss. `Near80` is the other side: the screen has not
moved from `l`, or it last moved when he was at least 80 pixels from its edge, and has not come nearer than the loss allows.

`far_step`: a `SeeMove` keeps both, in any area.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.Opening33 (X readX raw source)
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC mvC mvConc hc_mvConc hc_xPhysApply hc_relApply hc_scroll hc_ctrl2Apply fric_frame anim_frame)
open Smb.Model.Play
open Smb.Level.Room (lower)
open Smb.Exec.PoleBase (sv)

private theorem set_723 (r : Ram) (a : UInt16) (v : UInt8) (h : (a == 0x723) = false) : (Ram.set r a v) 0x723 = r 0x723 := Ram.set_ne _ _ (Ne.symm (by simpa using h))
private theorem mph_723 (r : Ram) : mphApply r 0x723 = r 0x723 := by unfold mphApply; simp (config := { decide := true }) only [set_723]
private theorem fric_723 (lr : UInt8) (r : Ram) : fricApply lr r 0x723 = r 0x723 := fric_frame lr r _ (by decide) (by decide) (by decide)
private theorem air_723 (r : Ram) : airApply r 0x723 = r 0x723 := by
  have g (r : Ram) : gravApply r 0x723 = r 0x723 := by unfold gravApply; simp (config := { decide := true }) only [set_723]
  unfold airApply
  rw [g]
  split <;> split <;> simp (config := { decide := true }) only [set_723, mph_723, fric_723]
set_option maxRecDepth 10000 in
/-- His routine finds the scroll lock as the frame has it. -/
theorem lock_kept (r : Ram) : ctrl2Apply (raw (source r)) 0x723 = r 0x723 := by
  have e1 : ctrl2Apply (raw (source r)) 0x723 = raw (source r) 0x723 := rfl
  have e2 (q : Ram) : mvConc q 0x723 = q 0x723 := by
    unfold mvConc
    split
    · unfold onGroundApply
      simp (config := { decide := true }) only [set_723, mph_723, fric_723]
      split
      · rw [anim_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide), set_723 _ _ _ (by decide)]
      · rw [set_723 _ _ _ (by decide), anim_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide), set_723 _ _ _ (by decide)]
    · split
      · unfold jumpSwimApply jsPreApply
        rw [air_723]; split <;> simp (config := { decide := true }) only [set_723]
      · unfold fallingApply
        rw [air_723]; simp (config := { decide := true }) only [set_723]
  have e3 : xPhysApply (source r) 0x723 = source r 0x723 := by unfold xPhysApply; rfl
  rw [e1]
  show mvConc (xPhysApply (source r)) 0x723 = _
  rw [e2, e3]
  unfold source jumpApply
  split <;> simp (config := { decide := true }) [ctrlInApply, crouchApply, Ram.set]

theorem hc_moved {r : Ram} (spring : r 0x70E = 0) : ∃ lr, hc (moveRam r) = scC (mvC (hc r) (speed r)) (r 0x723) lr := by
  refine ⟨ctrl2Apply (raw (source r)) 0x0C, ?_⟩
  rw [moveRam_eq, hc_relApply, hc_scroll, hc_ctrl2Apply, lock_kept]
  have e : hc (raw (source r)) = mvC (hc r) (speed r) := by
    show hc (mvConc (xPhysApply (source r))) = _
    rw [hc_mvConc _ (by rw [source_70E]; exact spring), hc_xPhysApply, source_hc]
    rfl
  rw [e]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- **The screen**: it never goes back; it stays unless he is 80 pixels from its edge; and it follows him from 112 pixels on, unless `$723` or `$785` keep it. -/
theorem scroll_c (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (i : 4 ≤ a.D ∧ a.D ≤ 236) (s : a.p755 = a.px - a.lx) :
    let b := scC (mvC a v) lock lr
    a.L ≤ b.L ∧ (b.L = a.L ∨ 80 ≤ a.D ∧ 80 ≤ b.D) ∧ (lock = 0 → a.t785 = 0 → b.D ≤ a.D ∨ b.D ≤ 112) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq] at *
  subst s
  simp only [scC, mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, pos16]
  bv_decide

/-! ## The two bounds -/

/-- What he can still gain on the screen `n` frames behind a push, less what he has lost by then. -/
def gain (n : Nat) : Int := 32 * (n * n : Nat) - 608 * n
theorem gain_step : ∀ n < 16, gain (n + 1) = gain n + 64 * n - 576 ∧ gain n ≤ 0 ∧ gain (n + 1) ≤ 0 := by decide
theorem gain_last : gain 15 = -1920 := by decide

/-- **The right side.** At most 112 pixels and what he has lost; while `$785` counts down, some more, and he is slow. -/
def Far (a : Int) (k : Nat) (r : Ram) : Prop :=
  (r 0x785 = 0 ∧ 256 * (gap r : Int) ≤ 28672 + (640 * k + a - placeR r)) ∨
    ∃ n : Nat, n < 16 ∧ (r 0x785).toNat + n = 16 ∧ placeR r - 256 * ((hc r).L.toNat : Int) ≤ 29055 + (640 * k + a - placeR r) + gain n ∧ (128 ≤ r 0x57 ∨ (r 0x57).toNat ≤ 2 * n)

/-- **The left side.** The screen is still at `l`, or he was at least 80 pixels from its edge when it moved last. -/
structure Near80 (a : Int) (l k : Nat) (r : Ram) : Prop where
  edge : (hc r).L.toNat = l ∨ 30720 - a ≤ lean r + 640 * k
  fast : placeR r ≤ a + 640 * k

theorem place_gap {r : Ram} (i : gap r ≤ 240) (world : (hc r).L < 0xFF03) : placeR r = 256 * (((hc r).L.toNat : Int) + gap r) + (r 0x400).toNat ∧ (r 0x400).toNat < 256 := by
  have key : ∀ p l : UInt16, p - l ≤ 240 → l < 0xFF03 → l ≤ p := by intro p l; bv_decide
  have w := UInt16.lt_iff_toNat_lt.1 world
  have g := UInt16.le_iff_toNat_le.1 (key (hc r).P (hc r).L (UInt16.le_iff_toNat_le.2 i) world)
  have e : gap r = (hc r).P.toNat - (hc r).L.toNat := by
    have h1 := (hc r).P.toNat_lt; have h2 := (hc r).L.toNat_lt
    simp only [gap, HC.D, UInt16.toNat_sub]; omega
  have pp := px_pos r
  have pl : placeR r = 256 * (Push.px r : Int) + (r 0x400).toNat := by unfold placeR Push.px; omega
  exact ⟨by omega, (r 0x400).toNat_lt⟩

theorem lower_nat {t : UInt8} (h : t ≠ 0) : (lower t).toNat + 1 = t.toNat := by
  have l : lower t = t - 1 := by unfold lower; rw [ite_eq_left (by simpa using h)]
  have p := UInt8.toNat_lt t
  have q : t.toNat ≠ 0 := fun e => h (UInt8.toNat_inj.1 e)
  rw [l, UInt8.toNat_sub]
  simp only [show (1 : UInt8).toNat = 1 from rfl]
  omega

/-- How the push and the rest of the frame leave him: untouched, pushed to the left, or pushed to the right. -/
theorem push_ways {y z r' : Ram} (p : z = y ∨ Push.Shoved y z) (h : Drift z r') (e : r' 0x785 = z 0x785) (g : 1 ≤ gap y ∧ gap y ≤ 239) (world : (hc y).L < 0xFF03) :
    (hc r').L = (hc y).L ∧
    ((r' 0x785 = y 0x785 ∧ (r' 0x57 = y 0x57 ∨ r' 0x57 = 0) ∧ gap r' = gap y ∧ placeR r' = placeR y) ∨
      r' 0x785 = 16 ∧ r' 0x57 = 0 ∧ ((y 0x57 < 128 ∧ gap r' + 1 = gap y ∧ placeR r' + 256 = placeR y) ∨
        ((y 0x57 = 0 ∨ 128 ≤ y 0x57) ∧ gap r' = gap y + 1 ∧ placeR r' = placeR y + 256))) := by
  obtain ⟨g1, g2⟩ := drift_gap h
  have oL {a b : Ram} (e : ∀ i ∈ ([0x71A, 0x71C] : List UInt16), b i = a i) : (hc b).L = (hc a).L := by
    simp only [hc, HC.L, e 0x71A (by decide), e 0x71C (by decide)]
  have L1 : (hc r').L = (hc z).L := oL fun a ha => h.own a (by revert a; decide)
  rw [e, g1, g2, L1]
  rcases p with rfl | p
  · exact ⟨rfl, .inl ⟨rfl, h.speed, rfl, rfl⟩⟩
  · have L2 : (hc z).L = (hc y).L := oL fun a ha => p.1 a (by revert a; decide)
    refine ⟨L2, ?_⟩
    have ways := push_gap p.pushed g world
    rcases p with ⟨same, rfl | ⟨p1, p2, w⟩⟩
    · exact .inl ⟨rfl, h.speed, rfl, rfl⟩
    · have s0 : r' 0x57 = 0 := h.speed.elim (·.trans p1) id
      have pz := px_pos z
      have py := px_pos y
      have bz := (hc z).P.toNat_lt
      have by' := (hc y).P.toNat_lt
      have pl (r : Ram) : placeR r = 256 * (Push.px r : Int) + (r 0x400).toNat := by unfold placeR Push.px; omega
      have q1 := pl z
      have q2 := pl y
      rw [same 0x400 (by decide)] at q1
      refine .inr ⟨p2, s0, ?_⟩
      rcases w with ⟨v, w⟩ | ⟨v, w⟩
      · have v : y 0x57 < 128 := by revert v; generalize y 0x57 = u; intro v; bv_decide
        rcases ways with ⟨_, _, a⟩ | ⟨_, ⟨_, a, b⟩ | ⟨a, b⟩⟩
        · omega
        · exact .inl ⟨v, a, b⟩
        · omega
      · have v : y 0x57 = 0 ∨ 128 ≤ y 0x57 := by revert v; generalize y 0x57 = u; intro v; bv_decide
        rcases ways with ⟨_, _, a⟩ | ⟨_, ⟨_, a, b⟩ | ⟨a, b⟩⟩
        · omega
        · omega
        · exact .inr ⟨v, a, b⟩

/-- What the scroll handler does if it reads `w` for his place on the screen, with `b` (in 1/256 or 1/384 of a pixel) for the error of `w`. -/
def Scrolls (b : Nat) (D : UInt16) (w : UInt8) : Prop := ∀ (x : HC) (v lock lr : UInt8), speedOk v = true → edge x = true → x.L < 0xFF00 → (4 ≤ x.D ∧ x.D ≤ 236) → x.D = D → x.p755 = w →
  let y := scC (mvC x v) lock lr
  x.L ≤ y.L ∧ (y.L = x.L ∨ 30720 ≤ 384 * x.D.toNat + b ∧ 30720 ≤ 384 * y.D.toNat + b) ∧ (lock = 0 → x.t785 = 0 → y.D ≤ x.D ∨ 256 * y.D.toNat ≤ 28672 + b)

/-- **A frame that is not paused keeps both**, whatever the error of `$755` is; `fast` is his place without it. -/
theorem far_core {r r' : Ram} {a : Int} {b0 l k : Nat} (h : SeeCore r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r)
    (lk : r 0x723 = 0) (sn : Scrolls b0 (hc r).D (r 0x755)) (F : Far (a + b0) k r) (M : Near80 (a + b0) l k r) (fast : placeR r ≤ a + 640 * k) :
    Far (a + b0) (k + 1) r' ∧ Near80 (a + b0) l (k + 1) r' ∧ placeR r' ≤ a + 640 * (k + 1 : Nat) := by
  have lean0 := (move_lean (r' := r') (h.one) g z0 e8 world i).1
  obtain ⟨c, d, y, z, h1, hl, ht, hs, h2, h3, h4, h5, h6, h7⟩ := h.run
  have own {a : UInt16} (ha : a ∈ mine) := h1.drift.own a ha
  have eL : (hc c).L = (hc r).L := by simp only [hc, HC.L, own (a := 0x71A) (by decide), own (a := 0x71C) (by decide)]
  have eD : (hc c).D = (hc r).D := by
    simp only [hc, HC.D, HC.L, HC.P, own (a := 0x6D) (by decide), own (a := 0x86) (by decide), own (a := 0x71A) (by decide), own (a := 0x71C) (by decide)]
  have gc := h1.drift.hale g
  have S : Steer c := ⟨(h1.keep _ (by decide)).trans z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have c8 := (h1.keep _ (by decide) : c 0x0E = r 0x0E).trans e8
  have wc : (hc c).L < 0xFF00 := by rw [eL]; exact world
  have ic : Inside c := by unfold Inside; rw [eD]; exact i
  obtain ⟨n1, n2, n3, n4, _⟩ := routine_gap h2 S c8 wc ic
  obtain ⟨lr, hm⟩ := hc_moved h2.dry.spring
  have hd : hc d = scC (mvC (hc c) (speed c)) (c 0x723) lr := (agree_hc (h2.agree (steady h2.dry S))).trans hm
  have ok := speed_ok S.speed
  obtain ⟨k1, k2, k3⟩ := sn (hc c) (speed c) (c 0x723) lr ok S.edge wc ic eD hs
  rw [← hd] at k1 k2 k3
  have k3 := k3 (hl.trans lk)
  have acc := h2.speed S c8
  rw [n1, h1.keep 0x57 (by decide)] at acc
  obtain ⟨a1, a2⟩ := drift_gap h1.drift
  have near {a : UInt16} (ha : a ∈ colliding.held) := h3.col.1 a ha
  obtain ⟨b1, b2⟩ := same_gap (r := d) (r' := y) fun a ha => near (by revert a; decide)
  have y57 : y 0x57 = speed c := (near (by decide)).trans n1
  have yL : (hc y).L = (hc d).L := by simp only [hc, HC.L, near (a := 0x71A) (by decide), near (a := 0x71C) (by decide)]
  obtain ⟨q1, q2⟩ := push_ways h4 h5 h7 (by rw [b1]; exact ⟨n3.1, n3.2.1⟩) (by rw [yL]; exact n4)
  rw [h6, ht, y57, b1, b2, n2, a2] at q2
  rw [n2, a2] at b2
  rw [yL] at q1
  rw [a2] at n2
  -- numbers
  have wr := place_gap (r := r) (by have := UInt16.le_iff_toNat_le.1 i.2; unfold gap; simpa using Nat.le_trans this (by decide)) (UInt16.lt_trans world (by decide))
  have wd := place_gap (r := d) (by omega) n4
  have L1 := UInt16.le_iff_toNat_le.1 k1
  rw [eL] at L1 k2
  rw [eD] at k2 k3
  have k3 : c 0x785 = 0 → gap d ≤ gap r ∨ 256 * gap d ≤ 28672 + b0 := fun t => (k3 t).imp (fun h => UInt16.le_iff_toNat_le.1 h) fun h => h
  have k2 : (hc d).L.toNat = (hc r).L.toNat ∨ 30720 ≤ 384 * gap r + b0 ∧ 30720 ≤ 384 * gap d + b0 := k2.imp (congrArg _) fun h => h
  have L2 : (hc r').L.toNat = (hc d).L.toNat := congrArg _ q1
  have sb := (sv_16 (speed c) ok).2.1
  have neg : speed c = 0 ∨ 128 ≤ speed c → sv (speed c) ≤ 0 := by
    intro h
    unfold sv
    split
    · rename_i lt
      rcases h with h | h
      · rw [h]; decide
      · exact absurd h (UInt8.not_le.2 lt)
    · have := (speed c).toNat_lt; omega
  rw [ht] at k3
  generalize speed c = v at *
  have fast' : placeR r' ≤ a + 640 * (k + 1 : Nat) := by
    rcases q2 with ⟨_, _, e1, e2⟩ | ⟨_, s, ⟨_, e1, e2⟩ | ⟨u, e1, e2⟩⟩
    · omega
    · omega
    · have := neg u; omega
  refine ⟨?_, ⟨?_, by omega⟩, fast'⟩
  · -- the right side
    by_cases t0 : lower (r 0x785) = 0
    · have k3 := k3 t0
      -- what `Far` says of the frame before
      have F' : 256 * (gap r : Int) ≤ 28672 + (640 * k + (a + b0) - placeR r) := by
        rcases F with F | ⟨n, hn, e, F, _⟩
        · exact F.2
        · have ne : r 0x785 ≠ 0 := fun e' => by rw [e'] at e; simp only [show (0 : UInt8).toNat = 0 from rfl] at e; omega
          have := lower_nat ne
          rw [t0] at this
          simp only [show (0 : UInt8).toNat = 0 from rfl] at this
          have : n = 15 := by omega
          rw [this, gain_last] at F
          omega
      rcases q2 with ⟨t, _, e1, e2⟩ | ⟨t, s, ⟨_, e1, e2⟩ | ⟨u, e1, e2⟩⟩
      · exact .inl ⟨t.trans t0, by omega⟩
      · exact .inr ⟨0, by decide, by rw [t]; rfl, by simp only [show gain 0 = 0 from rfl]; omega, .inr (by rw [s]; decide)⟩
      · have := neg u
        exact .inr ⟨0, by decide, by rw [t]; rfl, by simp only [show gain 0 = 0 from rfl]; omega, .inr (by rw [s]; decide)⟩
    · rcases F with F | ⟨n, hn, e, F, slow⟩
      · exact absurd (by rw [F.1]; rfl) t0
      · have ne : r 0x785 ≠ 0 := fun e' => t0 (by rw [e']; rfl)
        have l1 := lower_nat ne
        have l2 : (lower (r 0x785)).toNat ≠ 0 := fun e' => t0 (UInt8.toNat_inj.1 e')
        obtain ⟨g1, g2, g3⟩ := gain_step n hn
        have s1 : 128 ≤ v ∨ v.toNat ≤ 2 * (n + 1) := by
          rcases acc with s | s | ⟨s1, s2⟩
          · exact .inl s
          · have := UInt8.le_iff_toNat_le.1 s
            simp only [show (2 : UInt8).toNat = 2 from rfl] at this
            exact .inr (by omega)
          · have s3 := UInt8.lt_iff_toNat_lt.1 s1
            have s2 := UInt8.le_iff_toNat_le.1 s2
            rw [UInt8.toNat_add] at s2
            simp only [show (2 : UInt8).toNat = 2 from rfl, show (0x80 : UInt8).toNat = 128 from rfl] at s3 s2
            rcases slow with s | s
            · exact absurd s (UInt8.not_le.2 s1)
            · exact .inr (by omega)
        have s2 : sv v ≤ 2 * (n + 1 : Nat) := by
          rcases s1 with s | s
          · have := neg (.inr s); omega
          · unfold sv; split
            · omega
            · have := v.toNat_lt; omega
        rcases q2 with ⟨t, u, e1, e2⟩ | ⟨t, s, ⟨_, e1, e2⟩ | ⟨u, e1, e2⟩⟩
        · refine .inr ⟨n + 1, by omega, by rw [t]; omega, by omega, ?_⟩
          rcases u with u | u
          · rw [u]; exact s1
          · rw [u]; exact .inr (Nat.zero_le _)
        · exact .inr ⟨0, by decide, by rw [t]; rfl, by simp only [show gain 0 = 0 from rfl]; omega, .inr (by rw [s]; decide)⟩
        · have := neg u
          exact .inr ⟨0, by decide, by rw [t]; rfl, by simp only [show gain 0 = 0 from rfl]; omega, .inr (by rw [s]; decide)⟩
  · -- the left side
    rcases k2 with k2 | k2
    · exact M.edge.imp (fun e => by omega) fun e => by omega
    · refine .inr ?_
      have s0 := slack_le (r' 0x57)
      unfold lean
      rcases q2 with ⟨_, _, e1, e2⟩ | ⟨_, s, ⟨_, e1, e2⟩ | ⟨u, e1, e2⟩⟩
      · omega
      · rw [s, slack_zero]; omega
      · omega

theorem scrolls_seen {r : Ram} (sn : r 0x755 = r 0x86 - r 0x71C) : Scrolls 0 (hc r).D (r 0x755) := by
  intro x v lock lr ok e world i eD e5
  have low (x : HC) : x.D.toUInt8 = x.px - x.lx := by simp only [HC.D, HC.P, HC.L, pos16]; bv_decide
  obtain ⟨k1, k2, k3⟩ := scroll_c x v lock lr ok e world i (by rw [e5, sn, ← low, eD, low]; rfl)
  refine ⟨k1, k2.imp id fun h => ?_, fun h t => (k3 h t).imp id fun h => ?_⟩
  · have h1 := UInt16.le_iff_toNat_le.1 h.1; have h2 := UInt16.le_iff_toNat_le.1 h.2
    simp only [show (80 : UInt16).toNat = 80 from rfl] at h1 h2
    omega
  · have h := UInt16.le_iff_toNat_le.1 h
    simp only [show (112 : UInt16).toNat = 112 from rfl] at h
    omega

/-- **A frame that is not paused keeps both**, in any area. -/
theorem far_step {r r' : Ram} {a : Int} {l k : Nat} (h : SeeCore r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r)
    (lk : r 0x723 = 0) (sn : r 0x755 = r 0x86 - r 0x71C) (F : Far a k r) (M : Near80 a l k r) : Far a (k + 1) r' ∧ Near80 a l (k + 1) r' := by
  have e : a + ((0 : Nat) : Int) = a := by simp
  have x := far_core (a := a) (b0 := 0) (l := l) h g z0 e8 world i lk (scrolls_seen sn) (by rw [e]; exact F) (by rw [e]; exact M) M.fast
  rw [e] at x
  exact ⟨x.1, x.2.1⟩

/-- A paused frame. -/
theorem far_still {r r' : Ram} {a : Int} {l k : Nat} (h : SeeStill r r') (F : Far a k r) (M : Near80 a l k r) : Far a k r' ∧ Near80 a l k r' := by
  obtain ⟨g1, g2⟩ := drift_gap h.still.drift
  have gl := drift_lean h.still.drift
  have eL : (hc r').L = (hc r).L := by simp only [hc, HC.L, h.still.drift.own 0x71A (by decide), h.still.drift.own 0x71C (by decide)]
  refine ⟨?_, ?_, by rw [g2]; exact M.fast⟩
  · unfold Far at *
    rw [h.side, g1, g2, eL]
    refine F.imp id fun ⟨n, e1, e2, e3, e4⟩ => ⟨n, e1, e2, e3, ?_⟩
    rcases h.still.drift.speed with s | s
    · rw [s]; exact e4
    · rw [s]; exact .inr (Nat.zero_le _)
  · rw [eL]; exact M.edge.imp id fun e => by omega

#print axioms scroll_c
#print axioms far_step
end Smb.Level.Surface.Wide
