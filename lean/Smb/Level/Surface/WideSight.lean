import Smb.Level.Play.SightFrame
import Smb.Level.Surface.ScreenEdge

/-!
# The two bounds of `WideRight` at any size

Behind an injury `$755` can be one frame old. `Close r` is what then lasts: `$755` is his distance from the screen's left edge, or `$09` is odd and `$755` is at most 4 pixels off. `close_step`: a `SightMove` keeps it, wherever he starts between the screen's edges. The scroll handler then decides at most 4 pixels too late or too early (`scroll_near`), so
`Far` and `Near80` hold with 6 pixels more (`far_sight`: 1536 more for `a`; `Near80` counts 384 for a pixel, `Far` 256).

`edge_step`, `edge_stand`: `Edge` of `ScreenEdge` at any size, from `n` to `n` + 1, or with the same `n` if he is where he was.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Model.Play
open Smb.Exec.PoleBase (sv)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- **The screen**, if `$755` is at most 4 pixels off: `scroll_c` with 76 for 80 and 116 for 112. -/
theorem scroll_near (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (i : 4 ≤ a.D ∧ a.D ≤ 236)
    (s : a.p755.toUInt16 ≤ a.D + 4 ∧ a.D ≤ a.p755.toUInt16 + 4) :
    let b := scC (mvC a v) lock lr
    a.L ≤ b.L ∧ (b.L = a.L ∨ 76 ≤ a.D ∧ 76 ≤ b.D) ∧ (lock = 0 → a.t785 = 0 → b.D ≤ a.D ∨ b.D ≤ 116) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, pos16]
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- His routine takes him at most 3 pixels away from the screen's left edge. -/
theorem wider_c (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (i : 4 ≤ a.D ∧ a.D ≤ 236) : (scC (mvC a v) lock lr).D ≤ a.D + 3 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, pos16]
  bv_decide

variable {r r' : Ram} {l : Nat}

/-- `$755` is at most 4 pixels off. -/
def Off4 (r : Ram) : Prop := (r 0x755).toNat ≤ gap r + 4 ∧ gap r ≤ (r 0x755).toNat + 4

/-- **What lasts of `$755`**, for a Mario of any size. -/
def Close (r : Ram) : Prop := r 0x755 = r 0x86 - r 0x71C ∨ r 9 &&& 1 = 1 ∧ Off4 r

/-- `$86` - `$71C` is his distance, while it is less than 256. -/
theorem gap_low (w : gap r < 256) : (r 0x86 - r 0x71C).toNat = gap r := by
  have low (x : HC) : x.px - x.lx = x.D.toUInt8 := by simp only [HC.D, HC.P, HC.L, pos16]; bv_decide
  have e : r 0x86 - r 0x71C = (hc r).D.toUInt8 := low (hc r)
  rw [e, UInt16.toNat_toUInt8]
  exact Nat.mod_eq_of_lt w

theorem Close.off (h : Close r) (w : gap r < 256) : Off4 r := by
  rcases h with h | h
  · unfold Off4; rw [h, gap_low w]; omega
  · exact h.2

/-- **A frame of normal control takes him at most 4 pixels away from the screen's left edge**, in any area. -/
theorem gap_grows (h : OneMove r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r) : gap r' ≤ gap r + 4 := by
  obtain ⟨c, d, y, z, h1, h2, h3, h4, h5⟩ := h.run
  have own {a : UInt16} (ha : a ∈ mine) := h1.drift.own a ha
  have eD : (hc c).D = (hc r).D := by
    simp only [hc, HC.D, HC.L, HC.P, own (a := 0x6D) (by decide), own (a := 0x86) (by decide), own (a := 0x71A) (by decide), own (a := 0x71C) (by decide)]
  have eL : (hc c).L = (hc r).L := by simp only [hc, HC.L, own (a := 0x71A) (by decide), own (a := 0x71C) (by decide)]
  have gc := h1.drift.hale g
  have S : Steer c := ⟨(h1.keep _ (by decide)).trans z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have wc : (hc c).L < 0xFF00 := by rw [eL]; exact world
  have ic : Inside c := by unfold Inside; rw [eD]; exact i
  obtain ⟨_, _, n3, n4, _⟩ := routine_gap h2 S ((h1.keep _ (by decide)).trans e8) wc ic
  obtain ⟨lr, hm⟩ := hc_moved h2.dry.spring
  have w := UInt16.le_iff_toNat_le.1 (wider_c (hc c) (speed c) (c 0x723) lr (speed_ok S.speed) S.edge wc ic)
  rw [← hm, ← agree_hc (h2.agree (steady h2.dry S)), eD, UInt16.toNat_add] at w
  have near {a : UInt16} (ha : a ∈ colliding.held) := h3.col.1 a ha
  obtain ⟨b1, _⟩ := same_gap (r := d) (r' := y) fun a ha => near (by revert a; decide)
  have yL : (hc y).L = (hc d).L := by simp only [hc, HC.L, near (a := 0x71A) (by decide), near (a := 0x71C) (by decide)]
  obtain ⟨d2, _⟩ := drift_gap h5
  have w : gap d ≤ gap r + 3 := by
    have i2 := UInt16.le_iff_toNat_le.1 i.2
    simp only [show (3 : UInt16).toNat = 3 from rfl, show (236 : UInt16).toNat = 236 from rfl] at w i2
    rw [Nat.mod_eq_of_lt (by omega)] at w
    exact w
  have p : gap z ≤ gap y + 1 := by
    rcases h4 with rfl | p
    · omega
    · rcases push_gap p (by rw [b1]; exact ⟨n3.1, n3.2.1⟩) (by rw [yL]; exact n4) with ⟨_, w, _⟩ | ⟨_, ⟨_, w, _⟩ | ⟨w, _⟩⟩ <;> omega
  omega

/-- **A frame that is not paused keeps `Close`**, at any size, in any area. -/
theorem close_step (h : SightMove r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r) (C : Close r) : Close r' := by
  rcases h.seen with s | ⟨s, odd, _⟩
  · exact .inl s
  -- the frame before was even, so `$755` was his distance then
  have even : ¬ r 9 &&& 1 = 1 := by
    rw [h.count] at odd
    revert odd; generalize r 9 = v; intro odd; bv_decide
  have C := C.resolve_right fun k => even k.1
  have i2 := UInt16.le_iff_toNat_le.1 i.2
  simp only [show (236 : UInt16).toNat = 236 from rfl] at i2
  have w : gap r < 256 := by unfold gap; omega
  have b := (move_lean h.one g z0 e8 world i).2.1
  have c := gap_grows h.one g z0 e8 world i
  exact .inr ⟨odd, by unfold Off4; rw [s, C, gap_low w]; omega⟩

/-- A paused one too. -/
theorem close_still (h : SightStill r r') (C : Close r) : Close r' := by
  have own {a : UInt16} (ha : a ∈ mine) := h.still.drift.own a ha
  have g := (drift_gap h.still.drift).1
  unfold Close Off4 at *
  rw [h.seen, own (a := 0x86) (by decide), own (a := 0x71C) (by decide), h.still.count, g]
  exact C

theorem scrolls_near (o : Off4 r) (w : gap r ≤ 236) : Scrolls 1536 (hc r).D (r 0x755) := by
  intro x v lock lr ok e world i eD e5
  have s : x.p755.toUInt16 ≤ x.D + 4 ∧ x.D ≤ x.p755.toUInt16 + 4 := by
    rw [e5, eD, UInt16.le_iff_toNat_le, UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt16.toNat_add, UInt8.toNat_toUInt16, show (4 : UInt16).toNat = 4 from rfl]
    have := (r 0x755).toNat_lt
    have o1 := o.1; have o2 := o.2
    unfold gap at o1 o2 w
    omega
  obtain ⟨k1, k2, k3⟩ := scroll_near x v lock lr ok e world i s
  refine ⟨k1, k2.imp id fun h => ?_, fun h t => (k3 h t).imp id fun h => ?_⟩
  · have h1 := UInt16.le_iff_toNat_le.1 h.1; have h2 := UInt16.le_iff_toNat_le.1 h.2
    simp only [show (76 : UInt16).toNat = 76 from rfl] at h1 h2
    omega
  · have h := UInt16.le_iff_toNat_le.1 h
    simp only [show (116 : UInt16).toNat = 116 from rfl] at h
    omega

/-- **The two bounds for a Mario of any size**: as `far_step`, with 1536 more for the error of `$755`. -/
theorem far_sight {a : Int} {l k : Nat} (h : SightMove r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r)
    (lk : r 0x723 = 0) (C : Close r) (F : Far (a + 1536) k r) (M : Near80 (a + 1536) l k r) (fast : placeR r ≤ a + 640 * k) :
    Close r' ∧ Far (a + 1536) (k + 1) r' ∧ Near80 (a + 1536) l (k + 1) r' ∧ placeR r' ≤ a + 640 * (k + 1 : Nat) := by
  have w : gap r ≤ 236 := UInt16.le_iff_toNat_le.1 i.2
  exact ⟨close_step h g z0 e8 world i C, far_core (b0 := 1536) h.toSeeCore g z0 e8 world i lk (scrolls_near (C.off (by omega)) w) F M fast⟩

/-! ## The screen's left edge and his place -/

/-- **One frame**: his place changes by at most 640, and the screen's left edge stays, or he is behind the frame at least 75 pixels from it. -/
theorem sight_edge (h : SightMove r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r) (C : Close r) :
    placeR r ≤ placeR r' + 640 ∧ placeR r' ≤ placeR r + 640 ∧ ((hc r').L = (hc r).L ∨ 256 * (((hc r').L.toNat : Int) + 80) ≤ placeR r' + 1280) := by
  have w : gap r ≤ 236 := UInt16.le_iff_toNat_le.1 i.2
  obtain ⟨⟨a, b⟩, m⟩ := edge_moves h.toSeeCore g z0 e8 world i (scrolls_near (C.off (by omega)) w)
  exact ⟨by omega, b, m.imp UInt16.toNat_inj.1 fun m => by omega⟩

/-- **A frame takes `Edge` from `n` to `n` + 1**, at any size, in any area: `edge_core` with 4 pixels for the error of `$755`. -/
theorem edge_step {b n : Nat} (hb : 2560 ≤ b) (h : SightMove r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r) (C : Close r)
    (fast : placeR r ≤ 10240 + 640 * n) (E : Edge l b n r) : Edge l b (n + 1) r' := by
  have w : gap r ≤ 236 := UInt16.le_iff_toNat_le.1 i.2
  exact edge_core h.toSeeCore g z0 e8 world i (scrolls_near (C.off (by omega)) w) (by omega) fast E

/-- **A frame behind which he is where he was keeps `n`.** -/
theorem edge_stand {b n : Nat} (hb : 2560 ≤ b) (h : SightMove r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r) (C : Close r)
    (e : placeR r' = placeR r) (fast : placeR r ≤ 10240 + 640 * n) (E : Edge l b n r) : Edge l b n r' := by
  unfold Edge at *
  rcases (sight_edge h g z0 e8 world i C).2.2 with w | w
  · rw [w, e]; exact E
  · exact .inr (by omega)

/-- **On the right side of the pole**, at any size: `Edge.late` with this slack. -/
theorem Edge.late_any {b n : Nat} (h : Edge 2560 b n r) (hb : b ≤ 2560) (close : gap r < 16) (world : (hc r).L < 0xFF03) (p : 3146 * 256 ≤ placeR r) : 1290 ≤ n := by
  have := h.beside close world (by omega); omega

#print axioms close_step
#print axioms far_sight
#print axioms edge_step
#print axioms edge_stand
end Smb.Level.Surface.Wide
