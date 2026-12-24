import Smb.Level.Room.PlungeTable
import Smb.Level.Room.WideFrame
import Smb.Level.Surface.PoleMove

/-!
# One frame of the fall into the bonus room, by the exact movement

`Plunged i r`: he has been falling for `i` frames, whatever his size. `Plunged.moved`: his routine takes him to `i + 1`, at pixel 14 to 47 and above
height 176. In the air his place goes by just his speed, for nothing pushes him there and the screen does not go.
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Sim Smb.Abs Smb.Sum Smb.Level.Play Smb.Level.Stride Smb.Level.Fall
open Smb.Bound.SpeedLink (HC hc pos16 speedOk)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Bound.Opening33 (X readX stepX stopped raw source)
open Smb.Exec.Launch (LX airAny stoppedL lrOf)
open Smb.Model.Play

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Between pixels 15 and 47 of a screen that stays at 0 the place goes by just the speed. -/
theorem glide_c (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (l : a.L = 0) (lo : 15 ≤ a.P) (hi : a.P < 48)
    (l' : (scC (mvC a v) lock lr).L = 0) :
    let b := scC (mvC a v) lock lr
    b.spd = v ∧ (v < 0x80 → q32 b = q32 a + v.toUInt32 * 16) ∧ (0x80 ≤ v → q32 b + (0 - v).toUInt32 * 16 = q32 a) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, HC.P, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, q32, HC.P, HC.L, HC.R, HC.D, pos16] at *
  bv_decide

/-- `pace` as a pixel, on a screen at 0. -/
theorem pixel_c (a : HC) (l : a.L = 0) (n m : UInt16) (h1 : 2 ≤ n) (h2 : m ≤ 48) (lo : n.toUInt32 * 256 ≤ q32 a) (hi : q32 a < m.toUInt32 * 256) :
    a.pg = 0 ∧ n ≤ a.px.toUInt16 ∧ a.px.toUInt16 < m ∧ a.P = a.px.toUInt16 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.D, HC.P, pos16, q32] at *
  bv_decide

theorem pixel_of {r : Ram} (h1 : r 0x71A = 0) (h2 : r 0x71C = 0) {n : Nat} (n2 : 2 ≤ n) (n48 : n ≤ 48) (lo : n * 256 ≤ pace r) (hi : pace r < 48 * 256) :
    r 0x6D = 0 ∧ n ≤ (r 0x86).toNat ∧ (r 0x86).toNat < 48 ∧ (hc r).P = (r 0x86).toUInt16 := by
  have k := pixel_c (hc r) (by simp only [HC.L, hc, h1, h2, pos16]; decide) n.toUInt16 48 (UInt16.le_iff_toNat_le.2 (by simp; omega)) (by decide)
    (UInt32.le_iff_toNat_le.2 (by unfold pace at lo; simp [UInt32.toNat_mul]; omega))
    (UInt32.lt_iff_toNat_lt.2 (by unfold pace at hi; simpa [UInt32.toNat_mul] using hi))
  obtain ⟨k1, k2, k3, k4⟩ := k
  have k2 := UInt16.le_iff_toNat_le.1 k2
  have k3 := UInt16.lt_iff_toNat_lt.1 k3
  simp only [hc, UInt8.toNat_toUInt16, UInt16.reduceToNat] at k2 k3
  refine ⟨k1, ?_, k3, k4⟩
  have : (n.toUInt16).toNat = n := by simp; omega
  omega

/-- He has been falling for `i` frames. -/
structure Plunged (i : Nat) (r : Ram) : Prop where
  state : r 0x1D = 2
  page : r 0xB5 = 1
  height : airOf r = plungeAir i
  place : Within33 i (ofX (readX r)) (pace r)

/-- The cells it reads. -/
def plungeSees : List UInt16 := [0x1D, 0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x57, 0x705, 0x33, 0x45, 0x700, 0x703, 0x6D, 0x86, 0x400, 0x71A, 0x71C]

theorem Plunged.congr {i : Nat} {r r' : Ram} (h : Plunged i r) (e : ∀ a ∈ plungeSees, r' a = r a) : Plunged i r' := by
  have x : readX r' = readX r := by
    simp only [readX, e 0x57 (by decide), e 0x705 (by decide), e 0x33 (by decide), e 0x45 (by decide), e 0x700 (by decide), e 0x703 (by decide)]
  have p : pace r' = pace r := by
    have k : q32 (hc r') = q32 (hc r) :=
      q32_fields (e 0x6D (by decide)) (e 0x86 (by decide)) (e 0x400 (by decide)) (e 0x71A (by decide)) (e 0x71C (by decide))
    unfold pace; rw [k]
  refine ⟨(e _ (by decide)).trans h.state, (e _ (by decide)).trans h.page, ?_, by rw [x, p]; exact h.place⟩
  rw [← h.height]
  simp only [airOf, e 0xCE (by decide), e 0x416 (by decide), e 0x9F (by decide), e 0x433 (by decide), e 0x709 (by decide), e 0x70A (by decide)]

theorem plungeAir_high {i : Nat} {r : Ram} (h : airOf r = plungeAir i) (hi : i ≤ 33) : 48 ≤ (r 0xCE).toNat ∧ (r 0xCE).toNat < 176 := by
  obtain ⟨k1, k2, _, _⟩ := plungeAir_ok i hi
  rw [← h] at k1 k2
  have e : (cat (r 0xCE) (r 0x416)) = (airOf r).p := rfl
  rw [← e] at k1 k2
  have : (48 : UInt8) ≤ r 0xCE ∧ r 0xCE < 176 := by
    unfold cat at k1 k2
    generalize r 0xCE = a at *
    generalize r 0x416 = b at *
    bv_decide
  exact ⟨UInt8.le_iff_toNat_le.1 this.1, UInt8.lt_iff_toNat_lt.1 this.2⟩

/-- **His routine in the fall.** -/
theorem Plunged.moved {i : Nat} {a b : Ram} (h : Plunged i a) (hi : i < 33) (far : plungeBrink i ≤ pace a) (e8 : a 0x0E = 8) (dry : a 0x74E ≠ 0)
    (s : Steer a) (sa : a 0x71A = 0 ∧ a 0x71C = 0) (st : Stepped a b) (sb : b 0x71A = 0 ∧ b 0x71C = 0) :
    Plunged (i + 1) b ∧ b 0x6D = 0 ∧ 14 ≤ (b 0x86).toNat ∧ (b 0x86).toNat < 48 := by
  have ag := st.agree (steady st.dry s)
  have g {i : UInt16} (hi : Mcell i = true) : b i = moveRam a i := ag i hi
  have hb : hc b = hc (moveRam a) := agree_hc ag
  obtain ⟨d1, d2, d3, d4⟩ := plungeAir_ok i (by omega)
  obtain ⟨m1, _, m3⟩ := Surface.air_move st.dry e8 h.page (.inr (.inr h.state)) (fun _ => by rw [h.height]; exact d4)
    (fun z => by rw [h.state] at z; exact absurd z (by decide))
  have n0 : a 0x1D ≠ 0 := by rw [h.state]; decide
  obtain ⟨q1, _, q2⟩ : source a 0x1D = a 0x1D ∧ a 0x1D ≠ 0 ∧ airOf (moveRam a) ∈ airWays (airOf a) := by
    rcases m3 with ⟨_, z, _⟩ | ⟨_, z, _⟩ | z
    · exact absurd z n0
    · exact absurd z n0
    · exact z
  have mst := (Surface.air_move st.dry e8 h.page (.inr (.inr h.state)) (fun _ => by rw [h.height]; exact d4)
    (fun z => by rw [h.state] at z; exact absurd z (by decide))).2.1
  have air : airOf b = plungeAir (i + 1) := by
    have e : airOf b = airOf (moveRam a) := by
      simp only [airOf, g (i := 0xCE) (by decide), g (i := 0x416) (by decide), g (i := 0x9F) (by decide), g (i := 0x433) (by decide), g (i := 0x709) (by decide), g (i := 0x70A) (by decide)]
    rw [h.height] at q2
    simp only [airWays, d3, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at q2
    rw [e, q2]; rfl
  -- his place
  have low := h.place.below (by omega)
  have b15 : 15 * 256 ≤ pace a := by unfold plungeBrink at far; split at far <;> omega
  obtain ⟨_, p1, p2, p3⟩ := pixel_of sa.1 sa.2 (n := 15) (by decide) (by decide) b15 low
  obtain ⟨lock, lr, hm⟩ := hc_move (r := a) st.dry.spring
  have hb := hb.trans hm
  have ok := speed_ok s.speed
  have L {r : Ram} (h : r 0x71A = 0 ∧ r 0x71C = 0) : (hc r).L = 0 := by simp only [HC.L, hc, h.1, h.2, pos16]; decide
  obtain ⟨v1, v2, v3⟩ := glide_c (hc a) (speed a) lock lr ok s.edge (L sa) (by rw [p3]; exact UInt16.le_iff_toNat_le.2 (by simpa using p1))
    (by rw [p3]; exact UInt16.lt_iff_toNat_lt.2 (by simpa using p2)) (by rw [← hb]; exact L sb)
  rw [← hb] at v1 v2 v3
  have v1 : b 0x57 = speed a := v1
  -- his speed cells
  obtain ⟨_, c74E, c0E, _, _, c0C, _, _⟩ := source_cells a e8
  have step := Smb.Bound.Opening33.read_raw (source a)
  rw [Stride.source_x, c0E, e8] at step
  have xb : readX b = stopped (readX (raw (source a))) (readX (raw (source a))).v := by
    have e : readX b = readX (moveRam a) := by
      simp only [readX, g (i := 0x57) (by decide), g (i := 0x705) (by decide), g (i := 0x33) (by decide), g (i := 0x45) (by decide),
        g (i := 0x700) (by decide), g (i := 0x703) (by decide)]
    rw [e, x_move, ← g (i := 0x57) (by decide), v1]; rfl
  have sp : (readX (raw (source a))).v = speed a := rfl
  have mem : ofX (readX b) ∈ airSteps (ofX (readX a)) := by
    refine List.mem_map.2 ⟨ofX (readX (raw (source a))), ?_, ?_⟩
    · rw [step]; exact air_any_mem (by rw [q1]; exact n0) c0C (by rw [c74E]; exact dry)
    · rw [xb]; rfl
  have ev : (ofX (readX b)).v = speed a := by rw [xb]; rfl
  have go : pace b + plungeBack (speed a) = pace a + plungeAhead (speed a) := by
    have lo : pace a < 48 * 256 := low
    unfold pace at lo ⊢
    unfold plungeBack plungeAhead
    by_cases c : speed a < 0x80
    · have k := congrArg UInt32.toNat (v2 c)
      have := UInt8.lt_iff_toNat_lt.1 c
      simp only [c, ite_true]
      rw [UInt32.toNat_add, UInt32.toNat_mul] at k
      simp at k this
      omega
    · have k := congrArg UInt32.toNat (v3 (UInt8.not_lt.1 c))
      have big : (q32 (hc b)).toNat < 2 ^ 32 := (q32 (hc b)).toNat_lt
      have sm : q32 (hc b) ≤ 0x2000000 := by
        have := (stride_c (hc a) (speed a) lock lr (hc b).P ok s.edge (by rw [L sa]; decide))
        simp only at this
        rw [← hb] at this
        have k := this.2.2.2.1 (.inl rfl)
        have m : q32 (hc a) < 48 * 256 := UInt32.lt_iff_toNat_lt.2 lo
        have e : nudge (hc b) (hc b).P = hc b := by
          simp only [nudge, HC.P, pos16, hc, HC.mk.injEq, and_true]
          constructor <;> bv_decide
        rw [e] at k
        have al : allow (speed a) = 256 := by
          unfold allow Smb.Bound.Opening33.forward
          simp [c]
        rw [al] at k
        generalize q32 (hc a) = u at *
        generalize q32 (hc b) = w at *
        bv_decide
      have sm := UInt32.le_iff_toNat_le.1 sm
      simp only [c, ite_false]
      generalize 0 - speed a = n at *
      have := n.toNat_lt
      rw [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32] at k
      simp only [UInt32.reduceToNat] at k sm
      omega
  obtain ⟨w1, w2⟩ := h.place.next hi mem (p' := pace b) (by rw [ev]; exact go)
  rw [ev] at w2
  obtain ⟨z1, z2, z3, _⟩ := pixel_of sb.1 sb.2 (n := 14) (by decide) (by decide) (by omega) (w1.below (by omega))
  exact ⟨⟨(g (by decide)).trans (mst.trans (q1.trans h.state)), (g (by decide)).trans m1, air, w1⟩, z1, z2, z3⟩

#print axioms Plunged.moved
end Smb.Level.Room
