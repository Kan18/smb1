import Smb.Level.Surface.PolePath
import Smb.Level.Surface.FairStep
import Smb.Level.Surface.NearKit

/-!
# Where the count by the pole starts, from the RAM

`from_ram`: `From (footOf r)`, the hypothesis of `hold_9`, from what is carried of him (`Falling.Airy`, which `Aloft` extends, `Round.Sane` of his speed cells, his place) and two named facts
about the floor: `Grounded` (he is not in it) and `Sprung` (if he is on his way up near the floor, he jumped off it).
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Abs Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Exec.PoleBase (beside)
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Round (Sane)

/-! ## His height -/

/-- The first three frames of a jump off the floor. -/
def lifts : List AirS :=
  let one := f1 :: s1
  let two := one.flatMap airWays
  one ++ two ++ two.flatMap airWays

/-- In the third he is past `$A5`, and the next takes him past `$A2`. -/
theorem lifts_ok : ∀ a ∈ lifts, a = f1 ∨ a ∈ s1 ∨ a ∈ airWays f1 ∨ (∃ z ∈ s1, a ∈ airWays z) ∨
    a.p < 0xA500 ∧ (airHigh a = true → a.p + a.w < 0xA200) := by
  have third : ∀ a ∈ ((f1 :: s1).flatMap airWays).flatMap airWays, a.p < 0xA500 ∧ (airHigh a = true → a.p + a.w < 0xA200) := by native_decide
  intro a h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · obtain ⟨z, hz, h⟩ := List.mem_flatMap.1 h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl ⟨z, hz, h⟩)))
  · exact .inr (.inr (.inr (.inr (third a h))))

/-- He stands on the floor in front of the base block. -/
structure Stands (c : Foot) : Prop where
  sane : Sane c.x
  fair : Fair c.air
  state : c.st = 0
  row : c.air.p &&& 0xF00 = 0
  still : c.air.w = 0
  floor : 0xB000 ≤ c.air.p ∧ c.air.p < 0xB100
  place : c.p < 807168

theorem front {p : Int} (h : p < 807168) : beside (p / 16) = true := by
  unfold beside; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

theorem Stands.from {c : Foot} (h : Stands c) : From c := by
  have w : c.air.w < 0x8000 := by rw [h.still]; decide
  refine ⟨⟨⟨h.sane, .inr ⟨.floor, ⟨h.state, h.floor.1, h.floor.2, w⟩, .inl (Round.beside_loose (front h.place) (.inl rfl))⟩⟩,
    ⟨h.fair, fun _ => h.row, fun n => absurd h.state n, .inr ⟨h.state, h.floor⟩⟩⟩, fun _ up => (u16_absurd w up).elim⟩

/-- A frame keeps `From`. -/
theorem From.next {s s' : Spot} (h : From s.foot) (g : Goes s s') : From s'.foot := by
  obtain ⟨_, is⟩ := h.placed.row
  exact ⟨Round.next h.inv g.walks, h.quick.next h.inv.2 is g⟩

theorem From.path {w : Nat → Spot} (h : From (w 0).foot) {n : Nat} (path : ∀ i, i < n → Goes (w i) (w (i + 1))) : From (w n).foot := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih fun i hi => path i (by omega)).next (path n (by omega))

/-! ## In a RAM -/

/-- **Named hypothesis 1.** He is not in the floor: in the air he is above `$B0`, and what he stands on is not below the floor. From pixel 3056 to the castle the floor has no
hole and lies at `$B0`, and he comes at most 4 pixels into it before he lands (`Fair.short`). -/
structure Grounded (r : Ram) : Prop where
  air : r 0x1D ≠ 0 → (airOf r).p < 0xB000
  floor : r 0x1D = 0 → (airOf r).p < 0xB100

/-- He is on his way up at height `$A2` or more. -/
def Rising (r : Ram) : Prop := r 0x1D ≠ 0 ∧ 0x8000 ≤ (airOf r).w ∧ 0xA200 ≤ (airOf r).p

/-- **Named hypothesis 2, asked for when he is `Rising`.** He jumped off the floor at most three frames ago. Before pixel 3150 it is enough that his height and speed are of
such a jump; behind it the frames themselves are asked for, or `From` at one of them. There is nothing else there that sends him up: a stomp needs an enemy, and the last
blocks of the stairs end at pixel 3040. -/
def Sprung (r : Ram) : Prop :=
  (placeR r < 3150 * 256 ∧ airOf r ∈ lifts) ∨
    ∃ (w : Nat → Spot) (k : Nat), From (w 0).foot ∧ (∀ i, i < k → Goes (w i) (w (i + 1))) ∧ (w k).foot = footOf r

/-- `Sprung` from the ROM's frames. -/
theorem Sprung.of_frames {w p : Nat → Ram} {k : Nat} {r : Ram} (start : From (footOf (w 0))) (path : ∀ i, i < k → Frame (w i) (p i) (w (i + 1)) ∧ NearPole (p i))
    (e : footOf (w k) = footOf r) : Sprung r :=
  .inr ⟨fun i => spotOf (w i), k, start, frames_path start.inv path, e⟩

/-- **The start of the count**, `From` from the RAM. -/
theorem from_ram {r : Ram} (a : Falling.Airy r) (sane : Sane (readX r)) (place : placeR r < 807168) (g : Grounded r) (up : Rising r → Sprung r) :
    From (footOf r) := by
  have front := front place
  have deep : (airOf r).p < 0xB000 ∨ r 0x1D = 0 ∧ 0xB000 ≤ (airOf r).p ∧ (airOf r).p < 0xB100 := by
    rcases u16_split (airOf r).p 0xB000 with h | h
    · exact .inl h
    · by_cases s : r 0x1D = 0
      · exact .inr ⟨s, h, g.floor s⟩
      · exact .inl (g.air s)
  have level : Level (footOf r) := ⟨a.fair, fun s => (a.row s).1, fun _ _ _ _ => front, deep⟩
  -- the rest is `Inv` and `Quick`
  suffices k : ((airOf r).p < 0xA500 ∨ ∃ t, Is (footOf r) t ∧ Round.Good (Round.seen (footOf r) t)) ∧ Quick (footOf r) from ⟨⟨⟨sane, k.1⟩, level⟩, k.2⟩
  by_cases s : r 0x1D = 0
  · obtain ⟨row, w0⟩ := a.row s
    have w : (airOf r).w < 0x8000 := by rw [w0]; decide
    refine ⟨?_, fun _ u => (u16_absurd w u).elim⟩
    rcases u16_split (airOf r).p 0xA500 with h | h
    · exact .inl h
    · have f := deep.elim (fun k => (row_a5 row h k).elim) (·.2)
      exact .inr ⟨.floor, ⟨s, f.1, f.2, w⟩, .inl (Round.beside_loose front (.inl rfl))⟩
  have low : (airOf r).p < 0xB000 := g.air s
  by_cases w : (airOf r).w < 0x8000
  · refine ⟨?_, fun _ u => (u16_absurd w u).elim⟩
    rcases u16_split (airOf r).p 0xA500 with h | h
    · exact .inl h
    · exact .inr ⟨.falls, ⟨s, h, low, w⟩, .inl (Round.beside_loose front (.inr rfl))⟩
  have w := u16_dn w
  rcases u16_split (airOf r).p 0xA200 with h | h
  · exact ⟨.inl (u16_a2 h), fun _ _ hi => high_next w hi h⟩
  rcases up ⟨s, w, h⟩ with ⟨near, l⟩ | ⟨v, k, st, path, e⟩
  · have loose (t : Smb.Exec.PoleBase.Mode) (ht : t = .f1 ∨ t = .s1) : Round.Good (Round.seen (footOf r) t) :=
      .inl (Round.far_loose (.inl (by show placeR r / 16 < 3150 * 16; omega)))
    obtain ⟨⟨h1, _, _⟩, H2, H3⟩ := heights
    rcases lifts_ok _ l with e | e | e | ⟨z, hz, e⟩ | e
    · exact ⟨.inr ⟨.f1, ⟨s, e⟩, loose .f1 (.inl rfl)⟩, fun lt => (u16_absurd lt (u16_a5 (by show 0xA800 ≤ (airOf r).p; rw [e]; exact h1))).elim⟩
    · exact ⟨.inr ⟨.s1, ⟨s, e⟩, loose .s1 (.inr rfl)⟩, fun lt => (u16_absurd lt (u16_a5 (H3 _ e).1.1)).elim⟩
    · exact ⟨.inr ⟨.f2, ⟨s, e⟩, .inl rfl⟩, fun lt => (u16_absurd lt (H2 _ e).1).elim⟩
    · exact ⟨.inr ⟨.s2, ⟨s, z, hz, e⟩, .inl rfl⟩, fun lt => (u16_absurd lt (u16_a5 ((H3 z hz).2 _ e).1)).elim⟩
    · exact ⟨.inl e.1, fun _ _ => e.2⟩
  · have f := st.path path
    rw [e] at f
    exact ⟨f.inv.1.2, f.quick⟩

/-! ## The place and the frame's cells -/

theorem place_word (a : HC) (i : 4 ≤ a.D ∧ a.D ≤ 236) (world : a.L < 0xFF00) : q32 a = at32 a := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [q32, at32, HC.L, HC.P, HC.D, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

/-- Between the screen's edges `pace` is his place. -/
theorem pace_place {r : Ram} (i : Inside r) (world : (hc r).L < 0xFF00) : (pace r : Int) = placeR r := by
  unfold pace; rw [place_word _ i world]; exact at32_place r

/-- `Moves` in the area by the pole: what is left to say is that he is on the screen, and not at its edges. -/
theorem Moves.of {r : Ram} (m : near.Mem r) (h : Hale r) (a : Falling.Airy r) (e8 : r 0x0E = 8) (one : r 0xB5 = 1) (i : Inside r) (world : (hc r).L < 0xFF00) :
    Moves r := by
  have c {a : UInt16} {v : UInt8} (k : (gAt near.G a).sub (.set [v]) = true) : r a = v := by simpa [Smb.Abs.VS.mem] using Smb.Abs.VS.sub_sound k (m.glob a)
  have e1 : (gAt near.G 0x704).sub (.set [0]) = true := by native_decide
  have e2 : (gAt near.G 0x70E).sub (.set [0]) = true := by native_decide
  have e3 : (gAt near.G 0x74E).sub (.set [1]) = true := by native_decide
  exact ⟨⟨c e1, c e2⟩, e8, one, by rw [show r 0x74E = 1 from c e3]; decide, h.firm.falls, fun s => (a.row s).1, h.firm.speed, h.firm.edge, world, i⟩

#print axioms from_ram
#print axioms Moves.of
end Smb.Level.Surface.Soon
