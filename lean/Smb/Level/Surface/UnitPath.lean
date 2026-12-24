import Smb.Level.Surface.UnitFrame

/-!
# The first half of a frame by the pole is a step of the paths

`steer_path`: `steer_frame` with everything asked of the state before the frame (`Comes`). At the enemies he has made a step `Round.Walks`, or he holds the pole
(`$0E` = 4, `$1D` = 3) at height `$A4` or higher up.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Bound.Opening33 (X stopped readX)

/-- **What is asked of the state between two frames.** -/
structure Comes (r : Ram) : Prop where
  inv : Round.Inv (footOf r) ∧ Level (footOf r)
  ground : Ground r
  screen : r 0xB5 = 1
  land : r 0x74E ≠ 0
  falls : Fall.Falls r
  high : r 0x1D ≠ 0 → airHigh (airOf r) = true ∧ ((airOf r).w < 0x8000 → (airOf r).w < 0x7000)
  row : r 0x1D = 0 → 0x500 ≤ (airOf r).p
  speed : speedOk (r 0x57) = true
  edge : Stride.edge (hc r) = true
  world : (hc r).L < 0xFF00
  inside : Inside r
  /-- Pixels 3139 to 3183: behind his routine he is between 3136 and 3186. -/
  place : 3139 * 256 ≤ placeR r ∧ placeR r < 3184 * 256

variable {r s q : Ram}

theorem Same.steady (h : Same r s) (c : Comes r) (size : r 0x70B = 0) : Steady s := by
  have st : s 0x1D = 0 ∨ s 0x1D = 1 ∨ s 0x1D = 2 := by rw [h _ (by decide)]; exact c.falls.state
  refine ⟨st, Fall.walks (h.dry c.ground.dry) ⟨?_, st⟩ ((h _ (by decide)).trans size)⟩
  rw [h 0x9F (by decide), h 0x433 (by decide), h 0x70A (by decide)]; exact c.falls.speed

private theorem place_px {q : Ram} (a : 3136 * 256 ≤ placeR q) (b : placeR q < 3187 * 256) : q 0x6D = 0x0C ∧ 0x40 ≤ q 0x86 ∧ q 0x86 < 0x73 := by
  unfold placeR at a b
  have h1 := (q 0x6D).toNat_lt; have h2 := (q 0x86).toNat_lt; have h3 := (q 0x400).toNat_lt
  refine ⟨UInt8.toNat_inj.1 ?_, UInt8.le_iff_toNat_le.2 ?_, UInt8.lt_iff_toNat_lt.2 ?_⟩
  · show (q 0x6D).toNat = 12; omega
  · show 64 ≤ (q 0x86).toNat; omega
  · show (q 0x86).toNat < 115; omega

/-- **The movement on a path**, and what the collision asks. -/
theorem Moved.step (h : Moved s q) (e : Same r s) (c : Comes r) :
    Site q ∧ Soft4 q ∧ ∃ y : X, readX q = stopped y y.v ∧ Round.Treads (footOf r) y (placeR q) (airOf q) := by
  have g := e.ground c.ground
  have one : s 0xB5 = 1 := (e _ (by decide)).trans c.screen
  have st : s 0x1D = 0 ∨ s 0x1D = 1 ∨ s 0x1D = 2 := by rw [e _ (by decide)]; exact c.falls.state
  have hi : s 0x1D ≠ 0 → airHigh (airOf s) = true ∧ ((airOf s).w < 0x8000 → (airOf s).w < 0x7000) := by
    rw [e _ (by decide), e.airOf]; exact c.high
  have row : s 0x1D = 0 → 0x500 ≤ (airOf s).p := by rw [e _ (by decide), e.airOf]; exact c.row
  have sp : speedOk (s 0x57) = true := by rw [e _ (by decide)]; exact c.speed
  have ed : Stride.edge (hc s) = true := by rw [e.edge]; exact c.edge
  have wo : (hc s).L < 0xFF00 := by rw [e.left]; exact c.world
  obtain ⟨y, hx, mv⟩ := treads_move g.dry g.engine one (by rw [e _ (by decide)]; exact c.land) st hi row sp ed wo (e.inside c.inside)
  have pl := (place_move g.dry.spring sp ed wo (e.inside c.inside)).2.1
  have sz := (sv_16 _ (Stride.speed_ok (r := s) sp)).2.1
  have a (i : UInt16) (m : Mcell i = true) : q i = moveRam s i := h.agree i m
  have x : readX q = readX (moveRam s) := by
    unfold Smb.Bound.Opening33.readX
    rw [a 0x57 (by decide), a 0x705 (by decide), a 0x33 (by decide), a 0x45 (by decide), a 0x700 (by decide), a 0x703 (by decide)]
  have p : placeR q = placeR (moveRam s) := by unfold placeR; rw [a 0x6D (by decide), a 0x86 (by decide), a 0x400 (by decide)]
  have v : airOf q = airOf (moveRam s) := airOf_congr fun i hi => a i (by revert i; decide)
  have p0 : placeR s = placeR r := congrArg Foot.p e.foot
  rw [← x] at hx
  rw [← p, ← v, e.foot] at mv
  obtain ⟨page, x1, x2⟩ := place_px (q := q) (by have := c.place; omega) (by have := c.place; omega)
  have si := h.site g ((a _ (by decide)).trans (air_move g.dry g.engine one st (fun k => (hi k).1) row).1) page x1 x2
  exact ⟨si, soft_of c.inv si mv, y, hx, mv⟩

/-- He made a step of the paths, or he holds the pole. -/
def Stepped (r e : Ram) : Prop := Round.Walks (footOf r) (footOf e) ∨ (e 0x0E = 4 ∧ e 0x1D = 3 ∧ e 0xCE ≤ 0xA4)

theorem Struck.stepped {e : Ram} (h : Struck r e) (c : Comes r) : Stepped r e := by
  obtain ⟨s, q, v, h1, h2, h3, h4⟩ := h.his
  obtain ⟨si, _, y, hx, mv⟩ := h2.step h1.same c
  have f : footOf e = footOf v := (of_all h4).foot
  cases h3 with
  | free _ k => left; rw [f, foot_same k]; exact walks c.inv si hx mv
  | pole on k =>
    obtain ⟨a, b, ea, eb, d⟩ := k
    right
    refine ⟨(h4 _ (by decide)).trans (by rw [← eb]; exact d.routine), (h4 _ (by decide)).trans (by rw [← eb]; exact d.state), ?_⟩
    rw [h4 _ (by decide), ← eb, d.height, ea]; exact on.high c.inv si mv

/-- **A frame of normal control by the pole, up to the enemies.** -/
theorem steer_path {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (st : Has stSteer c.p.ram) (k : Comes c.p.ram) :
    Thru late.spec [] c fun c' => Halted c.p.ram c' ∨ (Reached c.p.ram c' ∧ Stepped c.p.ram c'.p.ram) := by
  have size : c.p.ram 0x70B = 0 := by simpa [VS.mem] using st (0x70B, .set [0]) (by simp [stSteer])
  refine (steer_frame h hf h2 m st (fun s a => a.same.steady k size) fun s q a b => ?_).mono fun c' x => ?_
  · obtain ⟨u, v, _⟩ := b.step a.same k; exact ⟨u, v⟩
  · exact x.imp_right fun x => ⟨x, x.struck.stepped k⟩

#print axioms steer_path
end Smb.Level.Surface.Steer
