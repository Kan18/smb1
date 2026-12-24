import Smb.Level.Surface.LagFrame
import Smb.Level.Surface.LagWalls
import Smb.Level.Surface.LagLate
import Smb.Level.Play.LagRest
import Smb.Level.Surface.CommonSet

/-!
# Who has the screen far behind him comes late: one tick from the common class

`lag_start`: at the exit pipe `Gait` holds, and `Slow` with 0 movements. `lag_tick`: a tick from `Path` into normal control keeps `Gait`; it is paused and leaves `Slow` with the same number, or it is a movement and `Slow`
goes on with one more. The map comes in by name, as `Charted`: `Given.charts` provides it.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (readX)
open Smb.Level.Surface.Steer (pipe block pipe_start)
open Smb.Level.Surface.Wide (Gait spotOf Walls same_place slow_frame frame_whole)
open Smb.Level.Play.Lag (Slow Stuck Course Halt spotX still_owes law_still)

variable {n q m k : Nat} {c c' : Plan.Core} {r r' : Ram}

/-- **At the exit pipe.** -/
theorem lag_start (h : Risen c) : Gait c.p.ram ∧ Slow pipe block 0 (spotOf c.p.ram) := by
  have x : readX c.p.ram = ⟨0, 0, 1, 0, 0, 0⟩ := by
    unfold readX
    rw [h.is (a := 0x57) (v := 0) (by simp), h.is (a := 0x705) (v := 0) (by simp), h.is (a := 0x33) (v := 1) (by simp), h.is (a := 0x45) (v := 0) (by simp), h.is (a := 0x700) (v := 0) (by simp),
      h.is (a := 0x703) (v := 0) (by simp)]
  have l : (hc c.p.ram).L.toNat = 2560 := by
    simp only [HC.L, hc, h.is (a := 0x71A) (v := 0x0A) (by simp), h.is (a := 0x71C) (v := 0) (by simp)]; decide
  refine ⟨by unfold Gait; rw [x]; decide, ?_⟩
  unfold spotOf
  rw [x, l, h.place, h.is (a := 0x785) (v := 0) (by simp)]
  exact pipe_start

/-- The numbers are those of nine cells. -/
theorem spot_same (h : ∀ i ∈ ([0x6D, 0x86, 0x400, 0x71A, 0x71C, 0x785, 0x57, 0x705, 0x33, 0x45, 0x700, 0x703] : List UInt16), r' i = r i) : spotOf r' = spotOf r ∧ (Gait r → Gait r') := by
  have x : readX r' = readX r := by
    simp only [readX, h 0x57 (by decide), h 0x705 (by decide), h 0x33 (by decide), h 0x45 (by decide), h 0x700 (by decide), h 0x703 (by decide)]
  have p : placeR r' = placeR r := by unfold placeR; rw [h 0x6D (by decide), h 0x86 (by decide), h 0x400 (by decide)]
  have l : (hc r').L = (hc r).L := by simp only [hc, HC.L, h 0x71A (by decide), h 0x71C (by decide)]
  exact ⟨by unfold spotOf; rw [x, p, l, h 0x785 (by decide)], fun g => by unfold Gait at *; rw [x]; exact g⟩

/-- **A paused frame** leaves the numbers as they are, but for a stop. -/
theorem lag_still {C : Course} {P : Int} (s : SightStill r r') (G : Gait r) (l : Slow C P m (spotOf r)) : Gait r' ∧ Slow C P m (spotOf r') := by
  have d := s.still.drift
  have own {i : UInt16} (hi : i ∈ mine) : r' i = r i := d.own i hi
  rcases d.speed with v | v
  · obtain ⟨e, g⟩ := spot_same (r := r) (r' := r') fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact v | exact s.side | exact own (by decide)
    exact ⟨g G, by rw [e]; exact l⟩
  · have x : readX r' = Lag.still (readX r) := by
      simp only [readX, v, own (i := 0x705) (by decide), own (i := 0x33) (by decide), own (i := 0x45) (by decide), own (i := 0x700) (by decide), own (i := 0x703) (by decide)]; rfl
    have p : placeR r' = placeR r := (Wide.dist_drift d).2.2
    have e : (hc r').L = (hc r).L := by simp only [hc, HC.L, own (i := 0x71A) (by decide), own (i := 0x71C) (by decide)]
    refine ⟨by unfold Gait; rw [x]; exact (law_still _ G).1, l.halt ?_⟩
    unfold spotOf; rw [x, p, e, s.side]
    exact still_owes G

/-- `Same` leaves his cells alone. -/
theorem same_drift {s : Ram} (h : Steer.Same r s) : Play.Drift r s :=
  ⟨fun a ha => h a (by revert a; decide), .inl (h _ (by decide)), fun d hd => .inl (h _ (by revert d; decide))⟩

/-- **One tick in normal control**, for any course with the wall of `pipe`. -/
theorem lag_tick {C : Course} (hw : C.wall = 3060) (h : Path n q c) (hn : n ≤ 5000) (K : Charted c.p.ram) (t : Tick oneOne c k c') (e8 : c'.p.ram 0x0E = 8) (G : Gait c.p.ram) (l : Slow C block m (spotOf c.p.ram)) :
    Gait c'.p.ram ∧ (SightStill c.p.ram c'.p.ram ∧ Slow C block m (spotOf c'.p.ram) ∨ SightMove c.p.ram c'.p.ram ∧ Slow C block (m + 1) (spotOf c'.p.ram)) := by
  rcases h.sights t e8 with s | s
  · exact (lag_still s G l).imp id fun u => .inl ⟨s, u⟩
  · have W := h.wide
    have wl := W.low; have wh := W.high
    have world : (hc c.p.ram).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)
    have rd := W.seen.read W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)
    have run (w : ∀ a d, Wide.Between c.p.ram c'.p.ram a d → Walls C.wall block (placeR d) c'.p.ram) := slow_frame (C := C) (P := block) (by rw [hw]; decide) s.toSeeCore W.hale h.play.size h.play.mode world (by omega) rd G h.way.lock w l
    by_cases lo : placeR c.p.ram < 770432
    · obtain ⟨_, a, d, R, ⟨_, _, pa⟩, _, _, _, _, _, k⟩ := frame_whole s.toSeeCore W.hale h.play.size h.play.mode world (by omega) rd
      have := R.right
      have : placeR c'.p.ram < 778496 := by rcases k with k | k <;> omega
      obtain ⟨g, u⟩ := run fun _ _ _ => .inr (.inl (by rw [hw]; omega))
      exact ⟨g, .inr ⟨s, u⟩⟩
    have f := h.toFree.fitE K.ground
    have lo : 770432 ≤ placeR c.p.ram := by omega
    rcases Arcs.walls_tick hn h.roamed.entry h.toFree.sound f h.roamed.herd K.hills K.cleared lo h.way.left (K.ways lo) k c' t e8 with same | far | ⟨a, b, sa, mv, w, mk⟩
    · obtain ⟨e, g⟩ := spot_same (r := c.p.ram) (r' := c'.p.ram) fun i hi => same i (by revert i; decide)
      exact ⟨g G, .inr ⟨s, by rw [e]; exact l.mono (by omega)⟩⟩
    · obtain ⟨g, u⟩ := run fun _ _ _ => .inr (.inl (by rw [hw]; have far := far; omega))
      exact ⟨g, .inr ⟨s, u⟩⟩
    · obtain ⟨g, u⟩ := run fun x d B => by
        have mem := h.roamed.entry.ram.mem
        have gx := B.ready.drift.hale W.hale
        have dx : Play.Steer x := ⟨(B.ready.keep _ (by decide)).trans h.play.size, gx.firm.edge, gx.firm.shown, gx.firm.speed, gx.firm.falls⟩
        have ga := (same_drift sa.same).hale W.hale
        have da : Play.Steer a := ⟨(sa.same _ (by decide)).trans h.play.size, ga.firm.edge, ga.firm.shown, ga.firm.speed, ga.firm.falls⟩
        have st : Play.Stepped a b := ⟨mv.same, sa.same.dry (Steer.mem_dry mem).1, fun _ => mv.agree⟩
        have xc : readX x = readX c.p.ram := by
          have e {i : UInt16} (hi : i ∈ mine) : x i = c.p.ram i := B.ready.drift.own i hi
          simp only [readX, B.ready.keep 0x57 (by decide), e (i := 0x705) (by decide), e (i := 0x33) (by decide), e (i := 0x45) (by decide), e (i := 0x700) (by decide), e (i := 0x703) (by decide)]
        have p : placeR b = placeR d := same_place B.step dx ((B.ready.keep _ (by decide)).trans h.play.mode) st da ((sa.same _ (by decide)).trans h.play.mode) (by unfold Gait; rw [xc]; exact G)
          (fun i hi => by
            rcases List.mem_append.1 hi with hi | hi
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl
              · exact (sa.same _ (by decide)).trans (B.ready.keep _ (by decide)).symm
              · exact (sa.same _ (by decide)).trans B.seen.symm
              · exact (sa.ticks _ (by decide)).trans B.side.symm
              · exact (sa.same _ (by decide)).trans B.lock.symm
            · exact ((same_drift sa.same).own i hi).trans (B.ready.drift.own i hi).symm)
          ((mk _ (by decide)).symm.trans (B.marks _ (by decide))) ((mk _ (by decide)).symm.trans (B.marks _ (by decide)))
        rw [← p]
        rcases w with w | ⟨w1, w2⟩
        · exact .inl w
        · refine .inr (.inr ⟨by show 256 * 3155 ≤ _; omega, fun e => ?_⟩)
          rcases w2 with w2 | w2
          · omega
          · exact w2.2
      exact ⟨g, .inr ⟨s, u⟩⟩

#print axioms lag_start
#print axioms lag_still
#print axioms lag_tick
end Smb.Level.Surface.Common
