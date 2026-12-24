import Smb.Level.Surface.LagClock
import Smb.Level.Surface.LagGrab
import Smb.Level.Surface.StageAt

/-!
# The tick of a grab: `Remains.late` and `Remains.small`

`grab_go`: his routine in that tick is a movement of `Lag`, from what he was in front of the tick to the state behind it, at pixel 3158 or further. So he has made 310 movements if the screen's edge is at `$B67`, and 308 if it
is at `$B6A` or before; and 298 if he has been hurt. `clocked_late`, `clocked_small`: the two fields, from `Clocked2`.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (readX)
open Smb.Level.Surface.Steer (pipe block Steered Caught)
open Smb.Level.Surface.Wide (Gait spotOf spotAt sore routine_lag routine_whole)
open Smb.Level.Play.Lag (Slow Course Go)

variable {n q m : Nat} {c c' : Plan.Core} {r s d : Ram}

/-- **His routine is a movement**, from the state in front of the tick. -/
theorem grab_go (b : Bare n q c) (play : Falling.Playing c.p.ram) (lock : c.p.ram 0x723 = 0) (G : Gait c.p.ram) (sa : Steered c.p.ram s) (mv : Steer.Moved s d) : ∃ t, Go (spotOf c.p.ram) (spotAt d 0) t := by
  obtain ⟨e8, z7, z⟩ := play
  have mem := b.roamed.entry.ram.mem
  have W := b.wide
  have wl := W.low; have wh := W.high
  have D := same_drift sa.same
  obtain ⟨a1, a2, a3⟩ := Wide.dist_drift D
  have rd := W.seen.read W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)
  have gs := D.hale W.hale
  have S : Play.Steer s := ⟨(sa.same _ (by decide)).trans z, gs.firm.edge, gs.firm.shown, gs.firm.speed, gs.firm.falls⟩
  have st : Play.Stepped s d := ⟨mv.same, sa.same.dry (Steer.mem_dry mem).1, fun _ => mv.agree⟩
  have wc : (hc s).L < 0xFF00 := by rw [a2]; exact UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)
  have lc : 16 ≤ (hc s).L.toNat := by rw [a2]; omega
  have ht : s 0x785 = lower (c.p.ram 0x785) := sa.ticks _ (by decide)
  have rc : s 0x785 = 0 → ((s 0x755).toNat : Int) ≤ Wide.dist s + 4 ∧ Wide.dist s ≤ (s 0x755).toNat + 4 := by
    intro t
    rw [sa.same 0x755 (by decide), a1]
    refine rd.resolve_left fun k => ?_
    rw [ht] at t
    have ne : c.p.ram 0x785 ≠ 0 := fun e => by rw [e] at k; exact absurd k (by decide)
    have := Wide.lower_nat ne
    rw [t] at this
    simp only [show (0 : UInt8).toNat = 0 from rfl] at this
    omega
  have down : (lower (c.p.ram 0x785)).toNat = (c.p.ram 0x785).toNat - 1 := by
    by_cases q : c.p.ram 0x785 = 0
    · rw [q]; rfl
    · have := Wide.lower_nat q; omega
  have t0 : s 0x785 = 0 ↔ (c.p.ram 0x785).toNat - 1 = 0 := by
    rw [ht, ← down]; exact ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.1 h⟩
  have xs : readX s = readX c.p.ram := by
    have e {i : UInt16} (hi : i ∈ [0x57, 0x705, 0x33, 0x45, 0x700, 0x703]) : s i = c.p.ram i := sa.same i (by revert i; decide)
    simp only [readX, e (i := 0x57) (by decide), e (i := 0x705) (by decide), e (i := 0x33) (by decide), e (i := 0x45) (by decide), e (i := 0x700) (by decide), e (i := 0x703) (by decide)]
  obtain ⟨_, t, go, _⟩ := routine_lag st S (.inl ((sa.same _ (by decide)).trans e8)) wc lc (routine_whole st S wc lc rc) (by unfold Gait; rw [xs]; exact G) ((sa.same _ (by decide)).trans lock)
    (k := (c.p.ram 0x785).toNat) (k' := 0) (fun k h => by have := t0.1 h; omega) (fun k => t0.2 (by omega)) (by omega)
  rw [a3, a2, xs] at go
  exact ⟨t, go⟩

/-- **The movements up to the grab**, this one with them. -/
theorem grab_moves {C : Course} (hw : C.wall = 3060) (b : Bare n q c) (play : Falling.Playing c.p.ram) (lock : c.p.ram 0x723 = 0) (G : Gait c.p.ram) (l : Slow C block m (spotOf c.p.ram))
    (k : Caught c.p.ram r) (on : r 0x0E = 4 ∨ r 0x0E = 5) : ∃ a : Lag.Spot, Slow C block (m + 1) a ∧ a.l = (hc r).L.toNat ∧ 256 * 3158 ≤ a.x := by
  obtain ⟨s, d, sa, mv, p, e1, e2⟩ := k on
  obtain ⟨t, g⟩ := grab_go b play lock G sa mv
  have e : (hc r).L = (hc d).L := by simp only [hc, HC.L, e1, e2]
  exact ⟨_, l.tick (by rw [hw]; decide) g (.inl rfl), by rw [e]; rfl, by show (256 * 3158 : Int) ≤ placeR d; omega⟩

/-! ## The two fields -/

/-- **`Caught`, from the common class.** -/
theorem Path.caught (hq : q < 1416) (b : Base q c) (h : Path n q c) (t : Tick oneOne c 1 c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : Caught c.p.ram c'.p.ram ∧ 807808 ≤ placeR c.p.ram := by
  have hn : n ≤ 401 := by have := h.few hq; omega
  have lo := h.reach hn b.1 t on
  refine ⟨Steer.caught_tick hn h.roamed.entry ⟨h.play.mode, h.play.freeze, h.play.size⟩ h.quiet (h.fitE (h.charted b).ground) h.roamed.herd (fun near => ?_) (by omega) h.way.left t, lo⟩
  have d := (h.wide.dist (by decide)).2.1
  have p := Wide.place_px c.p.ram
  have e := screen_left c.p.ram
  exact Tend.straight_of_map h.laid.opened h.laid.timely.keel (by rw [e]; show 2864 ≤ _; omega)

/-- **`Remains.late`.** -/
theorem clocked_late (hq : q < 1416) (b : Base q c) (s : Clocked2 q c) (h : Path n q c) (t : Tick oneOne c 1 c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) (edge : (hc c'.p.ram).L ≤ 0xB6A) :
    Late 1349 1306 (q + 1) c'.p.ram ∨ 0xB68 ≤ (hc c'.p.ram).L ∧ Late 1324 1281 (q + 1) c'.p.ram := by
  obtain ⟨k, lo⟩ := h.caught hq b t on
  have B := h.toHim.bare
  have edge := UInt16.le_iff_toNat_le.1 edge
  rw [show (0xB6A : UInt16).toNat = 0xB6A from rfl] at edge
  obtain ⟨m, ⟨l, P⟩ | ⟨⟨e8, z6⟩, ⟨G, l⟩, T⟩⟩ := s.1
  · -- he may have been hurt
    obtain ⟨G, P⟩ := P
    obtain ⟨_, x⟩ := P.resolve_right fun k => absurd (k.1.symm.trans h.play.mode) (by decide)
    have far : 294 ≤ m + 1 := by
      rcases x with x | ⟨_, x⟩
      · obtain ⟨a, y, e, p⟩ := grab_moves (C := pipe) rfl B h.play h.way.lock G x k on
        have := Steer.late_near y (by rw [e]; omega) p; omega
      · obtain ⟨a, y, e, p⟩ := grab_moves (C := sore) rfl B h.play h.way.lock G x k on
        have := y.late sore_ok (by rw [e]; omega) p; omega
    exact .inl (.inl (by omega))
  · obtain ⟨a, y, e, p⟩ := grab_moves (C := pipe) rfl B h.play h.way.lock G l k on
    have on' := bare_plays B (by omega) (by unfold Leaves; rw [e8]; decide) t
    have near := Steer.late_near y (by rw [e]; omega) p
    have T' : Tied (996 + m + 1) 19 10043 (q + 1) c'.p.ram := by
      refine (Area.tied last_fits B.entry B.untouched.timer (by unfold Busy; rw [e8]; decide) B.untouched.task h.play.freeze (B.hundred (by omega)) T t on').resolve_right fun ⟨u, _⟩ => ?_
      have W := h.wide
      have hs := W.high
      have el := screen_left c.p.ram
      have x := Grip.last_whole (p := 3162) (by decide) B.entry W e8 h.play.freeze h.play.size h.way.lock B.untouched.task (by have := h.way.left; omega) (h.laid.far W (by show 807040 ≤ _; omega))
      rcases (x.2 1 c' t).2.2 with ⟨a, b, _⟩ | g
      · exact on.elim a b
      · have g := g.count; rw [u] at g
        exact absurd g (by generalize c.p.ram 9 = u; bv_decide)
    by_cases w : (hc c'.p.ram).L.toNat ≤ 0xB67
    · have := Steer.late_far y (by rw [e]; omega) p
      exact .inl (.inr (T'.mono (by omega) (Nat.le_refl _)))
    · exact .inr ⟨UInt16.le_iff_toNat_le.2 (by show 0xB68 ≤ _; omega), .inr (T'.mono (by omega) (Nat.le_refl _))⟩

/-- **`Remains.small`.** -/
theorem clocked_small (hq : q < 1416) (b : Base q c) (s : Clocked2 q c) (h : Path n q c) (t : Tick oneOne c 1 c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : c'.p.ram 0x77F ≤ 0x14 := by
  have lo := h.reach (by have := h.few hq; omega) b.1 t on
  have B := h.toHim.bare
  have e8 := h.play.mode
  have on' := bare_plays B (by omega) (by unfold Leaves; rw [e8]; decide) t
  obtain ⟨w, x, l⟩ := s.2
  have w0 : w = 0 := l.elim id fun l => by
    rcases l with ⟨_, l⟩ | ⟨⟨k, _⟩, _⟩
    · split at l <;> omega
    · rw [e8] at k; exact absurd k (by decide)
  subst w0
  cases (Area.clock_tick last_fits B.entry B.untouched.timer.toTimed B.untouched.task (by rw [e8]; decide) (tick_of main_spec t) on').2 with
  | paused a _ => exact (x.same a).done
  | frozen a _ => exact (x.same a).done
  | moved a => exact (x.tick a).done

#print axioms clocked_late
#print axioms clocked_small
end Smb.Level.Surface.Common
