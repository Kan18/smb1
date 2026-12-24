import Smb.Level.Pipe.WideArea

/-! # The first 31 frames of play, from any first control: the checks of the frame's parts -/
namespace Smb.Level.Pipe.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride

/-- The mode, with the frame counter. -/
def counting (m : Follow) : Follow := { m with held := 0x09 :: m.held }

/-- A paused run is kept apart from the others. -/
def launchHeadHints : String := launchHints ++ "
track 776
splitcr 776 80f0 8178
"

set_option maxRecDepth 100000 in
theorem launch_start : launchA.startOk ((counting launch0).cells ++ normalStart.map (·.1)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem launch_head : launchA.tripOk launchHeadHints (some launchLast) none (counting launch0) [(.must, pauseCut launchA.G, counting launch0),
    (.gate, incCut launchA.G, counting launch0), (.must, launchMove, counting launch1), (.opt, launchLand, counting launch2)]
    [gateBox normalStart] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem launch_tail : launchA.tripOk launchTailHints none none (counting launch3) [(.must, launchTimer, counting launch3)] launchLast.2 [] = true := by native_decide
theorem launch_within : (((counting launch0).cells ++ normalStart.map (·.1)).all ((counting launch0).cells ++ normalStart.map (·.1)).contains) = true := by native_decide
theorem launch_low : (gAt launchA.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem launch_tally : launchA.puts [(0x09, .top)] = true := by native_decide
theorem launch_ext : launchA.ext.size = 0 := by native_decide

/-- The timer between two ticks. -/
theorem launch_stand : launchA.stretchOk launchHints 0xAF35 0xAF38 0xF9 [(0x787, span 1 255)] [(0x1F8, 0x1F9)] = true := by native_decide
/-- A tick, when the clock shows 300 or more. -/
theorem launch_tick : launchA.stretchOk launchHints 0xAF35 0xAF38 0xF9 [(0x787, .set [0]), (0x7F8, .set [3, 4])] timerRanges = true := by
  native_decide

/-! ## The wider area for the movement -/

theorem launchB_limits : launchB.limitsOk = true := by native_decide
theorem launch_wider : launchA.widensTo launchB = true := by native_decide
theorem launch_blank : launchA.widensTo blank = true := by native_decide

/-- Where `launchA` is narrower than `launchB`. -/
def narrow : Cells := [(0x6D, .set [0]), (0x86, span 0 0x4F), (0xB5, .set [1]), (0xCE, span 0x15 0xB4), (0x3AD, span 0 0x4F), (0x714, .set [0]),
  (0x71A, .set [0]), (0x71B, .set [0]), (0x71C, .set [0]), (0x71D, .set [0xFF]), (0x73D, .set [0]), (0x73F, .set [0])]

theorem narrow_ok : (List.range 0x800).all (fun n => (gAt launchB.G n.toUInt16).sub (gAt launchA.G n.toUInt16) ||
    narrow.any fun d => d.1 == n.toUInt16 && d.2.sub (gAt launchA.G n.toUInt16)) = true := by native_decide

theorem launchA_size : launchA.G.size ≤ 0x800 := by native_decide

theorem span_mem {a b : Nat} (hb : b < 256) {u : UInt8} : (span a b).mem u = true ↔ a ≤ u.toNat ∧ u.toNat ≤ b := by
  simp only [span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : (a + i).toUInt8.toNat = a + i := by
      show (UInt8.ofNat (a + i)).toNat = _
      rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩

/-- What the area's sets say of the state at his routine. -/
def openCells : Cells := [(0x6D, .set [0]), (0x71A, .set [0]), (0x71C, .set [0]), (0x71B, .set [0]), (0x71D, .set [0xFF]), (0x3A1, .set [0]),
  (0x755, span 0 0x4F), (0x754, .set [1]), (0x490, .set [0xFF]), (0x74E, .set [1]), (0x73D, .set [0]), (0x73F, .set [0]), (0x725, .set [1]),
  (0x726, .set [8]), (0x71F, .set [0]), (0x72C, .set [10]), (0x747, .set [0]), (0x756, .set [0]), (0x770, .set [1]), (0x0E, .set [8])]
theorem open_ok : openCells.all (fun d => (gAt launchA.G d.1).sub d.2) = true := by native_decide

theorem open_mem {r : Ram} (m : launchA.Mem r) {d : UInt16 × VS} (h : d ∈ openCells) : d.2.mem (r d.1) = true :=
  VS.sub_sound (List.all_eq_true.1 open_ok d h) (m.glob _)
theorem open_one {r : Ram} (m : launchA.Mem r) (a : UInt16) (u : UInt8) (h : (a, VS.set [u]) ∈ openCells := by simp [openCells]) : r a = u := by
  simpa [VS.mem] using open_mem m h

theorem with_sets {A : Area} {g : Global} {r : Ram} (m : ({ A with G := g } : Area).Mem r) (h : ∀ a, (gAt A.G a).mem (r a) = true) : A.Mem r :=
  ⟨m.base, h, m.rel⟩
theorem with_spec (A : Area) (g : Global) : ({ A with G := g } : Area).spec = A.spec := rfl
theorem launch_spec : launchB.spec = launchA.spec := with_spec launchA _

/-- Off the movement's cells and the narrow ones, `launchB`'s condition is `launchA`'s. -/
theorem launch_narrow {r : Ram} (m : launchB.Mem r) (h : ∀ d ∈ narrow, d.2.mem (r d.1) = true) : launchA.Mem r := by
  refine with_sets (g := launchB.G) m fun a => ?_
  by_cases ha : a < 0x800
  · have k := List.all_eq_true.1 narrow_ok a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 ha))
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, Bool.or_eq_true, List.any_eq_true] at k
    rcases k with k | ⟨d, hd, k⟩
    · exact VS.sub_sound k (m.glob a)
    · simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨k1, k2⟩ := k
      subst k1; exact VS.sub_sound k2 (h d hd)
  · have : ¬ a.toNat < launchA.G.size := fun h => ha (UInt16.lt_iff_toNat_lt.2 (Nat.lt_of_lt_of_le h launchA_size))
    have e : gAt launchA.G a = .top := by
      unfold gAt; simp [this]
    rw [e]; rfl


end Smb.Level.Pipe.Wide
