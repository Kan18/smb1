import Smb.Level.Play.ClockStarts
import Smb.Level.Play.ClockDigits
import Smb.Level.Play.Stretch

/-!
# The cuts of a frame in which 1-1 is ending

The star flag's object is in one of the six enemy slots, `k`: its number `$31` at `$16+k`, its flag at `$F+k`, its height at
`$CF+k` and its timer at `$796+k`. `$746` is its task: 1 looks at the timer's last digit, 2 turns the timer into points, 3 raises
the flag, 4 waits for `$796+k`, and at 5 the level is left. Each cut is a `stretchJoint` with its check. The area is `passing`: the
clock's condition, without the instruction that leaves the level.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

abbrev Slot := Fin 6
def idOf (k : Slot) : UInt16 := 0x16 + k.val.toUInt16
def onOf (k : Slot) : UInt16 := 0x0F + k.val.toUInt16
def topOf (k : Slot) : UInt16 := 0xCF + k.val.toUInt16
def waitOf (k : Slot) : UInt16 := 0x796 + k.val.toUInt16
def allSlots : List Slot := List.finRange 6

/-- What a slot can hold besides the star flag. -/
def tame (k : Slot) : VS := if k.val = 5 then .set [0, 1, 0x16, 0x2E, 0x30] else .set [0, 1, 6, 0x16]

/-- The hints of these frames: the clock's, and a few cells more to follow. -/
def endHints : String := clockHints ++ "track e\ntrack 746\nsplitcr e b160 b1c8\nsplitcr e b2ca b2d0\nsplitcr e aef3 aef8\nsplita b2ec b2ec\ninline d365\nreads bced 0-8 1b 25-41 6d 75-a6 b5 ce d6-ee 132-14b 2a9 2fa-312 398 3a9 3e9-401 6bc 714 748 74e 753-754 756 75a 75e 770 79d 7d6-7ee 340\nreads bd9b 0-8 1b 29-41 75-a6 d6-ee 132-14b 2a9 2fa-312 398 3a9 3e9-401 748 74e 753 756 75a 75e 770 7d6-7ee 14 340\ntrack 796 79b\ntrack cf d4\ntrack 732\n"

def bytesFrom (a : Nat) (n : Nat) : List UInt8 := (List.range n).map fun i => (a + i).toUInt8

/-- A joint whose cut names another stack level for the solver. -/
def Joint.atLevel {A : Area} (j : Joint A) (s : UInt8) : Joint A where
  cut := { j.cut with root := s }
  eff := j.eff
  need := j.need
  sound := j.sound

/-! ## The call `$84C3` behind each slot's turn -/

/-- What `FloateyNumbersRoutine` may write, for any slot. -/
def floatWrites : List (UInt16 × UInt16) := [(0, 0), (2, 3), (0xFE, 0xFE), (0x110, 0x115), (0x11E, 0x131), (0x133, 0x139), (0x143, 0x143),
  (0x1F1, 0x1F9), (0x228, 0x237), (0x240, 0x24F), (0x258, 0x27F), (0x288, 0x297), (0x2A0, 0x2C7), (0x2D0, 0x2DF), (0x2E8, 0x2EF),
  (0x300, 0x33E), (0x75A, 0x75A), (0x7DD, 0x7E8)]
def floatPre (k : Slot) : Cells := [(0x08, .set [k.val.toUInt8]), (0x340, .set [0])]
def floatFam (k : Slot) : List Family := [⟨floatWrites, [⟨floatPre k, [[]]⟩]⟩]

theorem float_ok : allSlots.all (fun k => passing.familiesOk endHints (.set [k.val.toUInt8]) 0xAF08 0xAF0B 0xF9 (floatFam k)) = true := by native_decide
theorem float_fit : allSlots.all (fun k => familiesFit (floatFam k) floatWrites [[]]) = true := by native_decide

def floatJoint (k : Slot) : Joint passing :=
  stretchJoint passing (List.all_eq_true.1 float_ok k (List.mem_finRange k)) floatWrites (floatPre k) [[]]
    (List.all_eq_true.1 float_fit k (List.mem_finRange k)) (by decide)
    (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

/-! ## A power-up takes the sixth slot -/

def powerHints : String := endHints ++ "forkrel bc49 4\n"
def powerWrites : List (UInt16 × UInt16) := [(0x14, 0x14), (0x1B, 0x1B), (0x23, 0x23), (0x73, 0x73), (0x8C, 0x8C), (0xBB, 0xBB), (0xD4, 0xD4)]
def powerPost : Cells := [(0x14, .set [1]), (0x1B, .set [0x2E]), (0x23, .set [1])]
def powerFam : List Family := [⟨powerWrites, [⟨[(0x72C, .set [0x62])], [powerPost]⟩]⟩]
theorem power_ok : [0xEF, 0xF1].all (fun s => passing.familiesOk powerHints (.set [0, 1]) 0xBC49 0xBC66 s powerFam) = true := by native_decide

/-- The routine's own level is 4 above the level there; both are 2 higher in ordinary play. -/
def powerAt (s : UInt8) (h : s ∈ ([0xEF, 0xF1] : List UInt8)) : Joint passing :=
  (stretchJoint passing (List.all_eq_true.1 power_ok s h) powerWrites [(0x72C, .set [0x62])] [powerPost] (by native_decide) (by decide)
    (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩).atLevel (s + 4)

/-! ## The sixth slot, before a power-up can take it: `LDA $CE` at `$B15D` -/

def aliveFam : List Family := [⟨[], [⟨[], [[]]⟩]⟩]
theorem alive_ok : [0xF3, 0xF5, 0xF7].all (fun s => passing.familiesOk endHints .top 0xB15D 0xB15F s aliveFam) = true := by native_decide

def aliveAt (s : UInt8) (h : s ∈ ([0xF3, 0xF5, 0xF7] : List UInt8)) : Joint passing :=
  stretchJoint passing (List.all_eq_true.1 alive_ok s h) [] [] [[]] (by native_decide) (by decide)
    (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

/-! ## The star flag's tasks -/

/-- Task 2 with nothing left on the timer: `$746` goes to 3. -/
def emptyFam : List Family := [⟨[(0x746, 0x746)], [⟨(0x746, .set [2]) :: digitSets (.set [0]) (.set [0]) (.set [0]), [[(0x746, .set [3])]]⟩]⟩]
theorem empty_ok : allSlots.all (fun k => passing.familiesOk endHints (.set [k.val.toUInt8]) 0xD30E 0xD311 0xF7 emptyFam) = true := by native_decide

def emptyJoint (k : Slot) : Joint passing :=
  stretchJoint passing (List.all_eq_true.1 empty_ok k (List.mem_finRange k)) [(0x746, 0x746)]
    ((0x746, .set [2]) :: digitSets (.set [0]) (.set [0]) (.set [0])) [[(0x746, .set [3])]] (by native_decide) (by decide)
    (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

/-- Task 3: the flag goes up by one. -/
def raiseCase (k : Slot) (v : UInt8) : Case := ⟨[(topOf k, .set [v]), (0x746, .set [3])], [[(topOf k, .set [v - 1])]]⟩
def raiseFam (k : Slot) : List Family := [⟨[(topOf k, topOf k)], (bytesFrom 0x72 31).map (raiseCase k)⟩]
theorem raise_ok : allSlots.all (fun k => passing.familiesOk endHints (.set [k.val.toUInt8]) 0xD354 0xD365 0xF7 (raiseFam k)) = true := by native_decide
theorem raise_fit : allSlots.all (fun k => familiesFit (raiseFam k) [(topOf k, topOf k)] [[(topOf k, .set (bytesFrom 0x71 31))]] &&
    saved.all fun a => !inRanges [(topOf k, topOf k)] a) = true := by native_decide

def raiseJoint (k : Slot) : Joint passing :=
  stretchJoint passing (List.all_eq_true.1 raise_ok k (List.mem_finRange k)) [(topOf k, topOf k)]
    [(topOf k, .set (bytesFrom 0x72 31)), (0x746, .set [3])] [[(topOf k, .set (bytesFrom 0x71 31))]]
    (Bool.and_eq_true_iff.1 (List.all_eq_true.1 raise_fit k (List.mem_finRange k))).1
    (Bool.and_eq_true_iff.1 (List.all_eq_true.1 raise_fit k (List.mem_finRange k))).2
    (fun _ => True) fun r _ _ h => by
      have h2 := h _ List.mem_cons_self
      have h1 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨r (topOf k), by simpa [VS.mem] using h2, rfl⟩, fun d hd => ?_⟩
      simp only [raiseCase, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp [VS.mem]
      · exact h1

/-- Task 3 at the top: `$796+k` is 6 and `$746` goes to 4. -/
def waitPre (k : Slot) : Cells := [(0x746, .set [3]), (waitOf k, .set [6])]
def waitPost (k : Slot) : Cells := [(0x746, .set [4]), (waitOf k, .set [6])]
def waitFam (k : Slot) : List Family := [⟨[(0x746, 0x746)], [⟨waitPre k, [waitPost k]⟩]⟩]
theorem wait_ok : allSlots.all (fun k => passing.familiesOk endHints (.set [k.val.toUInt8]) 0xD39E 0xD3A1 0xF7 (waitFam k)) = true := by native_decide
theorem wait_fit : allSlots.all (fun k => familiesFit (waitFam k) [(0x746, 0x746)] [waitPost k]) = true := by native_decide

def waitJoint (k : Slot) : Joint passing :=
  stretchJoint passing (List.all_eq_true.1 wait_ok k (List.mem_finRange k)) [(0x746, 0x746)] (waitPre k) [waitPost k]
    (List.all_eq_true.1 wait_fit k (List.mem_finRange k)) (by decide)
    (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

/-! ## The timers, while task 4 waits -/

/-- The values of `$77F` at which the timers from `$795` go down too. -/
def turns : List UInt8 := allBytes.filter fun p => p == 0 || 0x81 ≤ p
def turnCase (k : Slot) (t : UInt8) : Case := ⟨[(0x77F, .set turns), (waitOf k, .set [t])], [[(0x77F, .set [0x14]), (waitOf k, .set [t - 1])]]⟩
/-- The wait starts at 6. -/
def some1 : VS := .set (bytesFrom 1 6)
def stepCase (k : Slot) (p : UInt8) : Case := ⟨[(0x77F, .set [p]), (waitOf k, some1)], [[(0x77F, .set [p - 1]), (waitOf k, some1)]]⟩
def ticksFam (k : Slot) : List Family := [⟨[(0x77F, 0x7A3)], (bytesFrom 2 5).map (turnCase k)⟩, ⟨[(0x77F, 0x794)], (bytesFrom 1 128).map (stepCase k)⟩]
theorem ticks_ok : allSlots.all (fun k => passing.familiesOk endHints .top 0x8100 0x8119 0xFC (ticksFam k)) = true := by native_decide
theorem ticks_fit : allSlots.all (fun k => familiesFit (ticksFam k) [(0x77F, 0x7A3)] [[(waitOf k, some1)]]) = true := by native_decide

/-- The wait is not over in this frame. -/
def Waiting (k : Slot) (r : Ram) : Prop := r (waitOf k) ≠ 0 ∧ r (waitOf k) ≤ 6 ∧ (r (waitOf k) = 1 → r 0x77F ∉ turns)

theorem turns_or (p : UInt8) : p ∈ turns ∨ p ∈ bytesFrom 1 128 := by
  have h : (allBytes.all fun p => turns.contains p || (bytesFrom 1 128).contains p) = true := by native_decide
  simpa using List.all_eq_true.1 h p (mem_allBytes p)

theorem two_up (t : UInt8) (h0 : t ≠ 0) (h6 : t ≤ 6) (h1 : t ≠ 1) : t ∈ bytesFrom 2 5 := by
  have h : (allBytes.all fun t => t == 0 || t == 1 || !decide (t ≤ 6) || (bytesFrom 2 5).contains t) = true := by native_decide
  simpa [h0, h1, h6] using List.all_eq_true.1 h t (mem_allBytes t)

theorem some_mem {t : UInt8} : some1.mem t = true ↔ t ≠ 0 ∧ t ≤ 6 := by
  have h : (allBytes.all fun t => (some1.mem t) == (!(t == 0) && decide (t ≤ 6))) = true := by native_decide
  have := List.all_eq_true.1 h t (mem_allBytes t)
  simp only [beq_iff_eq] at this
  rw [this]; simp

def ticksJoint (k : Slot) : Joint passing :=
  stretchJoint passing (List.all_eq_true.1 ticks_ok k (List.mem_finRange k)) [(0x77F, 0x7A3)] [] [[(waitOf k, some1)]]
    (List.all_eq_true.1 ticks_fit k (List.mem_finRange k)) (by decide) (Waiting k) fun r _ w _ => by
      obtain ⟨w0, w6, w1⟩ := w
      rcases turns_or (r 0x77F) with h | h
      · refine ⟨_, List.mem_cons_self, _, List.mem_map.2 ⟨r (waitOf k), two_up _ w0 w6 fun e => w1 e h, rfl⟩, fun d hd => ?_⟩
        simp only [turnCase, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · simpa [VS.mem] using h
        · simp [VS.mem]
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_map.2 ⟨r 0x77F, h, rfl⟩, fun d hd => ?_⟩
        simp only [stepCase, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · simp [VS.mem]
        · exact some_mem.2 ⟨w0, w6⟩

/-- The test for three zeros, split into its cases; the unit taken off, with the stack level of the routine it stands in, which ends
by a jump into `$BC36`. -/
def zerosJoint : Joint passing := forkJoint passing passing_limits 0xD312 digitAlts fun _ m => digitAlts_cover (clock_mem (passing_mem.1 m)).digits
theorem passing_award : passing.digitsOk callHints 0xD327 0xD331 0xF7 = true := clock_award
def unitJoint : Joint passing := (digitsJoint passing passing_award (by decide) true fun _ _ m => (clock_mem (passing_mem.1 m)).clear).atLevel 0xF7

/-! ## The level loader

Once it has read the castle, the last object of the area (`$72C` and `$72F` at `$62` and `$60`, and its count of columns `$732` past 2),
it leaves the slots alone. Before that it makes at most one star flag, in the first free slot, and from then on the castle is read. -/

def castle : Cells := [(0x72C, .set [0x62]), (0x72F, .set [0x60]), (0x732, .set [0, 1, 0xFF])]
def loadWrites : List (UInt16 × UInt16) := [(0, 8), (0xC, 0xD), (0x6E, 0x73), (0x87, 0x8C), (0xB6, 0xBB), (0x10D, 0x10D), (0x1ED, 0x1F9),
  (0x340, 0x37F), (0x3F9, 0x3FF), (0x500, 0x6AD), (0x6B0, 0x6B2), (0x6BC, 0x6BC), (0x71F, 0x721), (0x725, 0x726), (0x728, 0x732),
  (0x734, 0x735), (0x75D, 0x75D), (0x773, 0x773)]
def none2 : Cells := [(0x340, .set [0])]
def next6 : Cells := [(0x773, .set [6])]

def lateFam : List Family := [⟨loadWrites, [⟨none2 ++ castle, [none2 ++ castle, next6 ++ castle]⟩]⟩]
theorem late_ok : passing.familiesOk loaderHints .top 0xAF8F 0xAF92 0xF9 lateFam = true := by native_decide

/-- The loader behind the castle. -/
def lateJoint : Joint passing :=
  stretchJoint passing late_ok loadWrites (none2 ++ castle) [none2 ++ castle, next6 ++ castle] (by native_decide) (by decide)
    (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

def notIn (l : List UInt8) : VS := .set (allBytes.filter fun u => !l.contains u)
def slotWrites : List (UInt16 × UInt16) := [(0x0F, 0x14), (0x16, 0x1B), (0xCF, 0xD4)]
def sixth : Cells := [(0x1B, tame 5)]

/-- Before the castle: at most the flagpole's flag, in the sixth slot. -/
def poleFam : Family := ⟨loadWrites ++ [(0x14, 0x14), (0x1B, 0x1B), (0xD4, 0xD4)],
  [⟨sixth ++ none2 ++ [(0x72F, notIn [0x60])], [sixth ++ none2, sixth ++ next6]⟩]⟩
/-- At the castle, but not at the column of the star flag, or at it with no object to read in this visit. -/
def restFam : Family := ⟨loadWrites, [⟨none2 ++ [(0x72F, .set [0x60]), (0x732, notIn [2])], [none2, next6]⟩,
  ⟨none2 ++ [(0x71F, notIn [0]), (0x72F, .set [0x60]), (0x732, .set [2])], [none2, next6]⟩]⟩
/-- At that column: the flag goes into the first free slot, the sixth if there is none. -/
def flagNew (k : Slot) : Cells := castle ++ [(idOf k, .set [0x31]), (onOf k, .set [1]), (topOf k, .set [0x90])]
def flagPre (k : Slot) : Cells := (allSlots.filter (· < k)).map (fun j => (onOf j, .set [1])) ++
  (if k.val = 5 then [] else [(onOf k, .set [0])]) ++ none2 ++ [(0x71F, .set [0]), (0x72F, .set [0x60]), (0x732, .set [2])]
def flagFam (k : Slot) : Family := ⟨loadWrites ++ [(idOf k, idOf k), (onOf k, onOf k), (topOf k, topOf k)],
  [⟨flagPre k, [none2 ++ flagNew k, next6 ++ flagNew k]⟩]⟩
def loadHints : String := loaderHints ++ "track 16 1b\ntrack f 14\ntrack cf d4\nreads 92b0 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\nreads 92c8 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 341-362\nreads 9508 f-14 e7 e8 6a0 725 726 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\nreads 9595 8 f-14 e7 e8 6a0 725 726 728 72a 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\n"
def earlyFam : List Family := poleFam :: restFam :: allSlots.map flagFam
theorem early_ok : passing.familiesOk loadHints .top 0xAF8F 0xAF92 0xF9 earlyFam = true := by native_decide

theorem notIn_mem {l : List UInt8} {u : UInt8} : (notIn l).mem u = true ↔ u ∉ l := by
  simp [notIn, VS.mem, mem_allBytes]

#print axioms unitJoint
end Smb.Level.Play
