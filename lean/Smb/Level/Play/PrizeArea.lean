import Smb.Level.Play.ShrinkCuts

/-!
# Where no block holds a power-up: the area

A power-up can only come out of a block (`SetupPowerUp`, `$BC49`), from one of eight tiles (`prizes`): the question block and the bricks with a mushroom, a star or a 1-up. `NoPrize r`: none of them is in the block
buffer, nor in the two cells `$3E8`, `$3E9` that keep the tile of a block while it bounces. `bare` is `passing` with that in its memory condition (`bare_of`). So a check of a frame in `bare` says that nothing but the
loader brings such a tile, and there the loader is left out: the frame is followed in `bare` up to `$AF35`, before the game timer, and in `passing` from there on.

What is followed (`noUpM`): `$1B`, the kind in the sixth slot, does not become `$2E`, and `$0E` does not become 9 (he grows) or `$C` (he takes a flower).
-/
namespace Smb.Level.Play.Prize
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play.Idle

def prizes : List UInt8 := [0xC1, 0x60, 0x55, 0x57, 0x59, 0x5A, 0x5C, 0x5E]
/-- The tiles of the two blocks that are being hit, and the block buffer. -/
def tileCells : List UInt16 := 0x3E8 :: 0x3E9 :: (List.range 0x1A0).map fun n => (0x500 + n).toUInt16
def NoPrize (r : Ram) : Prop := ∀ a ∈ tileCells, r a ∉ prizes

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
/-- The values of a `global` line without those in `l`; a range with one is written out. -/
def without (l : List UInt8) (w : String) : List String := match (w.splitOn "-").map Config.hx with
  | [a, b] => ((List.range (b + 1)).filter fun u => a ≤ u && !l.contains u.toUInt8).map hex
  | [a] => if l.contains a.toUInt8 then [] else [w]
  | _ => [w]
/-- `clockText` without `l` in the cells `cs`. -/
def strip (cs : List UInt16) (l : List UInt8) (text : String) : String :=
  let cells := cs.map fun a => hex a.toNat
  "\n".intercalate ((text.splitOn "\n").map fun line => match line.splitOn " " with
    | "global" :: a :: vs => if cells.contains a then " ".intercalate ("global" :: a :: vs.flatMap (without l)) else line
    | _ => line)
def upText : String := strip [0x1B] [0x2E] clockText
/-- `passing` with no power-up in the sixth slot. -/
def upless : Area := { Area.ofText upText with leaves := [] }
/-- And with no prize in a block. The loader is not called in the frames' parts that are checked here, so it has no summary. -/
def bareText : String := "\n".intercalate (((strip tileCells prizes upText).splitOn "\n").filter fun line => (line.splitOn " ").head? != some "ext")
def bare : Area := { Area.ofText bareText with leaves := [] }
theorem bare_ext : bare.ext.size = 0 := by native_decide

theorem bare_limits : bare.limitsOk = true := by native_decide
theorem bare_spec : bare.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem bare_upless : bare.widensTo upless = true := by native_decide
theorem upless_limits : upless.limitsOk = true := by native_decide
theorem upless_spec : upless.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem upless_passing : upless.widensTo passing = true := by native_decide

/-- `bare` asks for nothing more. -/
def bareOk : Bool :=
  passing.world == bare.world && passing.level == bare.level && decide (bare.G.size ≤ 0x800) &&
    (List.range 0x800).all (fun n => if tileCells.contains n.toUInt16 then allBytes.all fun u => !(gAt passing.G n.toUInt16).mem u || prizes.contains u || (gAt bare.G n.toUInt16).mem u
      else if n == 0x1B then allBytes.all fun u => !(gAt passing.G n.toUInt16).mem u || u == 0x2E || (gAt bare.G n.toUInt16).mem u
      else (gAt passing.G n.toUInt16).sub (gAt bare.G n.toUInt16)) &&
    (List.range bare.rels.size).all fun n => decide (n < passing.rels.size) && tieSub passing.rels[n]! bare.rels[n]!
theorem bare_ok : bareOk = true := by native_decide

theorem bare_of {r : Ram} (m : passing.Mem r) (h : NoPrize r) (u : r 0x1B ≠ 0x2E) : bare.Mem r := by
  have k := bare_ok
  simp only [bareOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨hw, hl⟩, hs⟩, hg⟩, hr⟩ := k
  refine ⟨?_, fun a => ?_, fun n hn => relOk_widen (hr n hn).2 (m.rel n (hr n hn).1)⟩
  · obtain ⟨b1, b2, b3, b4⟩ := m.base
    exact ⟨b1, b2, hw ▸ b3, hl ▸ b4⟩
  · by_cases ha : a < 0x800
    · have := hg a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this
      split at this
      · rename_i t
        have q := List.all_eq_true.1 this (r a) (mem_allBytes _)
        simp only [Bool.or_eq_true, Bool.not_eq_true', m.glob a, Bool.true_eq_false, false_or] at q
        exact q.resolve_left fun p => h a (by simpa using t) (by simpa using p)
      split at this
      · rename_i t
        have q := List.all_eq_true.1 this (r a) (mem_allBytes _)
        simp only [Bool.or_eq_true, Bool.not_eq_true', m.glob a, Bool.true_eq_false, false_or, beq_iff_eq] at q
        refine q.resolve_left fun e => u ?_
        have : a = 0x1B := UInt16.toNat_inj.1 t
        rw [← this]; exact e
      · exact VS.sub_sound this (m.glob a)
    · rw [gAt_out hs ha]; exact isTop_mem rfl _

/-- In `upless` the sixth slot is no power-up. -/
theorem upless_no {r : Ram} (m : upless.Mem r) : r 0x1B ≠ 0x2E := fun e => by
  have h : (gAt upless.G 0x1B).mem 0x2E = false := by native_decide
  have := m.glob 0x1B
  rw [e, h] at this; cases this

/-! ## What is followed -/

/-- `$0E` as it is, or none of 9 and `$C`; the timer's first digit and `$746` stay. -/
def taskM : Follow := { held := [0x746, 0x7F8], loose := [(0x0E, bytes fun u => u != 9 && u != 0xC)] }
/-- The call of the game's own part, which a paused frame leaves out. -/
def playJ : Joint bare := (markJointAt bare bare_limits 0x8175).atLevel 0xFB
def playJs : List (Station bare) := [(.gate, playJ, taskM)]
def pieceBox (pc : UInt16) (l : Cells) : Box := Shrink.box pc 0xF9 (Idle.early :: l)
/-- From the start of a frame to the enemies, for the tasks `e`. -/
def headOk (hints : String) (e : List UInt8) : Bool := bare.tripOk hints (some (0xAEF6, [pieceBox 0xAEF6 []])) none taskM (cuts2 playJs) [startBox [Idle.early, (0x0E, .set e)]] []
def foesOk (hints : String) : Bool := bare.tripOk hints (some (0xAF10, [pieceBox 0xAF10 []])) none taskM [] [pieceBox 0xAEF6 []] []
def drawnOk (hints : String) : Bool := bare.tripOk hints (some (0xAF35, [pieceBox 0xAF35 []])) none taskM [] [pieceBox 0xAF10 []] []

/-! ## The timer and the loader, in `upless` -/

theorem upless_reset : upless.casesOk clockHints 0xB786 0xB78B 0xF7 [(0x787, 0x787)] resetCases = true := by native_decide
theorem upless_run : upless.digitsOk callHints 0xB78B 0xB795 0xF7 = true := by native_decide
def runJ : Joint upless :=
  (resetJoint upless upless_reset).seq (digitsJoint upless upless_run (by decide) true fun _ _ m => (clock_mem (passing_mem.1 (m.widen upless_passing))).clear) fun _ => trivial
/-- As `Shrink.restJs`. -/
def lastJs (m : Follow) : List (Station upless) :=
  [(.opt, forkJoint upless upless_limits 0xB764 clockAlts (fun r h => clock_cover r (h.widen upless_passing)), m), (.opt, runJ.rooted 0xF7, m), (.opt, markJointAt upless upless_limits 0xAF38, m)]
def lastOk (hints : String) : Bool := upless.tripOk hints none none taskM (cuts2 (lastJs taskM)) [Shrink.box 0xAF35 0xF9 [hundreds, Idle.early]] []

end Smb.Level.Play.Prize
