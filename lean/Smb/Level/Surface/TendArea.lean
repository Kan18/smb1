import Smb.Level.Surface.OpenHolds

/-!
# An area in which no block has anything but a coin, with the loader's place known

`tended` is `last` with one sheet: the loader's own cells behind `i` of its calls (0 to 156), and for every cell of the block buffer, whatever its column, that no block with a power-up, a star or a 1-up
is there (`gifts`). The list of enemies has been read to its end (`listEnd`), and no frenzy is set (`$6CB`, the fireworks: they begin only with `$746` = 4). So nothing can take the sixth enemy slot away from the pole's flag. That holds when he comes out of the exit pipe (`risen_tended`) and stays, and asks nothing of where he is, how large he is or what he does.
-/
namespace Smb.Level.Surface.Tend
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed

/-! ## Data of 1-1 -/

/-- The blocks that would put something into the sixth slot. -/
def gifts : List Nat := [0x55, 0x57, 0x59, 0x5A, 0x5C, 0x5E, 0x60, 0xC1]
/-- The calls of the loader, from the exit pipe to the pole. -/
def firstCall : Nat := 0
def lastCall : Nat := 156
/-- `$739` at the end of the list of enemies: it is read to the end when he comes out of the exit pipe, so no enemy comes any more, and the slots that are free stay free. -/
def listEnd : Nat := 0x1D

/-! ## The area -/

/-- The block buffer, and the tiles of the last two blocks that were hit. -/
def plots : List Nat := (List.range 0x1A0).map (0x500 + ·) ++ [0x3E8, 0x3E9]
/-- What `last` allows there, without `gifts`. -/
def plainly (a : Nat) : List Nat := (((gAt last.G a.toUInt16) |> fun v => allBytes.filter v.mem).map (·.toNat)).filter fun u => !gifts.contains u
def tendSheet : Sheet := ⟨Map.own, (plots.map fun a => (a, plainly a)) ++ [(0x739, [listEnd]), (0x6CB, [0])], [], firstCall, lastCall⟩
/-- `Sheet.text` narrows the bounds that `last` has; for `$739` it has none. -/
def tendBase : Area := .ofText (noEnd (tendSheet.text lastText) ++ "\nglobal 739 " ++ Bed.hex listEnd ++ "\n")
def tended : Area := entriesFor tendBase [tail1, tail2]

set_option maxRecDepth 100000 in
theorem sheet_tended : sheetOk last tended tendSheet = true := by native_decide
theorem tended_limits : tended.limitsOk = true := by native_decide
theorem tended_spec : tended.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem tended_low : (gAt tended.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem tended_fits : ([tail1, tail2].all fun cs => tended.loadFitsAt cs) = true := by native_decide

/-- It holds when he comes out of the exit pipe. -/
theorem risen_tended : ((tendSheet.stateOf 0 ++ tendSheet.extra).all fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide
theorem tended_placed : (tendSheet.calls.all (placed tendSheet)) = true := by native_decide

end Smb.Level.Surface.Tend
