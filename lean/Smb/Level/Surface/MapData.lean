import Smb.Level.Surface.Near
import Smb.Level.Play.EndingCuts
import Smb.Level.Play.Route

/-!
# The level loader from the exit pipe of 1-1 on: its states, one for each call

The loader is called at `$AF8F` and is back at `$AF92`. `state i` is what it holds after `i` calls from `Rise.arrival` (the first control
behind the exit pipe): its own cells, and the needed cells of the block buffer in the columns drawn since then. Column 184 is next in `state 0`,
and four calls draw a column, the first of them (`$92C8` task 7 or 3) into the buffer; `state 176` is the last one before column 228, which
stands in the buffer where column 196 does. `rows` is made by `tools/sum/gen/mapstates.c` and `mapstates.py` from the ROM; the proof is the
check in `MapSteps.lean`.
-/
namespace Smb.Level.Surface.Map
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The cells of the loader that change, in the order of `rows`: the buffer's column, the task, the page and column that come next, the
page flag and the offset of the next object, and of the object in work its offset, the columns left and the height of the stairs. -/
def moving : List UInt16 := [0x6A0, 0x71F, 0x725, 0x726, 0x72B, 0x72C, 0x72F, 0x732, 0x734]
/-- The cells of the loader that do not. -/
def fixed : Cells := [(0xE7, .set [0x90]), (0xE8, .set [0xA6]), (0x727, .set [1]), (0x728, .set [0]), (0x72A, .set [12]), (0x72D, .set [0]),
  (0x72E, .set [0]), (0x730, .set [0xFF]), (0x731, .set [0xFF]), (0x741, .set [0]), (0x742, .set [2]), (0x743, .set [0]), (0x74E, .set [1]),
  (0x75F, .set [0]), (0x760, .set [0])]

def rows : List (List UInt8) := [
  [24, 0, 11, 8, 1, 94, 92, 5, 6], [24, 7, 11, 8, 1, 94, 92, 4, 5], [24, 6, 11, 8, 1, 94, 92, 4, 5], [24, 5, 11, 8, 1, 94, 92, 4, 5],
  [25, 4, 11, 9, 1, 94, 92, 4, 5], [25, 3, 11, 9, 1, 94, 92, 3, 4], [25, 2, 11, 9, 1, 94, 92, 3, 4], [25, 1, 11, 9, 1, 94, 92, 3, 4],
  [26, 0, 11, 10, 1, 94, 92, 3, 4], [26, 7, 11, 10, 1, 94, 92, 2, 3], [26, 6, 11, 10, 1, 94, 92, 2, 3], [26, 5, 11, 10, 1, 94, 92, 2, 3],
  [27, 4, 11, 11, 1, 94, 92, 2, 3], [27, 3, 11, 11, 1, 94, 92, 1, 2], [27, 2, 11, 11, 1, 94, 92, 1, 2], [27, 1, 11, 11, 1, 94, 92, 1, 2],
  [28, 0, 11, 12, 1, 94, 92, 1, 2], [28, 7, 11, 12, 1, 94, 92, 0, 1], [28, 6, 11, 12, 1, 94, 92, 0, 1], [28, 5, 11, 12, 1, 94, 92, 0, 1],
  [29, 4, 11, 13, 1, 94, 92, 0, 1], [29, 3, 11, 13, 1, 94, 92, 255, 0], [29, 2, 11, 13, 1, 94, 92, 255, 0], [29, 1, 11, 13, 1, 94, 92, 255, 0],
  [30, 0, 11, 14, 1, 94, 92, 255, 0], [30, 7, 11, 14, 1, 94, 92, 255, 0], [30, 6, 11, 14, 1, 94, 92, 255, 0], [30, 5, 11, 14, 1, 94, 92, 255, 0],
  [31, 4, 11, 15, 1, 94, 92, 255, 0], [31, 3, 11, 15, 1, 94, 92, 255, 0], [31, 2, 11, 15, 1, 94, 92, 255, 0], [31, 1, 11, 15, 1, 94, 92, 255, 0],
  [0, 0, 12, 0, 1, 94, 92, 255, 0], [0, 7, 12, 0, 1, 94, 92, 255, 0], [0, 6, 12, 0, 1, 94, 92, 255, 0], [0, 5, 12, 0, 1, 94, 92, 255, 0],
  [1, 4, 12, 1, 1, 94, 92, 255, 0], [1, 3, 12, 1, 1, 94, 92, 255, 0], [1, 2, 12, 1, 1, 94, 92, 255, 0], [1, 1, 12, 1, 1, 94, 92, 255, 0],
  [2, 0, 12, 2, 1, 94, 92, 255, 0], [2, 7, 12, 2, 1, 94, 92, 255, 0], [2, 6, 12, 2, 1, 94, 92, 255, 0], [2, 5, 12, 2, 1, 94, 92, 255, 0],
  [3, 4, 12, 3, 1, 94, 92, 255, 0], [3, 3, 12, 3, 1, 94, 92, 255, 0], [3, 2, 12, 3, 1, 94, 92, 255, 0], [3, 1, 12, 3, 1, 94, 92, 255, 0],
  [4, 0, 12, 4, 1, 94, 92, 255, 0], [4, 7, 12, 4, 1, 94, 92, 255, 0], [4, 6, 12, 4, 1, 94, 92, 255, 0], [4, 5, 12, 4, 1, 94, 92, 255, 0],
  [5, 4, 12, 5, 1, 94, 92, 255, 0], [5, 3, 12, 5, 1, 94, 92, 255, 0], [5, 2, 12, 5, 1, 94, 92, 255, 0], [5, 1, 12, 5, 1, 94, 92, 255, 0],
  [6, 0, 12, 6, 1, 94, 92, 255, 0], [6, 7, 12, 6, 0, 96, 94, 255, 0], [6, 6, 12, 6, 0, 96, 94, 255, 0], [6, 5, 12, 6, 0, 96, 94, 255, 0],
  [7, 4, 12, 7, 0, 96, 94, 255, 0], [7, 3, 12, 7, 0, 96, 94, 255, 0], [7, 2, 12, 7, 0, 96, 94, 255, 0], [7, 1, 12, 7, 0, 96, 94, 255, 0],
  [8, 0, 12, 8, 0, 96, 94, 255, 0], [8, 7, 12, 8, 0, 96, 94, 255, 0], [8, 6, 12, 8, 0, 96, 94, 255, 0], [8, 5, 12, 8, 0, 96, 94, 255, 0],
  [9, 4, 12, 9, 0, 96, 94, 255, 0], [9, 3, 12, 9, 0, 96, 94, 255, 0], [9, 2, 12, 9, 0, 96, 94, 255, 0], [9, 1, 12, 9, 0, 96, 94, 255, 0],
  [10, 0, 12, 10, 0, 96, 94, 255, 0], [10, 7, 12, 10, 0, 98, 96, 3, 0], [10, 6, 12, 10, 0, 98, 96, 3, 0], [10, 5, 12, 10, 0, 98, 96, 3, 0],
  [11, 4, 12, 11, 0, 98, 96, 3, 0], [11, 3, 12, 11, 0, 98, 96, 2, 0], [11, 2, 12, 11, 0, 98, 96, 2, 0], [11, 1, 12, 11, 0, 98, 96, 2, 0],
  [12, 0, 12, 12, 0, 98, 96, 2, 0], [12, 7, 12, 12, 0, 98, 96, 1, 0], [12, 6, 12, 12, 0, 98, 96, 1, 0], [12, 5, 12, 12, 0, 98, 96, 1, 0],
  [13, 4, 12, 13, 0, 98, 96, 1, 0], [13, 3, 12, 13, 0, 98, 96, 0, 0], [13, 2, 12, 13, 0, 98, 96, 0, 0], [13, 1, 12, 13, 0, 98, 96, 0, 0],
  [14, 0, 12, 14, 0, 98, 96, 0, 0], [14, 7, 12, 14, 0, 98, 96, 255, 0], [14, 6, 12, 14, 0, 98, 96, 255, 0], [14, 5, 12, 14, 0, 98, 96, 255, 0],
  [15, 4, 12, 15, 0, 98, 96, 255, 0], [15, 3, 12, 15, 0, 98, 96, 255, 0], [15, 2, 12, 15, 0, 98, 96, 255, 0], [15, 1, 12, 15, 0, 98, 96, 255, 0],
  [16, 0, 13, 0, 0, 98, 96, 255, 0], [16, 7, 13, 0, 0, 98, 96, 255, 0], [16, 6, 13, 0, 0, 98, 96, 255, 0], [16, 5, 13, 0, 0, 98, 96, 255, 0],
  [17, 4, 13, 1, 0, 98, 96, 255, 0], [17, 3, 13, 1, 0, 98, 96, 255, 0], [17, 2, 13, 1, 0, 98, 96, 255, 0], [17, 1, 13, 1, 0, 98, 96, 255, 0],
  [18, 0, 13, 2, 0, 98, 96, 255, 0], [18, 7, 13, 2, 0, 98, 96, 255, 0], [18, 6, 13, 2, 0, 98, 96, 255, 0], [18, 5, 13, 2, 0, 98, 96, 255, 0],
  [19, 4, 13, 3, 0, 98, 96, 255, 0], [19, 3, 13, 3, 0, 98, 96, 255, 0], [19, 2, 13, 3, 0, 98, 96, 255, 0], [19, 1, 13, 3, 0, 98, 96, 255, 0],
  [20, 0, 13, 4, 0, 98, 96, 255, 0], [20, 7, 13, 4, 0, 98, 96, 255, 0], [20, 6, 13, 4, 0, 98, 96, 255, 0], [20, 5, 13, 4, 0, 98, 96, 255, 0],
  [21, 4, 13, 5, 0, 98, 96, 255, 0], [21, 3, 13, 5, 0, 98, 96, 255, 0], [21, 2, 13, 5, 0, 98, 96, 255, 0], [21, 1, 13, 5, 0, 98, 96, 255, 0],
  [22, 0, 13, 6, 0, 98, 96, 255, 0], [22, 7, 13, 6, 0, 98, 96, 255, 0], [22, 6, 13, 6, 0, 98, 96, 255, 0], [22, 5, 13, 6, 0, 98, 96, 255, 0],
  [23, 4, 13, 7, 0, 98, 96, 255, 0], [23, 3, 13, 7, 0, 98, 96, 255, 0], [23, 2, 13, 7, 0, 98, 96, 255, 0], [23, 1, 13, 7, 0, 98, 96, 255, 0],
  [24, 0, 13, 8, 0, 98, 96, 255, 0], [24, 7, 13, 8, 0, 98, 96, 255, 0], [24, 6, 13, 8, 0, 98, 96, 255, 0], [24, 5, 13, 8, 0, 98, 96, 255, 0],
  [25, 4, 13, 9, 0, 98, 96, 255, 0], [25, 3, 13, 9, 0, 98, 96, 255, 0], [25, 2, 13, 9, 0, 98, 96, 255, 0], [25, 1, 13, 9, 0, 98, 96, 255, 0],
  [26, 0, 13, 10, 0, 98, 96, 255, 0], [26, 7, 13, 10, 0, 98, 96, 255, 0], [26, 6, 13, 10, 0, 98, 96, 255, 0], [26, 5, 13, 10, 0, 98, 96, 255, 0],
  [27, 4, 13, 11, 0, 98, 96, 255, 0], [27, 3, 13, 11, 0, 98, 96, 255, 0], [27, 2, 13, 11, 0, 98, 96, 255, 0], [27, 1, 13, 11, 0, 98, 96, 255, 0],
  [28, 0, 13, 12, 0, 98, 96, 255, 0], [28, 7, 13, 12, 0, 98, 96, 255, 0], [28, 6, 13, 12, 0, 98, 96, 255, 0], [28, 5, 13, 12, 0, 98, 96, 255, 0],
  [29, 4, 13, 13, 0, 98, 96, 255, 0], [29, 3, 13, 13, 0, 98, 96, 255, 0], [29, 2, 13, 13, 0, 98, 96, 255, 0], [29, 1, 13, 13, 0, 98, 96, 255, 0],
  [30, 0, 13, 14, 0, 98, 96, 255, 0], [30, 7, 13, 14, 0, 98, 96, 255, 0], [30, 6, 13, 14, 0, 98, 96, 255, 0], [30, 5, 13, 14, 0, 98, 96, 255, 0],
  [31, 4, 13, 15, 0, 98, 96, 255, 0], [31, 3, 13, 15, 0, 98, 96, 255, 0], [31, 2, 13, 15, 0, 98, 96, 255, 0], [31, 1, 13, 15, 0, 98, 96, 255, 0],
  [0, 0, 14, 0, 0, 98, 96, 255, 0], [0, 7, 14, 0, 0, 98, 96, 255, 0], [0, 6, 14, 0, 0, 98, 96, 255, 0], [0, 5, 14, 0, 0, 98, 96, 255, 0],
  [1, 4, 14, 1, 0, 98, 96, 255, 0], [1, 3, 14, 1, 0, 98, 96, 255, 0], [1, 2, 14, 1, 0, 98, 96, 255, 0], [1, 1, 14, 1, 0, 98, 96, 255, 0],
  [2, 0, 14, 2, 0, 98, 96, 255, 0], [2, 7, 14, 2, 0, 98, 96, 255, 0], [2, 6, 14, 2, 0, 98, 96, 255, 0], [2, 5, 14, 2, 0, 98, 96, 255, 0],
  [3, 4, 14, 3, 0, 98, 96, 255, 0], [3, 3, 14, 3, 0, 98, 96, 255, 0], [3, 2, 14, 3, 0, 98, 96, 255, 0], [3, 1, 14, 3, 0, 98, 96, 255, 0],
  [4, 0, 14, 4, 0, 98, 96, 255, 0]]

/-- The number of the last state. -/
def final : Nat := 176
def own (i : Nat) : Cells := fixed ++ (moving.zip (rows.getD i [])).map fun d => (d.1, .set [d.2])

/-! ## The columns in the block buffer -/

/-- Row `r` of the level's column `c` in the block buffer. -/
def place (c r : Nat) : UInt16 := (0x500 + (if c % 32 < 16 then 0 else 0xD0) + 16 * r + c % 16).toUInt16
/-- The rows of column `c` that are needed: all that `Base` (PoleGrab.lean) and `Clear` (CastleWall.lean) speak of. -/
def needed (c : Nat) : List Nat := if c < 196 then [] else if c ≤ 200 then [8, 9, 10, 11, 12] else if c ≤ 204 then [8, 9, 10] else []
def tile (c r : Nat) : UInt8 := if 11 ≤ r then 0x54 else if c = 198 then (if r = 0 then 0x24 else if r ≤ 9 then 0x25 else 0x61) else 0
def column (c : Nat) : Cells := (needed c).map fun r => (place c r, .set [tile c r])
/-- The columns that `i` calls have drawn, from 184 on. -/
def drawn (i : Nat) : List Nat := (List.range ((i + 3) / 4)).map (184 + ·)
def tiles (i : Nat) : Cells := (drawn i).flatMap column

/-- **The loader and the map after `i` calls.** -/
def state (i : Nat) : Cells := own i ++ tiles i

/-! ## The table -/

/-- What a call may write: the loader's cells, and its column of the block buffer if it is the call that draws one. -/
def writes (i : Nat) : List (UInt16 × UInt16) :=
  [(0, 8), (0x10D, 0x10D), (0x1ED, 0x1F9), (0x340, 0x37F), (0x3F9, 0x3FF), (0x6A0, 0x6AD), (0x71F, 0x721), (0x725, 0x726), (0x728, 0x732),
    (0x734, 0x735), (0x773, 0x773)] ++
  if i % 4 = 0 then (List.range 13).map fun r => (place (184 + i / 4) r, place (184 + i / 4) r) else []
def slotOf (k : Slot) : List (UInt16 × UInt16) := [0x0F, 0x16, 0x6E, 0x87, 0xB6, 0xCF].map fun a : UInt16 => (a + k.val.toUInt16, a + k.val.toUInt16)

/-- What a call that draws a column adds to the map. -/
def fresh (i : Nat) : Cells := if i % 4 = 0 then column (184 + i / 4) else []
/-- One call: with facts `p` before and `q` behind about the enemies' slots. -/
def call (i : Nat) (p q : Cells) : Case :=
  ⟨sorted (p ++ own i ++ none2), [none2 ++ own (i + 1) ++ fresh i ++ q, next6 ++ own (i + 1) ++ fresh i ++ q]⟩
/-- The slots before `k` are in use, and `k` is free or the sixth. -/
def firstFree (k : Slot) : Cells := (allSlots.filter (· < k)).map (fun j => (onOf j, .set [1])) ++ if k.val = 5 then [] else [(onOf k, .set [0])]
/-- One call's cases. Call 56 draws the pole (column 198) and puts its flag into the sixth slot, call 80 (column 204) puts the star flag
into the first free slot. -/
def fams (i : Nat) : List Family :=
  if i = 56 then [⟨writes i ++ slotOf 5, [call i [] [(0x14, .set [1, 2, 3]), (0x1B, .set [0x30])]]⟩]
  else if i = 80 then allSlots.map fun k => ⟨writes i ++ slotOf k, [call i (firstFree k) [(onOf k, .set [1]), (idOf k, .set [0x31])]]⟩
  else [⟨writes i, [call i [] []]⟩]

/-- All calls before column 228 is drawn. -/
def calls : List Family := (List.range final).flatMap fams
/-- `nearLoaderHints`, with the first half of the block buffer followed (the needed columns stand there), the rows left of the pole's
shaft (`$735`), and the enemies' flags and kinds, for the search of a free slot. -/
def mapHints : String := nearLoaderHints ++ "track 500 5cc\ntrack 735\ntrack 16 1b\ntrack f 14\n" ++
  "reads 92b0 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\n" ++
  "reads 92c8 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 341-362\n" ++
  "reads 9508 f-14 e7 e8 6a0-6ad 725 726 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\n" ++
  "reads 9595 8 f-14 e7 e8 6a0-6ad 725 726 728 72a 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\n"

end Smb.Level.Surface.Map
