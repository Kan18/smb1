import Smb.Level.Surface.DueArea
import Smb.Level.Surface.MapData

/-!
# 1-1's surface from the exit pipe on, with its floor

`bedWalk` and `bedNear` are `dryWalk` and `dryNear` with more in the memory condition:

* row 11 of the block buffer is floor (`$54`): the 24 cells of the columns that are drawn when he comes out of the exit pipe, always; and the eight of columns 184 to 191
  (`$0688` to `$068F`) as far as the loader has come (relation 7);
* a block that was hit is not in rows 11 and 12.
-/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
/-- Row 11 of the columns that are drawn from the start. -/
def early : List Nat := (List.range 16).map (0x5B0 + ·) ++ (List.range 8).map (0x680 + ·)
/-- Row 11 of columns 184 to 191. -/
def later : List Nat := (List.range 8).map (0x688 + ·)
/-- The rows of a block that is being hit: not 11 and 12. -/
def hitRows : List Nat := (List.range 11).map (16 * ·)
/-- Behind `i` calls of the loader column `184 + m` is drawn. -/
def there (i m : Nat) : Bool := decide (m < (i + 3) / 4)
def lateFloor (i : Nat) : List (Nat × List Nat) := later.zipIdx.map fun (a, m) => (a, [if there i m then 0x54 else 0])
/-- The buffer's column, the task, the page, the column and the place in the object list that come next, behind `i` calls, and the floor. From call 32 on all of it is drawn;
row 33 is for behind the end of the object list, where the page may go round to 0. -/
def rowOf (i : Nat) : List (Nat × List Nat) :=
  if i < 32 then
    let l := (Map.rows.getD i []).map (·.toNat)
    [(0x6A0, [l.getD 0 0]), (0x71F, [l.getD 1 0]), (0x725, [l.getD 2 0]), (0x726, [l.getD 3 0]), (0x72C, [0x5E, 0x62])] ++ lateFloor i
  else [(0x6A0, List.range 32), (0x71F, List.range 9), (0x725, if i = 32 then (List.range 244).map (12 + ·) else List.range 256), (0x726, List.range 17),
    (0x72C, if i = 32 then List.range 0x65 else [0x62])] ++ lateFloor 32
def rowText (i : Nat) : String := " ".intercalate ("rel 7" :: (rowOf i).map fun d => hex d.1 ++ "=" ++ ",".intercalate (d.2.map hex))

def bedText (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").map fun line => match line.splitOn " " with
    | "global" :: a :: _ =>
      if early.any fun n => hex n == a then s!"global {a} 54"
      else if later.any fun n => hex n == a then s!"global {a} 0 54"
      else if a == "3e4" || a == "3e5" then " ".intercalate ("global" :: a :: hitRows.map hex) else line
    | "ext" :: a :: b :: "3,4" :: r => " ".intercalate ("ext" :: a :: b :: "3,4,7" :: r)
    | _ => line) ++ "\n" ++ "\n".intercalate ((List.range 34).map rowText) ++ "\n"

def bedWalk : Area := .ofText (bedText (Due.dryText walkText))
def bedNear : Area := .ofText (bedText (Due.dryText nearText))

/-- The loader's hints, with the floor: its cells and the eight of row 11 stay together, and what it draws is known. -/
def bedLoader (s : String) : String := s.replace "forkrel 92b0 3\n" "forkrel 92b0 7\nforkrel 92b0 3\n" ++ "track 688 68f\n" ++
  "reads 92b0 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 688-68f\n" ++
  "reads 92c8 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 341-362 688-68f\n" ++
  "reads 9508 f-14 e7 e8 6a0-6ad 725 726 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\n" ++
  "reads 9595 8 f-14 e7 e8 6a0-6ad 725 726 728 72a 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340\n" ++
  "psplita 9be1\nsplity 94d3 9503\nsplita 94d3 9503\ntrack 6a0 6ad\ntrack 735\ntrack f 14\ntrack 16 1b\n"

end Smb.Level.Surface.Bed
