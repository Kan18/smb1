import Smb.Bound.SweepTitlesOrder

/-!
# `$77F` at the first control: the executable checks

The load waits for the timer that runs once in 21 moves of `$77F`, so `$77F` has the same value at every first control: 1. Only a mask
of rank 2 or less can reach control in one handler run (`Reload.valid`), so 13 masks are checked again, and the new game.
-/
namespace Smb.Bound.Sweep.First
open Smb.Abs

/-- After a handler run `$77F` is 1, or the load goes on. -/
def oneLeft (m : Mark) : Bool :=
  let n := entry m.node.g
  eqByte n.g 0x77F 1 || (parts n).all fun x => rows.any (inside x)

def turned (r : Node) : Node := ⟨r.reg, paint r.g (firstTurn.map fun c => (c.1, .set [c.2]))⟩

/-- The masks from which control can be one handler run away. -/
def close : List Node := (Reload.rows.filter fun r => decide (r.1 ≤ 2)).map fun r => turned r.2

theorem close_ok : close.all (loadOk oneLeft) = true := by native_decide
theorem turned_ok : (Reload.rows.all fun r => (turned r.2).sub r.2) = true := by native_decide
theorem ranked_ok : Reload.masks.length ≤ Reload.ranks.length := by native_decide
/-- No mask of the load is at control. -/
theorem waits_ok : (Reload.rows.all fun r => excludes r.2.g 0x0E 8) = true := by native_decide
theorem news_wait : (Titles.news.all fun r => sweeps (fun m => (parts (entry m.node.g)).all fun x => rows.any (inside x)) overOrd 60000 r) = true := by
  native_decide

end Smb.Bound.Sweep.First
