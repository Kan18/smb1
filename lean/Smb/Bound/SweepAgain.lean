import Smb.Bound.SweepFirstOrder
import Smb.Bound.SweepTitlesOrder
import Smb.Bound.SweepOverMasks

/-!
# Later starts of the level: the executable checks

After a lost life or a game over the level loads through the masks `Reload.rows`. `Reload.valid` leads to `Restart`. Here the
state at control is asked for `startLayout` as well. Only a mask of rank 2 or less can reach control in one handler run, so 13
masks are checked again. After a game over it is the masks of the other player's turn, and the run that begins the title.
-/
namespace Smb.Bound.Sweep.Again
open Smb.Abs

/-- As `pays`, with `startLayout` at control. -/
def paysStart (rows : List Ranked) (m : Mark) : Bool :=
  let n := entry m.node.g
  (handed (purse n) && eqByte n.g 0x757 0 && exactly n startLayout) || (parts n).all fun x => rows.any fun r => inside x r.2

/-- The masks from which control can be one handler run away. -/
def close : List Ranked := Reload.rows.filter fun r => decide (r.1 ≤ 2)

theorem close_ok : close.all (fun r => loadOk (paysStart Reload.rows) r.2) = true := by native_decide

theorem turns_ok : Over.turns.all (fun r => sweeps (paysStart Reload.rows) (tuned (melody silent) overOrd) 60000 r) = true := by native_decide

theorem zeros_ok : Over.zeros.all (fun r => sweeps Titles.begins (tuned (melody silent) overOrd) 60000 r) = true := by native_decide

/-- The masks of the title that a game over was followed to so far. Its clock there is not above 524. -/
theorem timers_ok : Over.titles.all (fun r => (gAt r.g 0x7A2).sub (below 25)) = true := by native_decide

theorem news_ok : Over.news.all (fun r => sweeps (paysStart Reload.rows) overOrd 60000 r) = true := by native_decide

end Smb.Bound.Sweep.Again
