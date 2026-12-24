import Smb.Bound.SweepEndedOrder

/-! The single runs: the first one, those that leave the game over, and the start of a new game with the price of its load. -/
namespace Smb.Bound.Sweep.Ended

theorem first_ok : ([0, 5] : List UInt8).all (fun v => ([0, 1] : List UInt8).all fun p =>
    sweeps (fun m => among (overs v) (entry m.node.g)) (tuned (melody eventNo) overOrd) 60000 (firstNode v p)) = true := by native_decide

theorem zeros_ok : ([0, 5] : List UInt8).all (fun v => (zeros v).all fun r => sweeps Titles.begins (tuned (melody silent) overOrd) 60000 r) = true := by
  native_decide

theorem turns0 : (turns 0).all (fun r => sweeps (pays Reload.rows 154) halfOrd 60000 r) = true := by native_decide

theorem turns5 : (turns 5).all (fun r => sweeps (paysHalf HalfLoad.arrival HalfLoad.rows 154) halfOrd 60000 r) = true := by native_decide

/-- `Titles.news_ok`, with the price of the load. -/
theorem news_ok : Titles.news.all (fun r => sweeps (pays Reload.rows 154) overOrd 60000 r) = true := by native_decide

end Smb.Bound.Sweep.Ended
