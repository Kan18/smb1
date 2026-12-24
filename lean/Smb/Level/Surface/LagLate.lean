import Smb.Level.Play.LagMove

/-!
# A high grab with the screen far behind comes late: the numbers of 1-1

From the exit pipe (pixel 2616, 56 pixels from the screen's edge). The last wall before the pole is the right side of the stairs, whose last column 189 ends at pixel 3040: his left side probe is 2 pixels right of his
place, so he is pushed to pixel 3038 at most. After that only the pole's own block can push him: column 198 from pixel 3168, and his right side probe is 13 pixels right of his place, so he is at pixel 3155 or further in front of that push.
-/
namespace Smb.Level.Surface.Steer
open Smb.Level.Play.Lag

/-! ## The numbers -/

/-- The wall is taken at 3060, further than he can be pushed: it costs nothing here, and whoever has just been hurt and is left of pixel 3044 needs no look at the map. -/
def pipe : Course := { start := 2616 * 256, wall := 3060 }
/-- The least pixel at which the pole's own block pushes him. -/
def block : Int := 3155
theorem far_ok : slowOk pipe block 3158 0xB67 310 = true := by native_decide
theorem near_ok : slowOk pipe block 3158 0xB6A 308 = true := by native_decide

/-! ## What they say -/

/-- **The start**, with the numbers of the arrival: pixel 2616, the screen's edge at 2560, `$785` = 0, he stands and faces right (`$33` = 1, `$45` = `$700` = `$703` = 0). -/
theorem pipe_start : Slow pipe block 0 (spotX (2616 * 256) 2560 0 ⟨0, 0, 1, 0, 0, 0⟩) :=
  .inl (.start rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

variable {m : Nat} {a : Spot}
/-- **The screen's edge at `$B67` or before, at pixel 3158 or further: at least 310 movements.** -/
theorem late_far (h : Slow pipe block m a) (e : a.l ≤ 0xB67) (x : 256 * 3158 ≤ a.x) : 310 ≤ m := h.late far_ok e x
/-- **At `$B6A` or before: at least 308.** -/
theorem late_near (h : Slow pipe block m a) (e : a.l ≤ 0xB6A) (x : 256 * 3158 ≤ a.x) : 308 ≤ m := h.late near_ok e x

#print axioms pipe_start
#print axioms late_far
#print axioms late_near
end Smb.Level.Surface.Steer
