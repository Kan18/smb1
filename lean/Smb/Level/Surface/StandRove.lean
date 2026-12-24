import Smb.Level.Surface.StandWake
import Smb.Level.Surface.RoverTick
import Smb.Level.Play.Stand

/-!
# An interrupted Mario keeps what is known of him

A frame from `Frozen` (he grows, takes a flower or has just been hurt; see `Play/Stand`) leaves his cells alone, in any area that fits `clock`. So it keeps, for any size and place:

* `Stood.alike`, `Stood.rove`, `Stood.airy`, `Stood.aloft`: the invariants of the paths by the pole and of the fall;
* `Stood.beyond`: his box, as `wake_tick` asks for it. `$791` stays as well (`Stood.stomp`).

`Falling.Sound` holds only `Aloft` of these, for its other parts say that nothing interrupts him. `Kept r r'` puts them together; `late_frozen` is a tick in the area `late`, and `wakes_rove` the frame in which
the interruption ends.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Play.Idle (Frozen Stood standing)

variable {r r' : Ram}

private theorem path_standing : ∀ i ∈ 0xB5 :: Soon.pathCells, i ∈ standing := by native_decide
private theorem box_standing : ∀ i ∈ boxCells, i ∈ standing := by decide

theorem _root_.Smb.Level.Play.Idle.Stood.alike (h : Stood r r') : Alike r r' :=
  ⟨h.cells _ (path_standing _ List.mem_cons_self), fun i hi => h.cells i (path_standing i (List.mem_cons_of_mem _ hi))⟩
theorem _root_.Smb.Level.Play.Idle.Stood.rove (h : Stood r r') (v : Rove r) : Rove r' := v.alike h.alike
theorem _root_.Smb.Level.Play.Idle.Stood.airy (h : Stood r r') (a : Falling.Airy r) : Falling.Airy r' := h.alike.airy a
theorem _root_.Smb.Level.Play.Idle.Stood.aloft (h : Stood r r') (a : Falling.Aloft r) : Falling.Aloft r' := h.alike.aloft a
theorem _root_.Smb.Level.Play.Idle.Stood.stomp (h : Stood r r') : r' 0x791 = r 0x791 := h.cells _ (by decide)
theorem _root_.Smb.Level.Play.Idle.Stood.beyond (h : Stood r r') (b : Beyond r) : Beyond r' := b.same fun i hi => h.cells i (box_standing i hi)

theorem late_clock : late.fitsClock = true := by native_decide

/-- **A frame in which he is not moved**, in the area `late`. -/
theorem late_frozen {c c' : Plan.Core} {n : Nat} (E : Entry late.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3)
    (h100 : 100 ≤ count c.p.ram) (z : Frozen c.p.ram) : Stood c.p.ram c'.p.ram :=
  Area.frozen late_clock E t h0 tick play h100 z

/-- **The frame in which the interruption ends**: something hurts him in it, or `Rove` holds behind it. -/
theorem wakes_rove {n m : Nat} (hn : n ≤ 401) {c c' : Plan.Core} (E : Entry late.Between c) (w : Waking c.p.ram) (H : Herd n n c.p.ram) (b : Beyond c.p.ram) (v : Rove c.p.ram)
    (tick : Tick oneOne c m c') : Rove c'.p.ram ∨ Hits.Out c'.p.ram := by
  cases ((wake_tick hn E w H b).2 m c' tick).2.ram.2 with
  | paused same => exact .inl (v.alike ⟨same _ (by native_decide), fun i hi => same i (by revert i; native_decide)⟩)
  | hurt _ _ out => exact .inr out
  | goes _ _ _ _ alike _ => exact .inl (v.alike alike)

#print axioms late_frozen
#print axioms wakes_rove
end Smb.Level.Surface.Steer
