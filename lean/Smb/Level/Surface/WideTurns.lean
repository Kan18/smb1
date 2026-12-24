import Smb.Level.Surface.WideCounted
import Smb.Level.Surface.UnitTrailTick

/-!
# `Strides` from the frames of `UnitTrailTick`

`strides_of_turns`: the structure `Strides` from `FullTurn`, which is `Steer.Turn` with four facts more. They are true of a frame, but `Steer.Turn` does not say them, and they cannot be read off
from what it says: `$09` changes in a frame of the path, `$747` and `$756` are 0 behind it, `$747` is 0 behind the frame of the grab, and `$0E` is 3 or 6 at the END of a frame that takes him
into a pipe or a hole (`Steer.Turn` says it at the enemies). `Steer.Clear` leaves out the frames that stop him, so that case stands beside it.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface

variable {X : Smb.Level.Cls}

/-- **`Steer.Turn` as `Strides` needs it.** -/
inductive FullTurn (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ Steer.all, r' a = r a)
  | goes (s q : Ram) (same : Steer.Same r s) (real : Steer.Real s q r') (does : r' 0x0E = 8) (turn : r' 0x09 ≠ r 0x09) (free : r' 0x747 = 0) (small : r' 0x756 = 0)
  | grabs (s q : Ram) (same : Steer.Same r s) (at_ : Steer.Grabs s q) (does : r' 0x0E = 4 ∨ r' 0x0E = 5) (height : r' 0xCE = Smb.Sim.SideClimb.sideInput q 0xCE) (free : r' 0x747 = 0)
  | leaves (does : r' 0x0E = 3 ∨ r' 0x0E = 6)

/-- Behind the frame of the grab: where it came from. -/
def Seized (_ : Nat) (c : Plan.Core) : Prop := ∃ r s q, Steer.Same r s ∧ Steer.Grabs s q ∧ c.p.ram 0xCE = Smb.Sim.SideClimb.sideInput q 0xCE

private theorem calm_cells : ∀ a ∈ ([0x0E, 0x747, 0x756] : List UInt16), a ∈ Steer.all := by native_decide

/-- **`Strides` with the paths of `Steer.Trail`.** -/
theorem strides_of_turns (tick : ∀ {k q c c'}, 1246 ≤ q → q < 1416 → Nearing q c → X q c → Steer.Trail k c.p.ram → Tick oneOne c 1 c' → FullTurn c.p.ram c'.p.ram ∨ Arrested c') :
    Strides X (fun k _ c => Steer.Trail k c.p.ram) Seized where
  tick := fun {k q c c'} lo hi h x tr t => by
    rcases tick lo hi h x tr t with y | y
    · cases y with
      | paused same =>
        have s (a : UInt16) (m : a ∈ ([0x0E, 0x747, 0x756] : List UInt16)) := same a (calm_cells a m)
        exact .paused ⟨(s _ (by decide)).trans h.calm.engine, (s _ (by decide)).trans h.calm.timer, (s _ (by decide)).trans h.calm.small⟩
          (tr.paused (Steer.of_all same).alike)
      | goes s p same real does turn free small => exact .goes turn ⟨does, free, small⟩ (tr.next same.alike real)
      | grabs s p same at_ does height free => exact .grabs does free (fun low => tr.grab same.alike at_ (by rw [← height]; exact low)) ⟨_, s, p, same, at_, height⟩
      | leaves does => exact .leaves does
    · exact .halts y

#print axioms strides_of_turns
end Smb.Level.Surface.Wide
