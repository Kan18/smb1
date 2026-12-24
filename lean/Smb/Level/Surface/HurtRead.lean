import Smb.Level.Surface.HurtTail
import Smb.Level.Play.HurtTurns
import Smb.Level.Surface.LateStep

/-! # An injury in `late` (Play/HurtTurns.lean) -/
namespace Smb.Level.Surface.Hurts
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

attribute [local irreducible] late last in
/-- **The enemies' half of a frame that ends with an injury**, for any size and any contact. -/
theorem injured {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0)
    (w : c.p.ram 0x791 = 0 ∨ c.p.ram 0x791 = 1) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → Injured c.p.ram c'.p.ram) := by
  rw [late_spec, ← last_spec]
  exact lastHurts.injured (fun _ => True.intro) (Area.routine last_loader) tails legs h.here h.flags (h.mem.widen late_last) b e z z7 w

#print axioms injured
end Smb.Level.Surface.Hurts
