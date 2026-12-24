import Smb.Level.Surface.HaltPole
import Smb.Level.Play.SightEnd

/-!
# A frame of normal control in `last`, at any size, with `$723`, `$755` and `$785`: its cuts

The stations of `SightKit` and `SightEnd`, with four changes: behind the movement he does not climb (`moveS`); he may take hold of the pole (`gripJ`, behind the push, as nothing of the collision comes
behind it), where the scroll lock goes from 0 to 1; whatever hits him finds him in normal control (`guardJoint`); and the flag's routine may set `$0E` to 5 (`slideJ`).
-/
namespace Smb.Level.Surface.Grip
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride
open Smb.Level.Room (lowerCases)
open Smb.Level.Surface.Halt (lastKit moveS poleW slideJ)

/-- A cut that only comes when `$a` is one of `vs`. -/
def guardJoint {A : Area} (J : Joint A) (a : UInt16) (vs : List UInt8) : Joint A where
  cut := { J.cut with pre := fun b => J.cut.pre b && (known A.G b a).sub (.set vs) }
  eff r r' := J.eff r r' ∧ r a ∈ vs
  need := J.need
  sound := by
    intro x c hpc hpre f n
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ hpre
    have m : c.p.ram a ∈ vs := by simpa [VS.mem] using VS.sub_sound h2 (known_mem f.hold a)
    exact (J.sound hpc h1 f n).mono fun c' h => ⟨h.1, ⟨h.2.1, m⟩, h.2.2⟩

/-- `poleFam` with the scroll lock. -/
def gripFam : List Family := [⟨poleW, [⟨[(0x723, .set [0])], [[(0x0E, .set [4]), (0x723, .set [1])]]⟩]⟩]
theorem grip_ok : last.familiesOk (headHints ++ "\ntrack 723\n") .top 0xDE47 0xDE77 0xF5 gripFam = true := by native_decide
def gripJ : Joint last := stretchJoint last grip_ok poleW [(0x723, .set [0])] [[(0x0E, .set [4]), (0x723, .set [1])]] (by native_decide) (by decide) (fun _ => True)
  fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

/-- Behind it. -/
def gripped : Follow := withMore [0x755, 0x71B, 0x71D] (lockHolds { held := loading.held ++ [0x747, 9, 0x70B, 0x70D], loose := [(0x0E, .set [4, 6])] })

theorem last_cool : last.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (lowerCases 0x785) = true := by native_decide
theorem last_hole : last.puts holeCells = true := by native_decide
theorem last_rel : last.puts relCells = true := by native_decide
theorem last_sight : last.loadKeeps seeAll = true := by native_decide

/-- At the enemies. -/
def endG (e : UInt8) : Box := tailBox [] e [(0x70B, .set [0])] [(0x747, .set [0])]
def ends : List Box := ([3, 6, 8, 4] : List UInt8).map endG

end Smb.Level.Surface.Grip
