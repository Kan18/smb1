import Smb.Level.Surface.RiseHead

/-!
# On his way up near the floor: behind his head, with one push at most

His feet may push him out of a wall (`$DD41`) and so may his sides, but never both: behind the push of his feet the collision ends. The trip says so by three cells that `$DF4B` leaves
alone. In front of his feet's push the last call was that of `$DEBD` (`$1F4` = `$2F`: `stepPushJ`), and `$9F` = 1; at the start of the sides (`$DD5E`) it was another one, or he has
landed (`pastJ`); that needs the hidden blocks out of the way, which `$DEBD` finds. And the sides have counted `$EB` on.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- A coin, or a hidden block. -/
def caught (u : UInt8) : Bool := u == 0xC2 || u == 0xC3 || u == 0x5F || u == 0x60
def openC (v : VS) : Cells := (0x9F, v) :: restRows.map (fun a => (a, areaV (fun u => !caught u) a)) ++ throughC

/-- `j`, where one of `alts` is known in front of it. -/
def seenOne (j : Joint late) (alts : List Cells) : Joint late where
  cut := { j.cut with pre := fun b => j.cut.pre b && alts.any fun req => req.all fun d => (known Smb.Level.Surface.late.G b d.1).sub d.2 }
  eff a b := j.eff a b ∧ ∃ req ∈ alts, Has req a
  need := j.need
  sound := fun {x c} hpc hpre f hn => by
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hpre
    obtain ⟨p, req, hr, k⟩ := hpre
    exact (j.sound hpc p f hn).mono fun c' ⟨a, b, e⟩ => ⟨a, ⟨b, req, hr, fun d hd => VS.sub_sound (k d hd) (known_mem f.hold d.1)⟩, e⟩

/-- `probing`, and the last call's return address. -/
def stacked : Follow := { flying with held := 0x1F4 :: 0xEB :: flying.held }
def stepC : Cells := [(0x1F4, .set [0x2F]), (0xEB, .set [0, 7, 0xE]), (0x9F, .set [1])]
def stepPushJ : Joint late := seen footPushJ stepC
def pastC : List Cells := [[(0x1F4, bytes (· != 0x2F))], [(0x9F, .set [0])]]
def pastJ : Joint late := seenOne (markJointAt late late_limits 0xDD5E) pastC
def lowJs : List (Station late) := [(.opt, lowLandJ, probing), (.opt, stepPushJ, stacked), (.opt, pastJ, flying), (.opt, sidePushJ, flying), (.opt, poleJ, gripping)]
def lowHs : String := restHs ++ "\npin 1f4\ntrack 1f4\ninline e3e8\ninline debd\ninline df9a\ninline dfa1\n"
def lowOk (v : VS) : Bool := late.tripOk lowHs (some (0xB15D, [{ extEntry 0xB15D 0xF7 with cells := sorted (homeC ++ bodyC) }])) none probing (cuts2 lowJs)
  [{ extEntry 0xDCF6 0xF5 with cells := sorted (openC v) }] []

end Smb.Level.Surface.Falling
