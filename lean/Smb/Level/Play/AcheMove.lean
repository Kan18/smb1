import Smb.Level.PushTimer
import Smb.Level.Play.Body

/-! # What a frame does with a hurt Mario while his own routine runs (`Ache.lean` proves it) -/
namespace Smb.Level.Play.Ache
open Smb.Level.Fall Smb.Level.Stride

/-- His routine as in normal control, or without the movement, while his size changes. -/
def Runs (p d : Ram) : Prop := p 0x70B = 0 ∧ Stepped p d ∨ Sizing p d

/-- **What the frame does with him**, if he is hurt still behind it. -/
structure HurtMove (r r' : Ram) : Prop where
  count : r' 9 = r 9 + 1
  timer : (r' 0x747).toNat + 1 = (r 0x747).toNat
  run : ∃ c d z, Drift r c ∧ (∀ a ∈ ([0x0E, 0x70B, 0x723, 0x755, 0x785] : List UInt16), c a = r a) ∧ Runs c d ∧ (z = d ∨ Push.Shoved d z) ∧ Drift z r' ∧ r' 0x785 = z 0x785
  seen : r' 0x755 = r' 0x86 - r' 0x71C ∨ r' 0x755 = r 0x755 ∧ r' 9 &&& 1 = 1
  /-- The scroll is only locked below the screen. -/
  lock : r' 0x723 = r 0x723 ∨ r' 0x723 = 1 ∧ 2 ≤ r' 0xB5

end Smb.Level.Play.Ache
