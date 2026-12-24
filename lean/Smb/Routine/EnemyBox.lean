import Smb.Data.ProofRom
import Smb.Routine.PlayerAux

/-!
# The enemy's box, in the ROM's own code

`GetEnemyBoundBox` (`$E243`) as called at `$C8EE` for slot 0 or 1. `Boxed`, proved in `EnemyBox0` and `EnemyBox1` for the three rows of `$E1FD` a goomba can have: when it is back at `$C8F1`, the enemy is partly off the screen
(`$3D8+k` is not 0), or both edges of its box are left of the left edge of a player who stands at least 13 pixels to its right.
-/
namespace Smb.Routine.EnemyBox
open Smb.Routine

def callCode : List UInt8 := smbPrg% 0xC8EE 3
/-- `$E1FD`: `BoundBoxCtrlData`. -/
def boxData : List UInt8 := smbPrg% 0xE1FD 48
/-- `$E243` to `$E324`. -/
def boxCode : List UInt8 := smbPrg% 0xE243 226

def at16 (page low : UInt8) : UInt16 := page.toUInt16 <<< 8 ||| low.toUInt16

/-- What the turn has computed before the call, for the object `x` = slot + 1: its place on the screen and the four bits for left and right. -/
structure Seen (ram : UInt16 → UInt8) (x : UInt8) : Prop where
  rel : ram 0x3AE = objX ram x - ram 0x71C
  bits : ram 0x3D1 &&& (0x0F : UInt8) = (gxoBits ram x) >>> (4 : UInt8)
  edge : at16 (ram 0x71B) (ram 0x71D) = at16 (ram 0x71A) (ram 0x71C) + 255
  small : ram 0x71A < 0x40 ∧ objPage ram x < 0x40

/-- The result: `u` the masked offscreen bits, `l` and `r` the box's edges. -/
def Clear (ram : UInt16 → UInt8) (x u l r : UInt8) : Prop :=
  ∀ m : UInt16, at16 (objPage ram x) (objX ram x) + 13 ≤ m → at16 (ram 0x71A) (ram 0x71C) ≤ m → m - at16 (ram 0x71A) (ram 0x71C) ≤ 239 →
    u ≠ 0 ∨ l < (m - at16 (ram 0x71A) (ram 0x71C)).toUInt8 + 2 ∧ r < (m - at16 (ram 0x71A) (ram 0x71C)).toUInt8 + 2

/-- Back from the call, with the result in the cells `u`, `l` and `r`. -/
def Boxed (ram : UInt16 → UInt8) (x : UInt8) (u l r : UInt16) (f : Plain) : Prop :=
  f.regs.pc = 0xC8F1 ∧ f.bad = false ∧ Clear ram x (f.ram u) (f.ram l) (f.ram r)

def boxRun (s : Plain) : Plain := ((CPU.runTo (σ := Plain) 0xC8F1 120).run s).2

end Smb.Routine.EnemyBox
