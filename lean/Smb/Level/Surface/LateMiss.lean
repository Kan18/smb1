import Smb.Level.Surface.LateStep

/-!
# `PlayerEnemyCollision` when Mario's box lies to the right of the enemy's

The call at `$C8F7` in the turn of slot 0 or 1, whatever the slot holds by then, up to the return at `$C8FA`, in the ROM's own code. The boxes are the ones in
memory: Mario's edges in `$4AC` and `$4AE`, the enemy's in `$4B0` and `$4B2` (4 bytes per slot).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def boxLeft (k : Foe) : UInt16 := 0x4B0 + 4 * k.val.toUInt16
def boxRight (k : Foe) : UInt16 := 0x4B2 + 4 * k.val.toUInt16
/-- The offscreen bits with the mask of the box routine: not 0, and there is no collision. -/
def unseen (k : Foe) : UInt16 := 0x3D8 + k.val.toUInt16

def span (a b : Nat) : List UInt8 := ((List.range 256).filter fun n => a ≤ n && n < b).map Nat.toUInt8
def apartC (k : Foe) (m : Nat) (q : (Nat × Nat) × (Nat × Nat)) : Cells :=
  [(boxLeft k, .set (span q.1.1 q.1.2)), (boxRight k, .set (span q.2.1 q.2.2)), (0x4AC, .set [m.toUInt8]), (0x4AE, .set (span m (m + 16)))]
def unseenC (k : Foe) : Cells := [(unseen k, .set [1, 4, 8, 0x40, 0x44, 0x48])]

/-- All but the scratch cells, the stack below the call and the slot's `Enemy_CollisionBits`. -/
def missKept (k : Foe) : List UInt16 :=
  ((List.range 0x800).map Nat.toUInt16).filter fun a => 8 ≤ a && !(0x1E0 ≤ a && a ≤ 0x1F7) && a != 0x491 + k.val.toUInt16
def missTail (k : Foe) : Cells := backC ++ turnC k

/-- Where the enemy's two edges may be, below `m`, in sets that the analysis can hold. -/
def below (m : Nat) : List ((Nat × Nat) × (Nat × Nat)) :=
  if m ≤ 128 then [((0, m), (0, m))] else [((0, 128), (0, 128)), ((0, 128), (128, m)), ((128, m), (0, 128)), ((128, m), (128, m))]
def missCases (k : Foe) (lo n : Nat) : List Case :=
  (List.range n).flatMap fun i => (below (lo + i)).map fun q => tailCase (missTail k) (apartC k (lo + i) q) [[]]
def missOk (k : Foe) (cs : List Case) : Bool := late.familiesOk "" (.set [k.x]) 0xC8F7 0xC8FA 0xF7 (famOf (missKept k) cs)

theorem missKept_low : ([0, 1] : List Foe).all (fun k => (missKept k).all (· < 0x800)) = true := by native_decide
theorem unseen_ok : ([0, 1] : List Foe).all (fun k => missOk k [tailCase (missTail k) (unseenC k) [[]]]) = true := by native_decide

end Smb.Level.Surface
