import Smb.Level.Surface.LateHead
import Smb.Level.Play.Frames

/-!
# The first half of a frame, for his height and vertical speed: the cuts

What changes the cells `vert` from the pause test to the enemies: his routine (`goJ`, exact), a ceiling (`$DCF2`: `$9F` = 1), a block hit from below (`$BDA2`: 0), a brick
broken (`$BE0F`: `$FE`), all three only on the way up, and a landing (`$DD47` to `$DD5E`: `$CE` down to its row, `$9F` = `$433` = `$1D` = 0). Nothing here is about the map.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- His height (with its high byte) and vertical speed with their fractions, and the two gravities. -/
def vert : List UInt16 := [0xCE, 0xB5, 0x416, 0x9F, 0x433, 0x709, 0x70A]

def upC : Cells := [(0x9F, bytes (0x80 ≤ ·))]
def zeroC : Cells := [(0x9F, .set [0])]
def downC : Cells := [(0x9F, bytes fun u => 1 ≤ u && u < 0x80)]

/-! ## Stores to `$9F` on the way up -/

def upFam (w : List (UInt16 × UInt16)) (v : UInt8) : List Family := [⟨w, [⟨upC, [[(0x9F, .set [v])]]⟩]⟩]
def setJ {x : VS} {pc e : UInt16} {s v : UInt8} {w : List (UInt16 × UInt16)} (h : late.familiesOk "" x pc e s (upFam w v) = true)
    (hf : familiesFit (upFam w v) w [[(0x9F, .set [v])]] = true) (hw : saved.all (fun a => !inRanges w a) = true) : Joint late :=
  stretchJoint late h w upC [[(0x9F, .set [v])]] hf hw (fun _ => True) fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

def one9F : List (UInt16 × UInt16) := [(0x9F, 0x9F)]
def blockW : List (UInt16 × UInt16) := [(0x60, 0x61), (0x9F, 0x9F), (0x43C, 0x43D)]
theorem ceiling_ok : late.familiesOk "" .top 0xDCF2 0xDCF6 0xF5 (upFam one9F 1) = true := by native_decide
theorem block_ok : late.familiesOk "" (.set [0, 1]) 0xBDA2 0xBDAB 0xF1 (upFam blockW 0) = true := by native_decide
theorem brick_ok : late.familiesOk "" .top 0xBE0F 0xBE13 0xF1 (upFam one9F 0xFE) = true := by native_decide
def ceilingJ : Joint late := setJ ceiling_ok (by native_decide) (by decide)
def blockJ : Joint late := setJ block_ok (by native_decide) (by decide)
def brickJ : Joint late := setJ brick_ok (by native_decide) (by decide)

/-! ## The landing -/

/-- What `HandlePipeEntry` and the landing write besides: scratch, `$0E`, sounds, his colours, the stomp counter. -/
def landW : List (UInt16 × UInt16) := [(0, 7), (0x0E, 0x0E), (0x1D, 0x1D), (0x9F, 0x9F), (0xCE, 0xCE), (0xFC, 0xFF), (0x1E0, 0x1F5), (0x3C4, 0x3C4), (0x433, 0x433), (0x484, 0x484), (0x6DE, 0x6DE), (0x750, 0x752), (0x75C, 0x760)]
def rested : Cells := [(0x1D, .set [0]), (0x9F, .set [0]), (0x433, .set [0])]
/-- Behind a landing: his height is a multiple of 16, `$C0` at most (a landing asks for less than `$CF`). -/
def landed : Cells := (0xCE, .set ((List.range 13).map fun n => (16 * n).toUInt8)) :: rested
/-- `$0E` = 3 (he goes into a pipe) stays a case of its own up to the return. -/
def landHints : String := headHints ++ "\nreads dee8 e\nsplitcb e dd47 df30 4\n"
def landFam : List Family := [⟨landW, (List.range 0xCF).map fun n =>
  ⟨[(0x0E, .set [8]), (0xCE, .set [n.toUInt8])], [3, 8].map fun g => [(0x0E, .set [g]), (0x1D, .set [0]), (0x9F, .set [0]), (0xCE, .set [n.toUInt8 &&& 0xF0]), (0x433, .set [0])]⟩⟩]
theorem land_ok : late.familiesOk landHints .top 0xDD47 0xDD5E 0xF5 landFam = true := by native_decide
/-- A landing, from a height below `$CF` (`$DCFA` compares it); or he goes into a pipe (`$0E` = 3). -/
def landJ : Joint late := stretchJoint late land_ok landW [(0x0E, .set [8]), (0xCE, bytes (· < 0xCF))] ([3, 8].map fun g => (0x0E, .set [g]) :: landed) (by native_decide) (by decide) (fun _ => True) fun r _ _ k => by
    have hc := mem_bytes.1 (k (0xCE, bytes (· < 0xCF)) (by simp))
    simp only [decide_eq_true_eq] at hc
    refine ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨(r 0xCE).toNat, List.mem_range.2 (UInt8.lt_iff_toNat_lt.1 hc), rfl⟩, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact k _ (by simp)
    · rw [List.mem_singleton.1 hd]; simp [VS.mem]

/-! ## His routine -/

theorem late_move : late.stretchAt frameHints [8] [] = true := by native_decide
def goJ : Joint late := moveJointAt late late_limits [8] late_move
/-- The push out of a wall, by a pixel. -/
theorem late_push : late.pushOk = true := by native_decide
def pushJ : Joint late := pushJoint late late_limits late_push
/-- The start of the collision proper: from here to the block or the ceiling the sign of `$9F` is known. -/
def signJ : Joint late := altJoint (markJointAt late late_limits 0xDC64) [upC, zeroC, downC]

end Smb.Level.Surface.Falling
