import Smb.Level.Play.PrizeTail
import Smb.Level.Play.IdleHints

/-!
# The number of the sixth slot stays 0: what is run

`$131`, the time of the sixth slot's number, is set only by what scores in that slot. In `bare`, where no block has a power-up, with the sixth slot empty or holding the flagpole's flag (`$30`) or the star flag (`$31`), a frame
leaves a 0 there alone, whatever the other slots hold. The pieces are those of `Prize`.
-/
namespace Smb.Level.Play.Prize
open Smb.Level.Play.Idle
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- What the sixth slot holds: nothing, or one of the flags. -/
def sixAlts : List Cells := [[(0x14, .set [0])], [(0x1B, .set [0x30, 0x31])]]
def sixZero : UInt16 × VS := (0x131, .set [0])
def sixM : Follow := { taskM with held := 0x131 :: taskM.held }
def sixHeadM : Follow := { taskM with held := 0x14 :: 0x1B :: sixM.held }
def sixPlayJs : List (Station bare) := [(.gate, playJ, sixHeadM)]
def sixHints : String := movedHints ++ "\npin 131 131\ntrack 131 131\ntrack 14 14\ntrack 1b 1b\n"

def sixHeadOk (e : List UInt8) : Bool := bare.tripOk movedHints (some (0xAEF6, [pieceBox 0xAEF6 []])) none sixHeadM (cuts2 sixPlayJs) [startBox [Idle.early, (0x0E, .set e)]] []
def sixFoesOk (l : Cells) : Bool := bare.tripOk sixHints (some (0xAF10, [pieceBox 0xAF10 []])) none sixM [] [pieceBox 0xAEF6 (sixZero :: l)] []
def sixDrawnOk : Bool := bare.tripOk movedHints (some (0xAF35, [pieceBox 0xAF35 []])) none sixM [] [pieceBox 0xAF10 []] []
def sixLastOk : Bool := upless.tripOk movedHints none none sixM (cuts2 (lastJs sixM)) [Shrink.box 0xAF35 0xF9 [hundreds, Idle.early]] []

end Smb.Level.Play.Prize
