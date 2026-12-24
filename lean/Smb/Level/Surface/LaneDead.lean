import Smb.Level.Surface.LaneKit

/-! # `LaneKit`: a defeated goomba's turn -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem deads0 : (deadKinds 0).all (deadOk soleA 0 (turnR [0] ++ markR) dead0) = true := by native_decide
theorem deads1 : (deadKinds 1).all (deadOk late 1 (turnR [0, 1]) dead1) = true := by native_decide

end Smb.Level.Surface.Lanes
