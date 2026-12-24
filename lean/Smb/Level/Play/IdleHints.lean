import Smb.Level.Play.EndingPhaseCuts

/-! # The hints for a frame in which an interrupted or a small Mario is moved (see `IdleCuts`) -/
namespace Smb.Level.Play.Idle

/-- Where his routine ends the slide (`$B8AA`) and where he is lost down a hole (`$B1B8`) the new value of `$0E` is kept apart from the others. -/
def movedHints : String := goingHints ++ "\nsplitcr e b8aa b8b6\nsplitcr e b1b8 b1c8\n"

end Smb.Level.Play.Idle
