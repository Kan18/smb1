import Smb.Exec.Play.Ram

/-! Executable definitions (library `SmbExec`, compiled): moved here from `Smb.Model.Play.GameTimer` without change. Definitions only. -/
namespace Smb.Model.Play

/-- One pass of `DigitsMathRoutine`'s add loop: modifier `m` plus digit `d`; the new digit, and what is added to
the next modifier (`$FF`: borrow, 1: carry). -/
def dmDig (m d : UInt8) : UInt8 × UInt8 :=
  if (m + d) &&& 0x80 ≠ 0 then (9, 0xFF) else if 10 ≤ m + d then (m + d - 10, 1) else (m + d, 0)

/-- The clock after one tick (digits `d2 d1 d0` = `$7F8 $7F9 $7FA`), modifiers `0 0 $FF`. -/
def clockTick (d2 d1 d0 : UInt8) : UInt8 × UInt8 × UInt8 :=
  ((dmDig (dmDig (dmDig 0xFF d0).2 d1).2 d2).1, (dmDig (dmDig 0xFF d0).2 d1).1, (dmDig 0xFF d0).1)

/-- The clock reads 000 (the time-up branch `$B79A`). -/
def clockZero (r : Ram) : Prop := (r 0x7F8 ||| r 0x7F9 ||| r 0x7FA) = 0

instance (r : Ram) : Decidable (clockZero r) := by unfold clockZero; infer_instance

/-- **`RunGameTimer` on the tick path**, model cells. -/
def gameTimerApply (r : Ram) (i : UInt16) : UInt8 :=
  if i = 0x787 then 0x18
  else if i = 0x7F8 then (clockTick (r 0x7F8) (r 0x7F9) (r 0x7FA)).1
  else if i = 0x7F9 then (clockTick (r 0x7F8) (r 0x7F9) (r 0x7FA)).2.1
  else if i = 0x7FA then (clockTick (r 0x7F8) (r 0x7F9) (r 0x7FA)).2.2
  else r i

end Smb.Model.Play
