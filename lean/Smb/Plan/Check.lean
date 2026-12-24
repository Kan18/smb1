import Smb.Plan.Replay
import Smb.Tas

/-!
# The definitions against the TAS

Machine-checked facts about HappyLee's run, as far as the frame it leaves 1-1. They prove
nothing about other runs. They are here to show that the definitions the plan rests on describe
what the model does, and that the arithmetic of the bound is tight.

Each is a `native_decide`: Lean compiles the model and runs it.
-/
namespace Smb.Plan.Check
open Smb Smb.Goal Smb.Plan.Replay

/-- The TAS leaves 1-1 at frame 1,943 exactly, within the no-overflow assumption, and trips no
CPU-side guard on the way. -/
theorem tas_leaves :
    left (at' tasInputs 1942) = false ∧ left (at' tasInputs 1943) = true ∧
      NoOverflow (tasInputs.take 1943) ∧ cpuFault (tasInputs.take 1943) = false := by
  unfold NoOverflow
  native_decide

/-- The `Watch` wrapper does not disturb the run: same RAM after 1,943 frames. -/
theorem watch_agrees :
    (Watch.runFrames (tasInputs.take 1943) ⟨initial, false⟩).nes.ram.toList =
      (at' tasInputs 1943).ram.toList := by
  native_decide

/-- The frames of the TAS, numbered from zero, up to the one in which it leaves. -/
def tasLog : List (Nat × FrameLog) := (List.range 1943).zip (log (tasInputs.take 1943))

/-- **The clock.** From frame 32 to frame 1942 the handler is entered 1,908 times: the 1,907
runs that complete and the one that leaves. No frame has two entries. Frames 42, 612 and 926
have none, and each follows a frame in which the handler called the area clear: the level's own
load, the pipe into the bonus room and the pipe out.

So the completed runs charge 1,907 + 3 = 1,910 frames, the leaving run is entered in frame
32 + 1,910 = 1942, and the exit is first seen at the boundary after it. `Bound M 1910` is exactly
what the TAS achieves. -/
theorem tas_clock :
    ((tasLog.filter fun r => 32 ≤ r.1).map fun r => r.2.entries).sum = 1908 ∧
      ((tasLog.filter fun r => 32 ≤ r.1 && r.2.entries == 0).map fun r => r.1) = [42, 612, 926] ∧
      ((tasLog.filter fun r => 32 ≤ r.1 && r.2.clear).map fun r => r.1) = [41, 611, 925] ∧
      (tasLog.filter fun r => 1 < r.2.entries) = [] ∧
      (tasLog.getLast?.map fun r => (r.1, r.2.entries)) = some (1942, 1) := by
  native_decide

/-- **`Mach NES` follows the NES.** For six handler runs of the TAS, the machine with the NES as
its device has the NES's registers after every instruction and the NES's RAM at the return, and
records no fault. Three of the runs do the area clear and cross a frame boundary. The last is
the leaving run, in which RAM shows the level as left before the handler returns.

The numbers are instructions per run. -/
theorem tas_lockstep :
    [41, 100, 611, 925, 1500, 1942].map (lockstepAt tasInputs) =
      [some ⟨true, 13700, true, false⟩, some ⟨true, 646, false, false⟩,
       some ⟨true, 12468, true, false⟩, some ⟨true, 12440, true, false⟩,
       some ⟨true, 4224, false, false⟩, some ⟨true, 2900, false, true⟩] := by
  native_decide

end Smb.Plan.Check
