import Smb.Level.Play.BounceFoe0
import Smb.Level.Play.BounceFoe1
import Smb.Level.Play.BounceFoe2
import Smb.Level.Play.BounceFoe3
import Smb.Level.Play.BounceFoe4
import Smb.Level.Play.BounceFoe5
import Smb.Level.Play.BounceTail
import Smb.Level.Play.BounceStart

/-!
# The second half of a frame, with its checks

`passing_tail`: `tail_blocks` with all its checks run. What is asked for at `$AEF6`: `$746` = 0, no fireworks in the slots, 100 or more on the timer, and that both slots are somewhere on their way
(`Life`), which every rest, bounce and brick is. Nothing here is about one level.
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play.Idle Smb.Level.Play.Shrink

theorem first_ok : passing.tripOk foeHints (some (0xAF05, [foeBox 0 0xAF05 0])) none quietM [] [slotBox 0xAEF6 .top (coolC 0)] [] = true := by native_decide
theorem look_ok : passing.tripOk sizeHints (some (0xAF19, [slotBox 0xAF19 .top []])) none quietM [] [slotBox 0xAF10 .top []] [] = true := by native_decide
theorem rest_ok : passing.tripOk sizeHints (some (0xAF6F, [slotBox 0xAF6F .top []])) none restM (cuts2 (restJs restM)) [slotBox 0xAF29 .top [Idle.hundreds]] [] = true := by native_decide
theorem last_ok : (([(0x340, .set [0]), (0x773, .set [6])] : Cells).all fun d => passing.tripOk sizeHints none none restM [] [endBox d] []) = true := by native_decide

theorem foes_ok : FoesOk where
  first := ⟨_, first_ok⟩
  foe k := by match k with
    | 0 => exact foe0_ok
    | 1 => exact foe1_ok
    | 2 => exact foe2_ok
    | 3 => exact foe3_ok
    | 4 => exact foe4_ok
    | 5 => exact foe5_ok
  num k := by match k with
    | 0 => exact ⟨_, num0_ok⟩
    | 1 => exact ⟨_, num1_ok⟩
    | 2 => exact ⟨_, num2_ok⟩
    | 3 => exact ⟨_, num3_ok⟩
    | 4 => exact ⟨_, num4_ok⟩
    | 5 => exact ⟨_, num5_ok⟩
  score k := by match k with
    | 0 => exact ⟨_, score0_ok⟩
    | 1 => exact ⟨_, score1_ok⟩
    | 2 => exact ⟨_, score2_ok⟩
    | 3 => exact ⟨_, score3_ok⟩
    | 4 => exact ⟨_, score4_ok⟩
    | 5 => exact ⟨_, score5_ok⟩
theorem pieces_ok : RestOk := ⟨⟨_, look_ok⟩, ⟨_, rest_ok⟩, fun d hd => ⟨_, List.all_eq_true.1 last_ok d hd⟩⟩

/-- **The second half of a frame.** -/
theorem passing_tail {c : Plan.Core} (h : Stand 0xAEF6 .top c) (cool : Cool 0 c.p.ram) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) (l : ∀ k, Life k maxRuns c.p.ram) :
    Thru passing.spec [] c (passing.Ran Tail c.p.ram) := tail_blocks foes_ok pieces_ok h cool h1 l

theorem without_mem {v : VS} {u : UInt8} (h : v.mem u = true) (n : u ≠ 0x16) (s : isTop v = false) :
    (match v with | .set l => VS.set (l.filter (· != 0x16)) | .top => VS.set []).mem u = true := by
  cases v with
  | top => exact absurd s (by decide)
  | set l => exact set_mem.2 (List.mem_filter.2 ⟨set_mem.1 h, by simpa using n⟩)
theorem kinds_known : (foeSlots.all fun j => !isTop (gAt passing.G j.kind)) = true := by native_decide

/-- `Cool`, from the kinds alone. -/
theorem cool_of {r : Ram} (m : passing.Mem r) (h : ∀ k : Foe, r k.kind ≠ 0x16) : Cool 0 r := fun d hd => by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hd
  exact without_mem (m.glob j.kind) (h j) (by simpa using List.all_eq_true.1 kinds_known j (mem_foeSlots j))

#print axioms cool_of
#print axioms passing_tail
end Smb.Level.Play.Bounce
