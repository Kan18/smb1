import Smb.Level.Surface.Whole
import Smb.Level.Room.WideSlow

/-!
# The first bound for World 1-1 over every route

`any_1738`: no clean input shorter than 1738 frames leaves World 1-1. It holds for every way through the level, the bonus pipe's too, and nothing is
assumed. It is not sharp: the best run known leaves at frame 1943.
-/
namespace Smb.Level
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Surface


section
attribute [local irreducible] Room.keptRoom Smb.Bound.Sweep.paint
private theorem held_mem {r : Ram} (m : Room.keptRoom.Mem r) (alt : r 0x752 = 0) (page : r 0x75B = 0) : Smb.Bound.Sweep.Drop.held.Mem r := by
  refine ⟨m.base, fun a => ?_, m.rel⟩
  show (gAt (Smb.Bound.Sweep.paint Room.keptRoom.G [(0x752, .set [0]), (0x75B, .set [0])]) a).mem (r a) = true
  refine Smb.Bound.Sweep.paint_mem (fun t ht => ?_) fun _ => m.glob a
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [VS.mem, alt]
  · simp [VS.mem, page]

theorem fallout_of {c : Plan.Core} (h : Room.Dropped c) : Fallout c :=
  ⟨{ h.entry with ram := ⟨held_mem h.entry.ram.mem h.alt h.page, h.entry.ram.two, h.entry.ram.decimal⟩ }, h.six, h.up⟩
end

/-- The bonus room takes any Mario at least 77 frames. -/
theorem room_leg_77 : RoomLeg 77 := fun L T start hL =>
  (Room.room_leg_slow L T start hL).mono (fun _ _ h => h) fun q c _ ⟨h1, h2, h3⟩ =>
    h3.imp (fun s => ⟨s.1, s.2, h1, h2⟩) fun s => ⟨by omega, fallout_of s.2⟩

/-- **No clean input shorter than 1738 frames leaves World 1-1**, by any route. -/
theorem any_1738 : Plan.CpuCleanBound 1738 :=
  (bound_oneOne 1738).1 (whole (T := 1705) room_leg_77 (by decide) (by decide) (by decide) (fun q n h1 h2 => by omega) (by decide))

#print axioms any_1738
end Smb.Level
