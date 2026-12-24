import Smb.Level.Surface.Through
import Smb.Level.Room.Descent
import Smb.Level.Room.DescentStart

/-!
# From the surface into the bonus room

`Piped.sinking`: a state of `surface` in which Mario goes into the pipe is the start of the descent. `into_room`: from there, at least
91 frames later, he has control in the bonus room.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Room

theorem coin_mem {u : UInt8} (h : u < 0x30) : coinSet.mem u = true := slotBound_mem.2 h

theorem hundreds_mem {u : UInt8} (h : 1 ≤ u ∧ u ≤ 9) : (VS.set [1, 2, 3, 4, 5, 6, 7, 8, 9]).mem u = true := by
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  revert h; bv_decide

def pointers (A : Area) : Bool :=
  (gAt A.G 0x750).sub (.set [0xC2]) && (gAt A.G 0x751).sub (.set [0]) && (gAt A.G 0x760).sub (.set [0])
theorem walk_pointers : pointers walk = true := by native_decide
theorem near_pointers : pointers near = true := by native_decide

theorem sinks_in {A : Area} (from_ : startsFrom A = true) (ptr : pointers A = true) {o : UInt8} {n : Nat} {c : Plan.Core} (e : Entry A.Between c)
    (e3 : c.p.ram 0x0E = 3) (t : c.p.ram 0x6DE = 0x30) (p : Clocked o n c.p.ram) (hn : n ≤ 7000) : Sinking c := by
  simp only [pointers, Bool.and_eq_true] at ptr
  obtain ⟨⟨p1, p2⟩, p3⟩ := ptr
  have m := e.ram.mem
  refine ⟨{ e with ram := Entered.between from_ ⟨m.base, e3, fun a _ => m.glob a, m.rel, e.ram.two, e.ram.decimal⟩ t fun d hd => ?_ }, t⟩
  have hc := p.count
  have slot {a : UInt16} (ha : a ∈ slots) : coinSet.mem (c.p.ram a) = true := coin_mem (p.ticking.timer.slots a ha)
  simp only [startCells, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VS.sub_sound p1 (m.glob 0x750)
  · exact VS.sub_sound p2 (m.glob 0x751)
  · simp [VS.mem, p.up]
  · exact VS.sub_sound p3 (m.glob 0x760)
  · exact hundreds_mem (p.ticking.timer.digits.hundreds_pos (by omega))
  · exact slot (by decide)
  · exact slot (by decide)
  · exact slot (by decide)

theorem Piped.sinking {o : UInt8} {m n : Nat} {c : Plan.Core} (h : Piped m c) (p : Clocked o n c.p.ram) (hn : n ≤ 7000) : Sinking c := by
  rcases h.entry with ⟨e, _, _⟩ | e
  · exact sinks_in walk_starts walk_pointers e h.engine h.timer p hn
  · exact sinks_in near_starts near_pointers e h.engine h.timer p hn

/-- **Down the pipe, and the bonus room loads**: control there comes 91 frames later at the earliest. -/
theorem into_room (T start : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Sinking c) fun q c => start + 91 ≤ q ∧ RoomStart c :=
  Leg.comp (B := fun q c => start + 48 ≤ q ∧ Leaving c) ((descent_leg T start).mono (fun _ _ h => h) fun _ _ _ h => .inl h)
    ((room_load T (start + 48)).mono (fun _ _ h => h) fun _ _ _ h => ⟨by omega, h.2⟩)

#print axioms Piped.sinking
#print axioms into_room
end Smb.Level.Surface
