import Smb.Level.Surface.StrollHighLeg
import Smb.Level.Surface.StrollDoor

/-!
# From a high grab to the door, at any screen edge from `$B7C` and any size

`high_seen_door`: 151 moves of `$77F`: 61 while the flag comes down, 25 on the pole behind it, and 65 from its foot.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.SpeedLink (HC hc)

variable {c : Plan.Core}

/-- A high grab with the screen's left edge from `$B7C` to `$C49`. -/
def HighSeen (c : Plan.Core) : Prop := ∃ y, HighAny 0xB7C 0xC49 y c
/-- A high grab with the screen so far behind that it holds him at the pole. -/
def HighStuck (c : Plan.Core) : Prop := ∃ y, HighAny 0xB6B 0xB7B y c

/-- **From a high grab to the door: 151 moves of `$77F`.** -/
theorem high_seen_door (N E m : Nat) : Leg oneOne 1910 (fun q c => HighSeen c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 151) E q c.p.ram := by
  rintro q c ⟨⟨y, h⟩, h2⟩
  have a := (high_any_leg y N E m).mono (fun _ _ h => h) (E' := fun q c => ((∃ v s, PoleFoot v s c ∧ (hc s).L ≤ 0xC49 ∧ s 0x45 ∈ ([0, 1, 2, 3] : List UInt8)) ∧ m ≤ count c.p.ram ∧
    Phased (N + 86) E q c.p.ram) ∨ (Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 151) E q c.p.ram)) fun _ _ _ h => .inl h
  exact (a.comp ((foot_leg (N + 86) E m).mono (fun _ _ ⟨⟨v, s, k, l, d⟩, h⟩ => ⟨⟨v, s, k, l, (by decide : ∀ v ∈ ([0, 1, 2, 3] : List UInt8), v ∈ Home.dirs) _ d⟩, h⟩)
    fun _ _ _ x => ⟨x.1.1, x.2.1, x.2.2⟩)) q c ⟨h, h2⟩

/-- **Held at the pole**: as many moves as one likes. -/
theorem high_held_door (T : Nat) (hT : 1 ≤ T) (N E m : Nat) : Leg oneOne 1910 (fun q c => HighStuck c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 61 + T) E q c.p.ram := by
  rintro q c ⟨⟨y, h⟩, h2⟩
  exact high_stuck_leg y T N E m hT q c ⟨h, h2⟩

#print axioms high_seen_door
#print axioms high_held_door
end Smb.Level.Surface.Home
