import Smb.Level.Room.Side
import Smb.Level.Room.Kept

/-!
# What play in the bonus room has to supply for the way into the side pipe

`aside` is `openRoom` with `$0E = 2` and the sets of `roomKept` and `sideStart`. Play in the room does not change the cells of `roomKept`
(`keptRoom_handler`).
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The cells of which `openRoom` says less than `aside`, besides those of `roomKept` and the count. -/
def sideStart : Cells := [(0x0E, .set [2]), (0x1D, .set [0]), (0xB5, .set [1]), (0x759, .set [0]), (0x7F8, .set [2, 3, 4, 5, 6, 7, 8, 9]),
  (0x7F9, below 10), (0x30, coinSet), (0x31, coinSet), (0x32, coinSet)]

theorem paint_in {A : Area} {l : Cells} {r : Ram} (m : A.Mem r) (cells : ∀ d ∈ l, d.2.mem (r d.1) = true) : Area.Mem { A with G := paint A.G l } r :=
  ⟨m.base, fun a => paint_mem (g := A.G) (fun _ ht => cells _ ht) fun _ => m.glob a, m.rel⟩

/-- An area with one more relation. -/
theorem with_coins {A : Area} {t : String} {r : Ram} (m : A.Mem r) (h : ∀ a ∈ ([0x30, 0x31, 0x32] : List UInt16), coinSet.mem (r a) = true) :
    Area.Mem { A with text := t, rels := A.rels.push coinTie } r := by
  refine ⟨m.base, m.glob, fun n hn => ?_⟩
  have size : (A.rels.push coinTie).size = A.rels.size + 1 := Array.size_push ..
  have hn : n < A.rels.size + 1 := size ▸ hn
  show RelOk (A.rels.push coinTie)[n]! r
  rcases Nat.lt_succ_iff_lt_or_eq.1 hn with lt | rfl
  · rw [getElem!_pos _ n (by rw [size]; omega), Array.getElem_push_lt lt, ← getElem!_pos A.rels n lt]; exact m.rel n lt
  · rw [getElem!_pos _ _ (by rw [size]; omega), Array.getElem_push_eq]
    refine ⟨⟨_, List.mem_singleton.2 rfl, fun d hd => ?_⟩, fun h => (by cases h)⟩
    have hd : d ∈ [(0x30, coinSet), (0x31, coinSet), (0x32, coinSet)] := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact h _ (by simp)

section
attribute [local irreducible] paint openRoom roomKept
/-- `openRoom` with the cells of `roomKept`. -/
theorem kept_of {c : Plan.Core} (e : Entry openRoom.Between c) (cells : ∀ d ∈ roomKept, d.2.mem (c.p.ram d.1) = true) : Entry keptRoom.Between c :=
  { e with ram := ⟨paint_in e.ram.mem cells, e.ram.two, e.ram.decimal⟩ }
end

private theorem side_sets : sideCells.all (fun d => d.1 == 0x6DE || sideStart.any fun s => s.1 == d.1 && s.2.sub d.2) = true := by native_decide
private theorem side_top : sideCells.all (fun d => d.1 != 0x6DE || (match d.2 with | .top => true | _ => false)) = true := by native_decide

theorem side_cells {r : Ram} (cells : ∀ d ∈ sideStart, d.2.mem (r d.1) = true) : ∀ d ∈ sideCells, d.2.mem (r d.1) = true := by
  intro d hd
  have s := List.all_eq_true.1 side_sets d hd
  have t := List.all_eq_true.1 side_top d hd
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at s t
  rcases s with s | ⟨x, hx, x1, x2⟩
  · have t := t.resolve_left fun h => h s
    revert t; cases d.2 with
    | top => intro _; rfl
    | set l => intro t; cases t
  · rw [← x1]; exact VS.sub_sound x2 (cells x hx)

theorem coins_low {r : Ram} (cells : ∀ d ∈ sideStart, d.2.mem (r d.1) = true) : ∀ a ∈ ([0x30, 0x31, 0x32] : List UInt16), coinSet.mem (r a) = true := by
  intro a ha
  refine cells (a, coinSet) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp [sideStart]

section
attribute [local irreducible] paint keptRoom sideCells
/-- **The start of the side walk.** Play in the room, with `$0E = 2`. -/
theorem Siding.of_room {c : Plan.Core} (e : Entry keptRoom.Between c) (cells : ∀ d ∈ sideStart, d.2.mem (c.p.ram d.1) = true)
    (count : c.p.ram 0x6DE = 0xA0 ∨ c.p.ram 0x6DE = 0) : Siding c :=
  ⟨{ e with ram := ⟨with_coins (paint_in e.ram.mem (side_cells cells)) (coins_low cells), e.ram.two, e.ram.decimal⟩ }, count⟩
end

#print axioms kept_of
#print axioms Siding.of_room
end Smb.Level.Room
