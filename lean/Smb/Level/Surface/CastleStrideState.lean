import Smb.Level.Surface.CastleStride

/-! # The walk behind the pole: his states between two frames, and what a movement does to them -/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Map (Known)

deriving instance ReflBEq, LawfulBEq for Fall
deriving instance ReflBEq, LawfulBEq for Pacer

theorem one_of {l : Cells} {r : Ram} (h : Known l r) {a : UInt16} {v : UInt8} (m : (a, VS.set [v]) ∈ l) : r a = v := by simpa [VS.mem] using h _ m
theorem one_mem {v : UInt8} {u : UInt8} (h : u = v) : (VS.set [v]).mem u = true := by simp [VS.mem, h]
theorem part_mem {α : Type} {l : List α} {x : α} (h : x ∈ l) (m : Nat) (hm : 0 < m) : ∃ k < m, x ∈ (l.zipIdx.filter fun d => d.2 % m == k).map (·.1) := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  refine ⟨i % m, Nat.mod_lt _ hm, List.mem_map.2 ⟨(x, i), List.mem_filter.2 ⟨?_, by simp⟩, rfl⟩⟩
  rw [List.mem_zipIdx_iff_getElem?]; simp [← e, hi]
theorem fit_noLock {l : Cells} {r : Ram} (h : ∀ d ∈ l, d.1 ≠ 0x723 → d.2.mem (r d.1) = true) : ∀ d ∈ noLock (setAll l), d.2.mem (r d.1) = true := by
  intro d hd
  obtain ⟨hd, n⟩ := List.mem_filter.1 hd
  rcases mem_sets hd with hd | hd
  · exact h d hd (by simpa using n)
  · exact absurd hd List.not_mem_nil

/-! ## The states -/

/-- The states of the walk with what `$700` may be. -/
def paces : List (Pacer × List UInt8) := walkList.map (fun s => (s, [s.xa])) ++ startList

def bodyCells : Cells := [(0x490, .set [0xFF]), (0x70B, .set [0]), (0x74E, .set [1]), (0x783, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])]

/-- His height: on the block, on the ground behind it, or between them. -/
inductive Height (s : Pacer) (r : Ram) : Prop
  | block : s.st = 0 → s.px < 0x6D → r 0xCE = 0xA0 → r 0x9F = 0 → (r 0x433 = 0 ∨ s.px = 0x6B) → Height s r
  | ground : s.st = 0 → 0x6E ≤ s.px → r 0xCE = 0xB0 → r 0x9F = 0 → Height s r
  | air (f : Fall) : s.st = 2 → 0x6D ≤ s.px → f ∈ falls → r 0xCE = f.y → r 0x9F = f.w → r 0x433 = f.f → r 0x70A = f.g →
      (s.px = 0x6D → ∃ n, (s, n) ∈ beside ∧ f ∈ layer n) → Height s r

/-- Between two frames of the walk, but for the map: his state, and the screen's left edge `$22` pixels or more to his left. -/
structure Walking (s : Pacer) (xs : List UInt8) (r : Ram) : Prop where
  state : (s, xs) ∈ paces
  cells : Known (s.cells xs) r
  body : Known bodyCells r
  height : Height s r
  edge : ∃ n ∈ edges, Known (edgeCells n) r ∧ n + 0x22 ≤ 0xC00 + s.px

/-- What a movement does. The screen goes `u` pixels, no more than he, and `$73D` counts them. -/
structure Moved (s : Pacer) (a b : Ram) (t : Pacer) : Prop where
  next : t ∈ s.next
  cells : Known (t.cells [t.xa]) b
  body : Known bodyCells b
  height : Height t b
  edge : ∃ n ∈ edges, ∃ u, Known (edgeCells n) a ∧ Known (edgeCells (n + u)) b ∧ n + 0x22 ≤ 0xC00 + s.px ∧ s.px + u ≤ t.px ∧ (b 0x73D).toNat = (a 0x73D).toNat + u
  engine : b 0x0E = 5
  pull : b 0x70A = a 0x70A

theorem walk_fact {s : Pacer} {xs : List UInt8} (h : (s, xs) ∈ paces) :
    0x6B ≤ s.px ∧ s.px < 0xC3 ∧ s.v ≤ 0x19 ∧ s.moved.v ≤ 0x19 ∧ s.px ≤ s.moved.px ∧ s.moved.px ≤ s.px + 2 ∧ s.moved.face = 1 ∧
      (s.moved.md = 1 ∨ s.moved.md = 2) ∧ (s.md = 1 ∨ s.md = 2) ∧ s.nib < 16 ∧ (0x6C ≤ s.px ∨ s.moved.px < 0x6D) ∧ (s.st = 0 ∨ s.st = 2) := by
  have m : s ∈ walkList ++ startList.map (·.1) := by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨t, ht, e⟩ := List.mem_map.1 h
      cases e; exact List.mem_append_left _ ht
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
  have := List.all_eq_true.1 walk_facts s m
  simpa [and_assoc] using this

theorem startFace_ok : (startList.all fun s => s.1.face == 2 && s.1.px == 0x6B && s.1.st == 0) = true := by native_decide
theorem walkFace_ok : (walkList.all fun s => s.face == 1) = true := by native_decide

theorem face_of {s : Pacer} {xs : List UInt8} (h : (s, xs) ∈ paces) : s.face = 1 ∨ s.face = 2 := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    cases e; exact .inl (by simpa using List.all_eq_true.1 walkFace_ok _ ht)
  · have := List.all_eq_true.1 startFace_ok _ h
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact .inr this.1.1

theorem gone_of {s : Pacer} {xs : List UInt8} (h : (s, xs) ∈ paces) : s.gone.toNat + s.px = s.moved.px ∧ (s.gone = 0 ∨ s.gone = 1 ∨ s.gone = 2) := by
  obtain ⟨-, -, -, -, a, b, -⟩ := walk_fact h
  have : s.moved.px - s.px = 0 ∨ s.moved.px - s.px = 1 ∨ s.moved.px - s.px = 2 := by omega
  unfold Pacer.gone
  rcases this with e | e | e <;> rw [e] <;> refine ⟨?_, by decide⟩ <;> simp <;> omega


section
attribute [local irreducible] last way falls beside walkList startList

theorem small {v : UInt8} (h : v ≤ 0x19) : (upTo 0 0x19).mem v = true := by
  have : ∀ v ∈ allBytes, v ≤ 0x19 → (upTo 0 0x19).mem v = true := by native_decide
  exact this v (Play.mem_allBytes _) h

theorem glob0 {r : Ram} (m : last.Mem r) : r 0x70E = 0 ∧ r 0x704 = 0 ∧ r 0x716 = 0 ∧ r 0x70A ∈ pulls := by
  have g {a : UInt16} {l : List UInt8} (h : (gAt last.G a).sub (.set l) = true) : r a ∈ l := by simpa [VS.mem] using VS.sub_sound h (m.glob a)
  have a : r 0x70E ∈ [(0 : UInt8)] := g (by native_decide)
  have b : r 0x704 ∈ [(0 : UInt8)] := g (by native_decide)
  have c : r 0x716 ∈ [(0 : UInt8)] := g (by native_decide)
  exact ⟨by simpa using a, by simpa using b, by simpa using c, g (by native_decide)⟩

end

end Smb.Level.Surface.Home
