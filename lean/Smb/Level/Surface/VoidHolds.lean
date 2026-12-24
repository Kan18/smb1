import Smb.Level.Surface.VoidKit
import Smb.Level.Surface.BedCellsHolds

/-!
# What `void` says more than `last`: `Voided`

`Voided r`: the `sheet`, and the two slots of hit blocks (`Slot`). `void_mem`: `void` is `last` with it. `Risen.voided`: it holds when he comes out of the exit pipe.
-/
namespace Smb.Level.Surface.Void
set_option maxRecDepth 12000
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Smb.Level.Room

/-- `void` without the slots. -/
def drawn : Area := entriesFor (.ofText (noEnd (sheet.text lastText))) [tail1, tail2]

/-- One of the rows of relation `n`. -/
def Slot (n : Nat) (r : Ram) : Prop := ∃ row ∈ void.rels[n]!.rows, ∀ d ∈ row, d.2.mem (r d.1) = true

/-- **What is kept**, whatever he does. -/
structure Voided (r : Ram) : Prop where
  map : sheet.Holds r
  zero : Slot 8 r
  one : Slot 9 r

set_option maxRecDepth 100000 in
theorem sheet_drawn : sheetOk last drawn sheet = true := by native_decide

/-- `B` is `D` with the relations 8 and 9. -/
def slotsOk (D B : Area) : Bool :=
  decide (D.G.size ≤ 0x800) && decide (B.G.size ≤ 0x800) && (D.world == B.world && D.level == B.level) && decide (D.rels.size = 8 ∧ B.rels.size = 10) &&
  ((List.range 8).all fun n => decide (B.rels[n]! = D.rels[n]!)) && (!(B.rels[8]!).buf && !(B.rels[9]!).buf) &&
  (List.range 0x800).all fun i => decide (gAt B.G i.toUInt16 = gAt D.G i.toUInt16)
/-- One of the rows of relation `n` of `B`. -/
def RowOf (B : Area) (n : Nat) (r : Ram) : Prop := ∃ row ∈ B.rels[n]!.rows, ∀ d ∈ row, d.2.mem (r d.1) = true

theorem slots_mem {D B : Area} (h : slotsOk D B = true) {r : Ram} : B.Mem r ↔ D.Mem r ∧ RowOf B 8 r ∧ RowOf B 9 r := by
  simp only [slotsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, h7⟩, b8, b9⟩, h8⟩ := h
  have g (a : UInt16) : gAt B.G a = gAt D.G a := by
    by_cases l : a.toNat < 0x800
    · have := h8 a.toNat l; rwa [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this
    · rw [Due.beyond h1 (Nat.le_of_not_lt l), Due.beyond h2 (Nat.le_of_not_lt l)]
  constructor
  · exact fun m => ⟨⟨by have := m.base; unfold Area.Base at this ⊢; rwa [h3, h4], fun a => g a ▸ m.glob a, fun n hn => by rw [← h7 n (by omega)]; exact m.rel n (by omega)⟩,
      (m.rel 8 (by omega)).1, (m.rel 9 (by omega)).1⟩
  · rintro ⟨d, z, o⟩
    refine ⟨by have := d.base; unfold Area.Base at this ⊢; rwa [← h3, ← h4], fun a => (g a).symm ▸ d.glob a, fun n hn => ?_⟩
    by_cases l : n < 8
    · rw [h7 n l]; exact d.rel n (by omega)
    · rcases (by omega : n = 8 ∨ n = 9) with rfl | rfl
      · exact ⟨z, fun k => by rw [b8] at k; cases k⟩
      · exact ⟨o, fun k => by rw [b9] at k; cases k⟩

set_option maxRecDepth 100000 in
theorem slots_ok : slotsOk drawn void = true := by native_decide
theorem void_mem {r : Ram} : void.Mem r ↔ last.Mem r ∧ Voided r := by
  rw [slots_mem slots_ok, sheet_mem sheet_drawn]
  exact ⟨fun ⟨⟨a, b⟩, z, o⟩ => ⟨a, b, z, o⟩, fun ⟨a, b, z, o⟩ => ⟨⟨a, b⟩, z, o⟩⟩

theorem entry_with {A B : Area} {c : Plan.Core} (e : Entry A.Between c) (m : B.Mem c.p.ram) : Entry B.Between c := { e with ram := ⟨m, e.ram.two, e.ram.decimal⟩ }
theorem void_entry {c : Plan.Core} (e : Entry last.Between c) (d : Voided c.p.ram) : Entry void.Between c := entry_with e (void_mem.2 ⟨e.ram.mem, d⟩)
theorem void_last {c : Plan.Core} (e : Entry void.Between c) : Entry last.Between c ∧ Voided c.p.ram := ⟨entry_with e (void_mem.1 e.ram.mem).1, (void_mem.1 e.ram.mem).2⟩

/-! ## Out of the exit pipe -/

theorem risen_sheet : ((sheet.stateOf 0 ++ sheet.extra).all fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide
theorem risen_slots : ([8, 9].all fun n => (void.rels[n]!).rows.any fun row => row.all fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide

theorem _root_.Smb.Level.Room.Risen.voided {c : Plan.Core} (h : Risen c) : Voided c.p.ram := by
  have k (d) (hd : d ∈ sheet.stateOf 0 ++ sheet.extra) : d.2.mem (c.p.ram d.1) = true := VS.sub_sound (List.all_eq_true.1 risen_sheet d hd) (h.fits.glob _)
  have s (n) (hn : n ∈ [8, 9]) : Slot n c.p.ram := by
    obtain ⟨row, hr, a⟩ := List.any_eq_true.1 (List.all_eq_true.1 risen_slots n hn)
    exact ⟨row, hr, fun d hd => VS.sub_sound (List.all_eq_true.1 a d hd) (h.fits.glob _)⟩
  exact ⟨⟨fun d hd => k d (List.mem_append_right _ hd), 0, Sheet.mem_calls.2 ⟨Nat.le_refl _, by decide⟩, fun d hd => k d (List.mem_append_left _ hd)⟩, s 8 (by decide), s 9 (by decide)⟩

#print axioms void_mem
#print axioms Risen.voided
end Smb.Level.Surface.Void
