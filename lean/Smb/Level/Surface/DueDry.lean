import Smb.Level.Surface.DueStart
import Smb.Level.Surface.DueArea

/-! # No coin's tile in the block buffer: `Dry`, which makes `dryWalk`, `dryNear` of `walk`, `near` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room

/-- No metatile of the block buffer, and none that a hit block will put back, is a coin's. -/
def Dry (r : Ram) : Prop := ∀ a ∈ Due.tileCells, r a ≠ 0xC2

namespace Due
deriving instance DecidableEq for VS
deriving instance DecidableEq for Tie

def less : VS → VS
  | .top => .top
  | .set l => .set (l.filter (· != 0xC2))
theorem less_mem {v : VS} {u : UInt8} (h : v.mem u = true) (n : u ≠ 0xC2) : (less v).mem u = true := by
  cases v with
  | top => rfl
  | set l => simpa [less, VS.mem, n] using h

/-- `D` is `A` with the coin's tile left out. -/
def driedOk (A D : Area) : Bool :=
  decide (A.G.size ≤ 0x800) && decide (D.G.size ≤ 0x800) && (A.world == D.world && A.level == D.level) && decide (D.rels = A.rels) &&
  ((List.range 0x800).all fun i => (gAt D.G i.toUInt16).sub (gAt A.G i.toUInt16) &&
    (if tileCells.contains i.toUInt16 then less (gAt A.G i.toUInt16) else gAt A.G i.toUInt16).sub (gAt D.G i.toUInt16)) &&
  tileCells.all fun a => !(gAt D.G a).mem 0xC2

theorem beyond {g : Global} (h : g.size ≤ 0x800) {a : UInt16} (l : 0x800 ≤ a.toNat) : gAt g a = .top := by
  unfold gAt; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

theorem dried {A D : Area} (h : driedOk A D = true) {r : Ram} : D.Mem r ↔ A.Mem r ∧ Dry r := by
  simp only [driedOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have k (a : UInt16) (l : a.toNat < 0x800) := h6 a.toNat l
  simp only [show ∀ a : UInt16, a.toNat.toUInt16 = a from fun a => UInt16.ofNat_toNat] at k
  constructor
  · refine fun m => ⟨⟨by have := m.base; unfold Area.Base at this ⊢; rwa [h3, h4], fun a => ?_, fun n hn => by rw [← h5]; exact m.rel n (by rwa [h5])⟩, fun a ha e => ?_⟩
    · by_cases l : a.toNat < 0x800
      · exact VS.sub_sound (k a l).1 (m.glob a)
      · rw [beyond h1 (Nat.le_of_not_lt l)]; rfl
    · have := h7 a ha; rw [← e, m.glob a] at this; cases this
  · refine fun ⟨m, d⟩ => ⟨by have := m.base; unfold Area.Base at this ⊢; rwa [← h3, ← h4], fun a => ?_, fun n hn => by rw [h5]; exact m.rel n (by rwa [← h5])⟩
    by_cases l : a.toNat < 0x800
    · refine VS.sub_sound (k a l).2 ?_
      split
      · next c => exact less_mem (m.glob a) (d a (by simpa using c))
      · exact m.glob a
    · rw [beyond h2 (Nat.le_of_not_lt l)]; rfl

theorem dried_walk : driedOk walk dryWalk = true := by native_decide
theorem dried_near : driedOk near dryNear = true := by native_decide

theorem dried_entry {A D : Area} (h : driedOk A D = true) {c : Plan.Core} (e : Entry A.Between c) (d : Dry c.p.ram) : Entry D.Between c :=
  { e with ram := ⟨(dried h).2 ⟨e.ram.mem, d⟩, e.ram.two, e.ram.decimal⟩ }

theorem risen_tiles : (tileCells.all fun a => !(gAt Smb.Bound.Sweep.Rise.arrival.g a).mem 0xC2) = true := by native_decide
end Due

/-- When he comes out of the exit pipe there is none. -/
theorem _root_.Smb.Level.Room.Risen.dry {c : Plan.Core} (h : Risen c) : Dry c.p.ram := fun a ha e => by
  have := List.all_eq_true.1 Due.risen_tiles a ha
  rw [← e, h.fits.glob a] at this; cases this

/-- **What holds between two frames**: the loader is in time (`Keel`), and there is no coin that would hold it up. -/
structure Timely (r : Ram) : Prop where
  keel : Keel 0 r
  dry : Dry r

theorem _root_.Smb.Level.Room.Risen.timely {c : Plan.Core} (h : Risen c) : Timely c.p.ram := ⟨h.keel, h.dry⟩

#print axioms Risen.timely
#print axioms Due.dried_entry
end Smb.Level.Surface
