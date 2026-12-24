import Smb.Bound.SweepMenuLink
import Smb.Bound.SweepExtract

/-!
# The concrete RAM results needed by the next movement proof

This module depends only on the general handler certificates, not on a
particular successful launch or any movement search. Every cap tile
reading is excluded initially, including the two scratch copies. This
is a base case; preservation is a separate obligation on actual writers.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level

def NoCap (v : UInt8) := v ≠ 0x10 ∧ v ≠ 0x11

structure CapSeed (r : Ram) : Prop where
  grid : ∀ i, 0x500 ≤ i → i ≤ 0x69F → NoCap (r i)
  copy0 : NoCap (r 0x3E8)
  copy1 : NoCap (r 0x3E9)

theorem Fits.unoccupied {s : Node} {p : Plain} (h : Fits s p) {i : UInt16}
    (test : Sweep.unoccupied s i = true) : NoCap (p.ram i) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨h.ne a,h.ne b⟩

theorem Fits.cleanCaps {s : Node} {p : Plain} (h : Fits s p)
    (test : Sweep.cleanCaps s = true) : CapSeed p.ram := by
  simp only [Sweep.cleanCaps,Bool.and_eq_true] at test
  obtain ⟨⟨test,b⟩,c⟩ := test
  refine ⟨?_,h.unoccupied b,h.unoccupied c⟩
  intro i low high
  let a := i - 0x500
  have range : a < 0x1A0 := by unfold a; bv_decide
  have lt : a.toNat < 0x1A0 := UInt16.lt_iff_toNat_lt.mp range
  have ok := List.all_eq_true.mp test _ (List.mem_range.mpr lt)
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat,show 0x500 + a = i by unfold a; bv_decide] at ok
  exact h.unoccupied ok

/-- No sideways pipe end in the block buffer or in the two copies of a tile. -/
structure SideSeed (r : Ram) : Prop where
  grid : ∀ i, 0x500 ≤ i → i ≤ 0x69F → r i ≠ 0x1F
  copy0 : r 0x3E8 ≠ 0x1F
  copy1 : r 0x3E9 ≠ 0x1F

theorem Fits.cleanSides {s : Node} {p : Plain} (h : Fits s p)
    (test : Sweep.cleanSides s = true) : SideSeed p.ram := by
  simp only [Sweep.cleanSides,Bool.and_eq_true] at test
  obtain ⟨⟨test,b⟩,c⟩ := test
  refine ⟨?_,h.ne b,h.ne c⟩
  intro i low high
  let a := i - 0x500
  have range : a < 0x1A0 := by unfold a; bv_decide
  have lt : a.toNat < 0x1A0 := UInt16.lt_iff_toNat_lt.mp range
  have ok := List.all_eq_true.mp test _ (List.mem_range.mpr lt)
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat,show 0x500 + a = i by unfold a; bv_decide] at ok
  exact h.ne ok

structure Landing (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  layout : Has c.p.ram openingLayout
  terrain : Has c.p.ram terrainLayout
  caps : CapSeed c.p.ram
  sides : SideSeed c.p.ram
  plain : Has c.p.ram plainLayout
  checked : ∃ s, Fits s c.p ∧ enters s = true

theorem delivers_landing : Delivers Landing := by
  intro s c code al fit check
  obtain ⟨check,more⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨adm,blank⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨side,other⟩ := Bool.and_eq_true_iff.mp more
  have pos := (Bool.and_eq_true_iff.mp adm).1
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp pos
  exact ⟨code,al,fit.exactly x,fit.exactly y,fit.cleanCaps blank,fit.cleanSides side,fit.exactly other,s,fit,adm⟩

theorem Landing.controls {c : Plan.Core} (h : Landing c) : control c.p.ram :=
  ⟨h.layout.atByte _ _ (by decide),h.layout.atByte _ _ (by decide),h.layout.atByte _ _ (by decide)⟩

theorem Landing.position {c : Plan.Core} (h : Landing c) :
    c.p.ram 0x6D = 0 ∧ c.p.ram 0x86 = 40 ∧ c.p.ram 0x400 = 0 ∧
    c.p.ram 0x57 = 0 ∧ c.p.ram 0x1D = 0 ∧ c.p.ram 0x71A = 0 ∧ c.p.ram 0x71C = 0 ∧
    c.p.ram 0x725 = 1 ∧ c.p.ram 0x726 = 8 ∧ c.p.ram 0x71F = 0 ∧ c.p.ram 0x73D = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> exact h.layout.atByte _ _ (by decide)

#print axioms delivers_landing
end Smb.Bound.Sweep
