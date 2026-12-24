import Smb.Bound.SweepAreaLink
import Smb.Bound.SweepPose
import Smb.Level.Play.Opening

/-! # The opening handoff in the movement proof's own vocabulary -/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (hc HC)

structure Opening (c : Plan.Core) : Prop where
  play : Entry early.Between c
  layout : Has c.p.ram openingLayout
  terrain : Has c.p.ram terrainLayout

theorem Fits.opening {s : Node} {c : Plan.Core}
    (fit : Fits s c.p) (code : Code cart c.p) (aligned : Aligned c)
    (h : enters s = true) : Opening c := by
  simp only [enters,pose,Bool.and_eq_true] at h
  exact ⟨fit.entry_of_text code aligned h.2,fit.exactly h.1.1,fit.exactly h.1.2⟩

theorem Opening.controls {c : Plan.Core} (h : Opening c) : control c.p.ram :=
  ⟨h.layout.atByte _ _ (by decide),h.layout.atByte _ _ (by decide),h.layout.atByte _ _ (by decide)⟩

set_option maxRecDepth 100000 in
theorem early_end : early.listEnd = 0x62 := by native_decide

theorem Opening.begins {c : Plan.Core} (h : Opening c) : Begins c := by
  have b := h.layout
  have pg := b.atByte 0x6D 0 (by decide)
  have px := b.atByte 0x86 40 (by decide)
  have sub := b.atByte 0x400 0 (by decide)
  have lp := b.atByte 0x71A 0 (by decide)
  have lx := b.atByte 0x71C 0 (by decide)
  have rp := b.atByte 0x71B 0 (by decide)
  have rx := b.atByte 0x71D 0xFF (by decide)
  have plat := b.atByte 0x3A1 0 (by decide)
  have spd := b.atByte 0x57 0 (by decide)
  refine ⟨h.play,h.controls.2.2,?_,
    ⟨spd,b.atByte _ _ (by decide),b.atByte _ _ (by decide)⟩,?_,?_⟩
  · refine ⟨b.atByte _ _ (by decide),?_,?_,?_,?_,Or.inl (b.atByte _ _ (by decide))⟩
    · simp only [edge,hc,HC.L,HC.R,lp,lx,rp,rx,plat]; decide
    · simp only [shown,hc,HC.D,HC.L,HC.P,lp,lx,pg,px]; decide
    · rw [spd]; decide
    · rw [b.atByte 0x9F 0 (by decide),b.atByte 0x433 0 (by decide),
        b.atByte 0x70A 0x28 (by decide)]
      decide
  · simp only [pace,q32,hc,HC.D,HC.L,HC.P,pg,px,lp,lx,sub]; decide
  · constructor
    · rw [early_end,b.atByte 0x72C 0xA (by decide)]
      decide
    · unfold ahead rest Sum.column
      rw [b.atByte 0x725 1 (by decide),b.atByte 0x726 8 (by decide),
        b.atByte 0x71F 0 (by decide),b.atByte 0x73D 0 (by decide)]
      decide

theorem Opening.launch_state {c : Plan.Core} (h : Opening c) :
    (c.p.ram 0x705 = 0 ∧ c.p.ram 0x33 = 1 ∧ c.p.ram 0x45 = 0) ∧ c.p.ram 0x1D = 0 :=
  ⟨⟨h.layout.atByte _ _ (by decide),h.layout.atByte _ _ (by decide),
    h.layout.atByte _ _ (by decide)⟩,h.layout.atByte _ _ (by decide)⟩

theorem Opening.place_ground {c : Plan.Core} (h : Opening c) :
    place c.p.ram = 40 ∧ c.p.ram 0xCE = 0xB0 ∧ c.p.ram 0x490 = 0xFF ∧
    c.p.ram 0x74E = 1 ∧ c.p.ram 0x782 = 0 := by
  refine ⟨?_,h.terrain.atByte _ _ (by decide),h.terrain.atByte _ _ (by decide),
    h.terrain.atByte _ _ (by decide),h.terrain.atByte _ _ (by decide)⟩
  simp only [place,HC.P,hc,h.layout.atByte 0x6D 0 (by decide),h.layout.atByte 0x86 40 (by decide)]
  decide

#print axioms Opening.begins
#print axioms Opening.launch_state
end Smb.Bound.Sweep
