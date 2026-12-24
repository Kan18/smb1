import Smb.Model.Game.BonusFrameSuffix

namespace Smb.Model.Game.BonusFrame
open Smb Smb.Abs Smb.Sim Smb.Plan Smb.Model.Play

/-- Supply the fixed row cells over a freely chosen physical RAM. -/
def complete (k : Fin 4) (ab : UInt8) (free : Ram) : Ram := fun i =>
  let m := input k ab 0
  if m.known i then m.get i else free i

private def consistent (k : Fin 4) (ab : UInt8) : Bool :=
  let m := input k ab 0
  (cells k ab).all (fun e => m.known (e.1 &&& 0x7FF) && m.get (e.1 &&& 0x7FF) == e.2) &&
    [0x0D,0x1FD,0x1FE,0x1FF].all (fun i => !m.known i) &&
    (List.range 416).all (fun i => !m.known (1280+i).toUInt16)

private theorem all_consistent : ∀ k : Fin 4, abValues.all (consistent k) = true := by native_decide

/-- Every listed row has a real input for each permitted AB and processor status,
with the caller's arbitrary saved A, saved interrupt frame and room buffer. -/
theorem inhabited_row (k : Fin 4) {ab p : UInt8} (pad : ab ∈ abValues) (status : p ∈ statusValues)
    (free : Ram) : ∃ s, Admitted k ab s ∧
      (∀ i ∈ ([0x0D,0x1FD,0x1FE,0x1FF] : List UInt16), s.ram i = free i) ∧
      ∀ j < 416, s.ram (1280+j).toUInt16 = free (1280+j).toUInt16 := by
  have ok := List.all_eq_true.mp (all_consistent k) ab pad
  simp only [consistent,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨matchCells,fixed⟩,buf⟩ := ok
  let s : Plain := ⟨⟨0xB15D,0,0,0,0xF7,p⟩,complete k ab free,fun i => Slice.rom (i ||| 0x8000),0,false⟩
  refine ⟨s,⟨rfl,rfl,status,pad,?_,rfl,?_⟩,?_,?_⟩
  · intro a ha
    have eq : (a &&& 0x7FFF) ||| 0x8000 = a := by revert ha; bv_decide
    exact congrArg Slice.rom eq
  · intro a v mem
    obtain ⟨kn,get⟩ := matchCells (a,v) mem
    change complete k ab free _ = _
    simpa only [complete,kn,ite_true] using get
  · intro i hi
    change complete k ab free _ = _
    simp [complete,fixed i hi]
  · intro j hj
    change complete k ab free _ = _
    simp only [complete,buf j (List.mem_range.mpr hj),Bool.false_eq_true,ite_false]

end Smb.Model.Game.BonusFrame
