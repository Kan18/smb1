import Smb.Sim.Leaf.PausedOkMusic

namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Model.Play Smb.Plan

/-- Conditions at $80E4 for the ordinary music call, before the new controller read.
Square-one, triangle, noise, both square SFX queues and the pads are unrestricted
except for the noise SFX queue and buffer explicitly named below. -/
def ContinuingMusic (r : Ram) : Prop :=
  r 0xFB = 0 ∧ r 0xFC = 0 ∧ r 0xFD = 0 ∧ r 0xF3 = 0 ∧ r 0xFA = 0 ∧
  r 0x7C6 = 0 ∧ 0xF9 ≤ r 0xF6 ∧ r 0xF6 ≤ 0xFE ∧ r 0x7B4 ≠ 1

private theorem continuing_pre {r : Ram} (h : ContinuingMusic r) :
    ∃ high, (continuingMusic high).P r := by
  let high := decide (128 ≤ r 0x7B4)
  let vs (k : Bool) := Abs.VS.set (((List.range 256).map Nat.toUInt8).filter fun v => v != 1 && (decide (128 ≤ v) == k))
  let bankSet := Abs.VS.set [0xF9,0xFA,0xFB,0xFC,0xFD,0xFE]
  let cs : List (UInt16 × Abs.VS) := [(0xFD,.set [0]), (0xF3,.set [0]), (0xFA,.set [0]), (0x7C6,.set [0]),
    (0xF6,bankSet), (0x7B4,vs high)]
  refine ⟨high, cs, List.mem_cons_self, ?_⟩
  have ctr (v : UInt8) (hv : v ≠ 1) :
      (vs (decide (128 ≤ v))).mem v = true :=
    OkInv.u8_all (P := fun v => v ≠ 1 →
      (vs (decide (128 ≤ v))).mem v = true) (by native_decide) v hv
  have bank (v : UInt8) :
      0xF9 ≤ v → v ≤ 0xFE → (Abs.VS.set [0xF9,0xFA,0xFB,0xFC,0xFD,0xFE]).mem v = true :=
    OkInv.u8_all (P := fun v => 0xF9 ≤ v → v ≤ 0xFE →
      (Abs.VS.set [0xF9,0xFA,0xFB,0xFC,0xFD,0xFE]).mem v = true) (by native_decide) v
  obtain ⟨fb,fc,fd,f3,fa,latch,lo,hi,count⟩ := h
  change ∀ av ∈ [(0xFB,Abs.VS.set [0]),(0xFC,.set [0])] ++ cs, av.2.mem (r av.1) = true
  simp only [cs, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, mem_set1]
  exact ⟨fb,fc,fd,f3,fa,latch,bank _ lo hi,ctr _ count⟩

theorem continuing_sound_seg :
    SegOk (fun c => At 0x80E4 0xFC c ∧ ContinuingMusic c.p.ram) spec_sound.Dom 0x80E7
      (fun c e => At 0x80E7 0xFC e ∧ c_sound e.p.ram = c_sound c.p.ram) := by
  intro δ _ t ht k hk
  obtain ⟨b,pre⟩ := continuing_pre ht.2
  obtain ⟨hb,hg,post⟩ := segOk_of_check (continuingMusic b) (continuing_checked b) δ t
    ⟨ht.1, ⟨rfl,rfl,rfl⟩,pre⟩ k hk
  refine ⟨hb,hg,fun hit => ?_⟩
  obtain ⟨hat,hq,hfr⟩ := post hit
  have queues : (Mach.run k t).core.p.ram 0xFB = 0 ∧ (Mach.run k t).core.p.ram 0xFC = 0 := by
    simpa [Spec.Q, Spec.qalts, continuingMusic, mem_set1] using hq
  have stable : [false,true].all (fun k =>
      ((cells_sound.erase 0xFB).erase 0xFC).all (outL (continuingMusic k))) = true := by native_decide
  refine ⟨hat, c_sound_congr fun a ha => ?_⟩
  by_cases fb : a = 0xFB
  · subst a; exact queues.1.trans ht.2.1.symm
  by_cases fc : a = 0xFC
  · subst a; exact queues.2.trans ht.2.2.1.symm
  apply frame_of_outL hfr
  apply List.all_eq_true.mp (List.all_eq_true.mp stable b (by cases b <;> simp))
  simpa [List.mem_erase_of_ne fc, List.mem_erase_of_ne fb] using ha

#print axioms continuing_sound_seg
end Smb.Sim.Leaf.Ok
