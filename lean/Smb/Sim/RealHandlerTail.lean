import Smb.Sim.ChainCase

/-! The five tail instructions, with the local facts used to assemble RegPc.
Adapted from the tail case of Slice.Frame41; independent of its frame-41 boxes. -/
namespace Smb.Sim.RealHandler
open Smb.Plan Smb.Hardware Smb.Model.Play
variable {δ : Type} [Device δ]

structure Instruction (t : Mach δ) (j : Nat) : Prop where
  rom : 0x8000 ≤ pcAt t j
  noClear : pcAt t j ≠ 0x90CC
  noRmw : ¬ RmwCtrl t j

theorem Instruction.shift (t : Mach δ) (n j : Nat) :
    Instruction (Mach.run n t) j ↔ Instruction t (n+j) := by
  constructor <;> rintro ⟨a,b,c⟩ <;> constructor <;>
    first | simpa only [pcAt, RmwCtrl, Smb.Mach.mach_run_add] using a
          | simpa only [pcAt, RmwCtrl, Smb.Mach.mach_run_add] using b
          | simpa only [pcAt, RmwCtrl, Smb.Mach.mach_run_add] using c

theorem tail_instructions (t : Mach δ) (h : Slice.TailPre t) (hc : Smb.Abs.Code romB t.p) :
    (∀ j < 5, Instruction t j ∧ (Enables t j → j = 3)) ∧
    (∀ j ≤ 5, (Mach.run j t).p.bad = false) ∧ pcAt t 5 = idlePC := by
  obtain ⟨safe,p1,p2,p3,p4,p5,c1,c2,c3,c5,_⟩ := Slice.tail_run t h
  refine ⟨?_,fun j hj => (safe j hj).1,p5⟩
  intro j hj
  have crt : Smb.Abs.Code romB (Mach.run j t).p := fun a ha => by
    rw [(safe j (by omega)).2.2]; exact hc a ha
  have p0 : (Mach.run 0 t).p.regs.pc = 0x8178 := h.pc
  have basic {a : UInt16} (p : (Mach.run j t).p.regs.pc = a) (lo : 0x8000 ≤ a) (ne : a ≠ 0x90CC)
      {op : UInt8} (byte : Slice.rom a = op) (ra : rmwAbs op = false) (rx : rmwAbsX op = false) :
      Instruction t j := by
    refine ⟨by simpa only [pcAt,p] using lo, by simpa only [pcAt,p] using ne, Slice.not_rmw_of_op ?_ ra rx⟩
    rw [p, Slice.memAt_rom crt a lo, byte]
  obtain ⟨r0,_,_,r3,r4,_,r6,_,_,r9,_⟩ := Slice.rom_facts
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl|rfl|rfl|rfl|rfl
  · exact ⟨basic p0 (by decide) (by decide) r0 rfl rfl, fun he => (Slice.not_enables c1 he).elim⟩
  · exact ⟨basic p1 (by decide) (by decide) r3 rfl rfl, fun he => (Slice.not_enables (Or.inl c2) he).elim⟩
  · exact ⟨basic p2 (by decide) (by decide) r4 rfl rfl, fun he => (Slice.not_enables (Or.inl c3) he).elim⟩
  · exact ⟨basic p3 (by decide) (by decide) r6 rfl rfl, fun _ => rfl⟩
  · exact ⟨basic p4 (by decide) (by decide) r9 rfl rfl, fun he => (Slice.not_enables (Or.inl c5) he).elim⟩

end Smb.Sim.RealHandler
