import Smb.Sim.Stage
import Smb.Slice.Frame41

/-!
Normal-play handoff. Adapted from the frame-41 tail and compared with the old
`Opt2/V2/BigStep/TailIdleStep`. The saved interrupt frame in this case is
already normalized. Re-entry thus preserves even the three stack bytes.
-/
namespace Smb.Sim.ChainCase
open Smb.Plan Smb.Model.Play

def SavedFrame (r : Ram) : Prop :=
  r 0x1FD &&& 0x34 = 0x24 ∧ r 0x1FE = 0x57 ∧ r 0x1FF = 0x80

/-- Every device returns in five instructions. The entire RAM at the next
hardware-interface entry is identical to the tail RAM, hence arbitrary RAM
invariants and agreement with the outgoing model RAM survive the handoff. -/
theorem tail_next {δ : Type} [Device δ] (t : Mach δ) {Inv : Ram → Prop} {r : Ram}
    (h : Stage Inv r 0x8178 0xFB t.core) (hf : SavedFrame t.p.ram) :
    let ret := Mach.run 5 t
    let e := enterCore ret.core
    Mach.Done t 5 ∧ ret.p.regs.s = 0xFF ∧ e.p.regs.pc = 0x8082 ∧
      e.p.regs.s = 0xFC ∧ e.p.bad = false ∧ Smb.Abs.Code romB e.p ∧
      e.p.ram = t.p.ram ∧ Inv e.p.ram ∧ AgreeM e.p.ram r ∧ SavedFrame e.p.ram := by
  obtain ⟨fd, fe, ff⟩ := hf
  have mask {v : UInt8} (hv : v &&& 0x34 = 0x24) :
      v &&& 4 ≠ 0 ∧ (((v &&& 0xEF) ||| 0x20) &&& 0xEF ||| 0x20) = v := by
    bv_decide
  have pre : Slice.TailPre t :=
    ⟨h.here.pc, h.here.sp, h.here.bad, h.here.i, Slice.tailCode h.here.code, (mask fd).1, fe, ff⟩
  obtain ⟨safe, p1, p2, p3, p4, p5, _, _, _, _, sp, _, _, flags⟩ := Slice.tail_run t pre
  obtain ⟨bad, ram, prg⟩ := safe 5 (by decide)
  have code : Smb.Abs.Code romB (Mach.run 5 t).p := fun a ha => by
    rw [prg]; exact h.here.code a ha
  obtain ⟨pc, _, _, s, _, hi, lo, fl, keep, cart, good⟩ :=
    Slice.exit_of_tail (Mach.run 5 t).core code p5 sp bad
  have eqRam : (enterCore (Mach.run 5 t).core).p.ram = t.p.ram := by
    funext i
    by_cases d : i = 0x1FD
    · subst i; exact fl.trans (by change (((Mach.run 5 t).p.regs.p &&& _) ||| _) = _; rw [flags]; exact (mask fd).2)
    by_cases l : i = 0x1FE
    · subst i; exact lo.trans fe.symm
    by_cases u : i = 0x1FF
    · subst i; exact hi.trans ff.symm
    exact (keep i d l u).trans (congrFun ram i)
  refine ⟨⟨?_, p5⟩, sp, pc, s, good, ?_, eqRam, eqRam.symm ▸ h.inv,
    eqRam.symm ▸ h.agree, eqRam.symm ▸ ⟨fd, fe, ff⟩⟩
  · intro j hj
    have p0 : (Mach.run 0 t).p.regs.pc = 0x8178 := h.here.pc
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with h0|h1|h2|h3|h4
    all_goals subst j; first | rw [p0]; decide | rw [p1]; decide | rw [p2]; decide | rw [p3]; decide | rw [p4]; decide
  · intro a ha
    rw [cart]; exact code a ha

#print axioms tail_next
end Smb.Sim.ChainCase
