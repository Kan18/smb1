import Smb.Level.Thru
import Smb.Bound.SweepHandler

/-!
# The flags at the entry of a handler run

Between two entries of one class the flags register and its copy at `$1FD` agree (`Bound.Sweep.Aligned`) once the copy is the
`$A5` of the idle loop: `Entry.aligned`.
-/
namespace Smb.Level
open Smb.Plan Smb.Sim Smb.Slice Smb.Hardware

/-- The NMI sequence from the idle loop, whatever the stack pointer is. -/
theorem nmi_idle (u : Plain) (hpc : u.regs.pc = 0x8057) (hb : u.bad = false) :
    let v := (CPU.nmi.run u).2
    v.regs.s = u.regs.s - 3 ∧ v.regs.p = u.regs.p ||| 4 ∧ (u.regs.s = 0xFF → v.ram 0x1FD = (u.regs.p &&& 0xEF) ||| 0x20) ∧ v.bad = false := by
  obtain ⟨⟨pc, a, x, y, s, p⟩, ram, prg, cyc, bad⟩ := u
  simp only at hpc hb ⊢
  subst hpc hb
  sym_exec []
  refine ⟨trivial, trivial, ?_, trivial⟩
  rintro rfl
  simp (config := { decide := true })

theorem flags_of (v w f : UInt8) (e1 : f = (v &&& 0xEF) ||| 0x20) (e2 : w = v ||| 4) (h : w &&& 0x3C = f &&& 0x3C) (h5 : f = 0xA5) : w = f := by
  bv_decide

/-- **After a handler run** that ends in an entry with `$A5` at `$1FD`, the flags register agrees with it. -/
theorem Entry.aligned {S : Spec} {I : Ram → Prop} {c c' : Plan.Core} {n : Nat} (safe : Safe S c) (t : Tick S c n c') (e : Entry I c')
    (h5 : c'.p.ram 0x1FD = 0xA5) : Bound.Sweep.Aligned c' := by
  obtain ⟨δ, _, t, k, rfl, done, clean, rfl, _⟩ := t
  have bad := (safe δ t rfl k done.1 clean).1
  obtain ⟨h1, h2, h3, h4⟩ := nmi_idle (Plan.Mach.run k t).core.p done.2 bad
  have q := (enterCore_p _ h4).1
  have sp := e.sp
  have fl := e.flags
  unfold Bound.Sweep.Aligned
  rw [q] at sp fl h5 ⊢
  exact flags_of _ _ _ (h3 (by rw [h1] at sp; generalize (Plan.Mach.run k t).core.p.regs.s = s at sp ⊢; bv_decide)) h2 fl h5

#print axioms Entry.aligned
end Smb.Level
