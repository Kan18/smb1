import Smb.Sim.Leaf.Table
import Smb.Sim.Stage

/-!
# Segment contracts in the shape `Run.then` consumes

For a spec whose footprint and stack area avoid `Mcell` (`Smb.Sim.Stage`), checked by `mcellOk`, the table
theorem's post-state gives: `At stop s`, RAM unchanged on every `Mcell` cell, and `P` on the new RAM.
-/
namespace Smb.Sim.Leaf
open Smb.Abs Smb.Sim

/-- No `Mcell` cell is in the footprint or the stack area. -/
def Spec.mcellOk (L : Spec) : Bool :=
  (List.range 0x800).all fun n => !(Mcell n.toUInt16 && (L.F n.toUInt16 || stackB L.s (L.depth + 2) n.toUInt16))

theorem Spec.mcell_out (L : Spec) (h : L.mcellOk = true) {a : UInt16} (ha : a < 0x800) (hm : Mcell a = true) :
    L.F a = false ∧ ¬ stackArea L.s (L.depth + 2) a := by
  have hn : a.toNat < 0x800 := ha
  have e := List.all_eq_true.mp h a.toNat (List.mem_range.mpr hn)
  have ex : a.toNat.toUInt16 = a := UInt16.ofNat_toNat
  rw [ex, hm] at e
  simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff] at e
  exact ⟨e.1, fun hs => by rw [(stackB_iff _ _ _).mpr hs] at e; exact absurd e.2 (by decide)⟩

/-- **The segment contract in the shape.** -/
theorem segM_of_check (L : Spec) (h : L.check = true) (hm : L.mcellOk = true) :
    SegOk (fun c => At L.site L.s c ∧ L.R c.p.regs ∧ L.P c.p.ram) L.Dom L.stop (fun c c' => At L.stop L.sOut c' ∧
      (∀ a, a < 0x800 → Mcell a = true → c'.p.ram a = c.p.ram a) ∧ L.Q c.p.ram c'.p.ram) :=
  seg_mono (segOk_of_check L h) (fun _ e => e) fun _ _ _ ⟨hat, hq, hfr⟩ =>
    ⟨hat, fun a ha hma => let o := L.mcell_out hm ha hma; hfr a ha o.1 o.2, hq⟩

end Smb.Sim.Leaf
