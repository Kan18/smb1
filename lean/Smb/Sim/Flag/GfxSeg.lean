import Smb.Sim.Flag.GfxCheck
import Smb.Sim.Gfx.Seg

/-!
# `FPGfx` (`$B8AC` → `$AF35`) as a segment: safety only

`segF`: for every device, from `FPre` (at `$B8AC`, S = `$F7`, X = 5, `$08` = 5, the return address `$AF34` at
`$1F8`/`$1F9`, `$6EA` ∈ {`$28`, `$70`, `$A8`}) the run reaches `$AF35` with S = `$F9`, visiting only the table's
PCs (off the play run's boundaries but `$AF35`), and every cell below `$800` outside `FgOut` (scratch, stack
`$1E0`-`$1F9`, the sprite page, `$3AE`, `$3B9`, `$3D1`) unchanged.
-/
namespace Smb.Sim.Flag
open Smb.Abs Smb.Mach Smb.Slice Smb.Plan Smb.Sim Smb.Sim.Leaf Smb.Sim.Bgc Smb.Sim.Gfx

/-- The cells below `$800` the tail may write. -/
def FgOut (i : UInt16) : Bool :=
  i < 8 || (0x1E0 ≤ i && i ≤ 0x1F9) || (0x200 ≤ i && i ≤ 0x2FF) || i == 0x3AE || i == 0x3B9 || i == 0x3D1

theorem protF_ok : (List.range 0x800).all (fun n => FgOut n.toUInt16 || cfgF.protFn n.toUInt16) = true := by
  native_decide

theorem protF_of {i : UInt16} (hi : i < 0x800) (ho : FgOut i = false) : cfgF.protFn i = true := by
  have := all_lt800 (f := fun i => FgOut i || cfgF.protFn i) protF_ok hi; simpa [ho] using this

theorem mcell_fgout {i : UInt16} (h : Mcell i = true) : FgOut i = false := by
  revert h; simp only [Mcell, FgOut]; bv_decide

def FPre (c : Plan.Core) : Prop :=
  At 0xB8AC 0xF7 c ∧ c.p.regs.x = 5 ∧ c.p.ram 0x08 = 5 ∧ c.p.ram 0x1F8 = 0x34 ∧ c.p.ram 0x1F9 = 0xAF ∧
    (c.p.ram 0x6EA = 0x28 ∨ c.p.ram 0x6EA = 0x70 ∨ c.p.ram 0x6EA = 0xA8)

def FPost (c c' : Plan.Core) : Prop :=
  At 0xAF35 0xF9 c' ∧ ∀ i, i < 0x800 → FgOut i = false → c'.p.ram i = c.p.ram i

theorem decF : checkM Smb.Slice.rom cfgF.exitFn cfgF.protFn G0 TF = true ∧ cfgF.exit = [0xAF35] ∧
    entryIn G0 TF eF = true ∧ allBoxes TF segBoxOk = true ∧ domF TF = true ∧
    (TF.at 0xAF35).all (fun b => b.s == 0xF9) = true := by
  have h := checkF_ok
  simp only [checkF, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

theorem holdsF {c : Plan.Core} (h : FPre c) : Holds cfgF.protFn G0 c.p.ram eF c.p := by
  obtain ⟨hat, hx, h8, h1, h2, h6⟩ := h
  refine { pc := hat.pc, sp := hat.sp, a := rfl, x := by rw [hx]; rfl, y := rfl, p := pi_mem _ hat.i, i := hat.i,
           bad := hat.bad, cells := ?_, glob := fun _ => rfl, frame := fun _ _ => rfl }
  intro d hd
  simp only [eF, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · show (VS.set [5]).mem _ = true; rw [h8]; rfl
  · show (VS.set [0x34]).mem _ = true; rw [h1]; rfl
  · show (VS.set [0xAF]).mem _ = true; rw [h2]; rfl
  · show (VS.set [0x28, 0x70, 0xA8]).mem _ = true; rcases h6 with e | e | e <;> rw [e] <;> rfl

/-- **The graphics tail, safety only.** -/
theorem segF : SegOk FPre (fun a => !(TF.at a).isEmpty) 0xAF35 FPost := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := decF
  have h := seg_of_boxes h1 h3 h4 (Pre := FPre) fun c hc => ⟨hc.1.code, hc.1.nmiOff, holdsF hc⟩
  have ex : ∀ a, cfgF.exitFn a = [0xAF35].contains a := fun a => by rw [Config.C.exitFn, h2]
  intro δ _ t hp k hk
  obtain ⟨b, g, q⟩ := h δ t hp k (fun j hj => by rw [ex]; simpa using hk j hj)
  refine ⟨b, g, fun hpc => ?_⟩
  obtain ⟨hcode, hctrl, bx, hb, hh⟩ := q (by rw [ex]; simpa using hpc)
  have hpc' : (Plan.Mach.run k t).core.p.regs.pc = 0xAF35 := hpc
  rw [hpc'] at hb
  have he := List.all_eq_true.mp h6 bx hb
  simp only [beq_iff_eq] at he
  exact ⟨⟨hpc', hcode, hh.bad, hh.i, hctrl, hh.sp.trans he⟩, fun i hi ho => hh.frame i (protF_of hi ho)⟩

/-- The table's PCs are off the play run's boundaries, but `$AF35`. -/
theorem okF_of_dom {a : UInt16} (ha : (!(TF.at a).isEmpty) = true) : okF a = true := by
  have e := List.all_eq_true.mp decF.2.2.2.2.1 a.toNat (List.mem_range.mpr (UInt16.toNat_lt _))
  have ex : a.toNat.toUInt16 = a := UInt16.ofNat_toNat
  rw [ex] at e
  simp only [Bool.not_eq_true', Bool.or_eq_true] at ha e
  rcases e with e | e
  · rw [e] at ha; cases ha
  · exact e

#print axioms segF

end Smb.Sim.Flag
