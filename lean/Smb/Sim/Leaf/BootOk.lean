import Smb.Sim.Leaf.BootOkTables
import Smb.Sim.Leaf.OkKeep
import Smb.Sim.ChainCase
import Smb.Sim.SpikeInv
import Smb.Model.Game.EntryRel

namespace Smb.Sim.Leaf.Ok
open Smb.Boot Smb.Sim.Leaf Smb.Plan

def tabD : Tab := decodeTab (ofHex Tables.hexD)
def tabDc : Tab := decodeTab (ofHex Tables.hexDc)

/-- Exact row membership in the 1-1 demo and title-copy projections. -/
def bootDemo : DemoP := ⟨tabD.has, tabDc.has⟩

theorem bootDemo_congr : DemoCongr bootDemo := by
  intro r t h
  exact ⟨Tab.has_congr h (by native_decide : colsIn cells_demoT tabD = true),
    Tab.has_congr h (by native_decide : colsIn cells_demoT tabDc = true)⟩

private theorem start_fixed {c : Plan.Core} (hs : Start c) (L : List UInt16)
    (ok : L.all (fun a => decide (a < 0x800 ∧ a ∉ freeCells)) = true) :
    ∀ a ∈ L, c.p.ram a = entryRam a := by
  intro a ha
  obtain ⟨lt, fixed⟩ := of_decide_eq_true (List.all_eq_true.mp ok a ha)
  exact hs.2.2.2.2 a lt fixed

/-- Both free controller bytes lie inside the previously checked joypad footprint.
Only the footprint theorem is needed here. -/
private theorem bootKept {c : Plan.Core} (hs : Start c) : okKeptB c.p.ram = okKeptB entryRam := by
  apply okKept_keep keep_joypads
  intro a ha outside _
  apply hs.2.2.2.2 a ha
  intro free
  have h : freeCells.all spec_joypads.F = true := by native_decide
  exact Bool.noConfusion (outside.symm.trans (List.all_eq_true.mp h a free))

theorem start_okRam {c : Plan.Core} (hs : Start c) : OkRam bootDemo c.p.ram := by
  have d := c_demoT_congr bootDemo_congr (start_fixed hs cells_demoT (by native_decide))
  have sel := hs.2.2.2.2 0x773 (by decide) (by decide)
  have zero : c.p.ram 0x773 = 0 := sel.trans (by decide +kernel)
  have title : c_titleWalk c.p.ram = true := by
    have e : rd c.p.ram 1907 = 0 := by change (c.p.ram 0x773).toNat = (0 : Int); rw [zero]; decide
    simp [c_titleWalk, d_titleCopy, e]
  rw [OkRam, okRamB_split, bootKept hs, d, title]
  native_decide

def entryRegsOf (c : Plan.Core) : EntryRegs :=
  ⟨c.p.regs.a, c.p.regs.x, c.p.regs.y, c.p.regs.s, c.p.regs.p, c.p.regs.pc, c.ctrl⟩

theorem start_ok {c : Plan.Core} (hs : Start c) : Ok bootDemo (entryRegsOf c) c.p.ram := by
  refine ⟨?_, start_okRam hs⟩
  change c_hwEntry _ _ = true
  rw [c_hwEntry_congr _ (start_fixed hs cells_hwEntry (by decide))]
  simp only [entryRegsOf, hs.1, hs.2.1]
  native_decide

theorem start_savedFrame {c : Plan.Core} (hs : Start c) : Smb.Sim.ChainCase.SavedFrame c.p.ram := by
  unfold Smb.Sim.ChainCase.SavedFrame
  rw [hs.2.2.2.2 0x1FD (by decide) (by decide), hs.2.2.2.2 0x1FE (by decide) (by decide),
    hs.2.2.2.2 0x1FF (by decide) (by decide)]
  decide +kernel

theorem start_E₀ {c : Plan.Core} (hs : Start c) : Smb.Sim.E₀ 52 33 c.p.ram := by
  have atCell {a : UInt16} {v : UInt8} (h : a < 0x800) (hf : a ∉ freeCells) (hv : entryRam a = v) :
      c.p.ram a = v := (hs.2.2.2.2 a h hf).trans hv
  have z (a : UInt16) (ha : a ∈ ([0x300, 0x301, 0x340, 0x341, 0x773] : List UInt16)) : c.p.ram a = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> apply atCell <;> decide +kernel
  refine ⟨⟨?_, ?_⟩, Or.inl (z _ (by decide)), ?_⟩
  · unfold Smb.Committed.Buf1
    rw [z 0x300 (by decide)]
    exact ⟨.stop (z 0x301 (by decide)), by decide⟩
  · exact ⟨0, .stop (z 0x341 (by decide)), by decide, Or.inl (by rw [z 0x340 (by decide)]; decide)⟩
  · rw [hs.2.2.2.2 0x778 (by decide) (by decide)]
    decide +kernel

/-- Entry facts for the hardware prologue. PPUCTRL still has its boot value on
the first entry. The prologue establishes the NMI-off condition used by Stage. -/
structure HandlerEntryOk (c : Plan.Core) : Prop where
  code : Smb.Abs.Code Smb.Sim.romB c.p
  bad : c.p.bad = false
  ok : Ok bootDemo (entryRegsOf c) c.p.ram
  saved : Smb.Sim.ChainCase.SavedFrame c.p.ram

theorem start_handlerEntryOk {c : Plan.Core} (hs : Start c) : HandlerEntryOk c := by
  refine ⟨?_, hs.2.2.1, start_ok hs, start_savedFrame hs⟩
  intro a _
  exact hs.2.2.2.1 (a &&& 0x7FFF) (by bv_decide)

/-- The game description and the entry facts on the actual machine RAM at frame 32. -/
theorem initial_description_ok {c : Plan.Core} (hs : Start c) :
    HandlerEntryOk c ∧ ∃ g, Smb.Model.Game.Abs c g ∧ Smb.Model.Game.Init g :=
  ⟨start_handlerEntryOk hs, Smb.Model.Game.initial_description hs⟩

#print axioms initial_description_ok
end Smb.Sim.Leaf.Ok
