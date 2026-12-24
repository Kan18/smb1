import Smb.Sim.LevelPrefix
import Smb.Sim.PauseSeg
import Smb.Sim.TimersSeg
import Smb.Sim.Leaf.PausedOkSprite
import Smb.Sim.StackCase

namespace Smb.Sim.LevelPrefix
open Smb.Plan Smb.Hardware Smb.Model.Play Smb.Sim.Leaf Smb.Abs Smb.Slice

/-- The timer and pause safety tables were built with unrestricted frames.
Their boxes also validate when the checker must protect all three level cells. -/
def protectsLevel (a : UInt16) : Bool := cells.contains a

private theorem of_table {T : Table} {exitF : UInt16 → Bool} {pc stop : UInt16} {s : UInt8}
    (checked : Smb.Mach.checkM Slice.rom exitF protectsLevel G0 T = true)
    (ex : ∀ a, a ≠ stop → exitF a = false) (entry : entryIn G0 T (topBox pc s) = true) :
    Until (At pc s) stop := by
  intro δ _ t h k hk
  have box : Holds protectsLevel G0 t.p.ram (topBox pc s) t.p :=
    { topBox_holds (prot := fun _ => false) h (fun _ => rfl) with frame := fun _ _ => rfl }
  have inv := (minv_run checked rfl rfl t ⟨h.code, inv_of_entry entry box⟩ k
    (fun i hi => ex _ (hk i hi))).1
  obtain ⟨_,_,held⟩ := inv.2
  exact fun a ha => held.frame a (List.contains_iff_mem.mpr ha)

theorem pause : Until (At 0x80EA 0xFC) 0x80ED :=
  of_table (T := tabPS) (exitF := cPS.exitFn) (by native_decide)
    (fun a ha => by rw [Config.C.exitFn, show cPS.exit = [0x80ED] by native_decide]; simpa using ha)
    (by have h := checkPS_ok; simp only [checkPS, Bool.and_eq_true] at h; exact h.1.2)

theorem timers : Until (At 0x80F0 0xFC) 0x8138 :=
  of_table (T := tabTM) (exitF := cTM.exitFn) (by native_decide)
    (fun a ha => by rw [Config.C.exitFn, show cTM.exit = [0x8138] by native_decide]; simpa using ha)
    (by have h := checkTM_ok; simp only [checkTM, Bool.and_eq_true] at h; exact h.1.2)

theorem sprite : Until (fun c => At 0x8138 0xFC c ∧ paused c.p.ram = true) 0x8168 :=
  (of_spec Ok.pausedSprite Ok.pausedSprite_checked (by native_decide)).pre
    (fun _ h => ⟨h.1,⟨rfl,rfl,rfl⟩,Ok.pausedSprite_pre h.2⟩)

theorem of_specS (L : Spec) (s : UInt8) (checked : L.checkS s = true)
    (prot : cells.all L.cfg.protFn = true) :
    Until (fun c => At L.site L.s c ∧ L.R c.p.regs ∧ L.P c.p.ram) L.stop :=
  of_spec {L with sOut := s} ((StackCase.check_with_sOut L s).trans checked) prot

#print axioms pause
#print axioms timers
end Smb.Sim.LevelPrefix
