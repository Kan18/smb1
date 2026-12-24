import Smb.Sim.Leaf.PausedOk
import Smb.Sim.Gfx.Seg

namespace Smb.Sim.Leaf.Ok
open Smb.Slice Smb.Hardware Smb.Sim Smb.Sim.Leaf Smb.Model.Play Smb.Plan

/-- On the paused branch BCS at $8148 skips both calls that can write OAM or shuffle RAM.
The $2002 polling loops and the two $2005 writes still run on the arbitrary device. -/
def pausedSprite : Spec where
  site := 0x8138
  stop := 0x8168
  s := 0xFC
  depth := 0
  pre := [(0x776, Gfx.odds)]
  text := "entry 8138 FC\nnes\nexit 8168\nprot 0 7ff\ntrack 776\n" ++
    "\n".intercalate ((spec_sprT1.text.splitOn "\n").filter
      fun line => line.startsWith "cell 776 " || line.startsWith "p ")
  dom := [0x8138, 0x813B, 0x813D, 0x8140, 0x8142, 0x8144, 0x8147, 0x8148,
    0x8150, 0x8153, 0x8155, 0x8157, 0x8159, 0x815A, 0x815C, 0x815F, 0x8162, 0x8165]

theorem pausedSprite_checked : pausedSprite.check = true := by native_decide

theorem pausedSprite_pre {r : Ram} (hp : paused r = true) : pausedSprite.P r := by
  refine ⟨[], by simp [Spec.alts, pausedSprite], ?_⟩
  intro b hb
  simp only [pausedSprite, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst b
  exact Gfx.odds_mem (by simpa [paused] using hp)

/-- Actual stopped Mach run. Every RAM byte below $800 is protected, including the stack. -/
theorem pausedSprite_seg :
    SegOk (fun c => At 0x8138 0xFC c ∧ paused c.p.ram = true) pausedSprite.Dom 0x8168
      (fun c e => At 0x8168 0xFC e ∧ ∀ a : UInt16, a < 0x800 → e.p.ram a = c.p.ram a) := by
  intro δ _ t ht k hk
  obtain ⟨hb,hg,hpost⟩ := segOk_of_check pausedSprite pausedSprite_checked δ t
    ⟨ht.1, ⟨rfl,rfl,rfl⟩, pausedSprite_pre ht.2⟩ k hk
  refine ⟨hb,hg,fun hit => ⟨(hpost hit).1,?_⟩⟩
  have hchk := pausedSprite_checked
  simp only [Spec.check, Bool.and_eq_true] at hchk
  have accepted : Smb.Mach.checkM Smb.Slice.rom pausedSprite.cfg.exitFn pausedSprite.cfg.protFn G0 pausedSprite.T = true := by
    simp only [hchk]
  have initial : Smb.Mach.MInv Smb.Slice.rom pausedSprite.cfg.protFn G0 t.p.ram pausedSprite.T t := by
    obtain ⟨cs,hcs,hp⟩ := pausedSprite_pre ht.2
    have entries : (pausedSprite.alts.all fun v => Smb.Abs.entryIn G0 pausedSprite.T (pausedSprite.entry v)) = true := by
      simp only [hchk]
    exact ⟨ht.1.code, Smb.Abs.inv_of_entry (List.all_eq_true.mp entries cs hcs)
      (entry_holds pausedSprite (cs := cs) ht.1 ⟨rfl,rfl,rfl⟩ hp)⟩
  have inv := (minv_run accepted rfl rfl t initial k (by
    intro i hi
    rw [Smb.Abs.Config.C.exitFn, show pausedSprite.cfg.exit = [0x8168] by native_decide]
    simpa [Smb.Hardware.pcAt] using hk i hi)).1
  obtain ⟨b,_,holds⟩ := inv.2
  intro a ha
  exact holds.frame a (by
    rw [Smb.Abs.Config.C.protFn, show pausedSprite.cfg.prot = [(0,0x7FF)] by native_decide]
    simp [Smb.Abs.Config.inR]
    exact Nat.le_of_lt_succ (UInt16.lt_iff_toNat_lt.mp ha))

/-- A paused sprite stop preserves the full play certificate, even for abstract device reads. -/
theorem pausedSprite_ok {dp : DemoP} :
    SegOk (fun c => At 0x8138 0xFC c ∧ paused c.p.ram = true ∧ d_play c.p.ram = true ∧ OkRam dp c.p.ram)
      pausedSprite.Dom 0x8168 (fun _ e => At 0x8168 0xFC e ∧ OkRam dp e.p.ram) := by
  intro δ _ t ht k hk
  obtain ⟨hb,hg,hq⟩ := pausedSprite_seg δ t ⟨ht.1, ht.2.1⟩ k hk
  exact ⟨hb,hg,fun hit => ⟨(hq hit).1, play_okRam_of_low ht.2.2.2 ht.2.2.1 (hq hit).2⟩⟩

#print axioms pausedSprite_seg
#print axioms pausedSprite_ok
end Smb.Sim.Leaf.Ok
