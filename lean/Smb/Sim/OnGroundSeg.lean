import Smb.Sim.OnGround
import Smb.Sim.Table
import Smb.Sim.Chain

/-!
# `OnGroundStateSub` as a segment on `Mach δ`

`onGround_seg : FSeg $B35A $B36C $F5 D onGroundApply`: for every device, from `At $B35A $F5` (all registers,
flags and RAM unconstrained) the run is safe (`Good`, not `bad`, PCs in `D`) until its first visit to the `rts`
at `$B36C`, and there it is `At $B36C $F5` with RAM agreeing with the model's `onGroundApply` outside `Junk`.

Safety: the box table `tabOG` (config `textOG`, one `native_decide`). Post-state: `onGround_call` (Plain),
through `post_of_call` (the transfer lemma), then `onGround_agree`.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def textOG : String := "entry B35A F5\nexit B36C\ntrack 1e0 1ff\ntrack 0 f\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cOG : Config.C := Config.parse textOG
def tabOG : Table := cOG.tableWith G0 Smb.prg

def checkOG : Bool :=
  checkM Slice.rom cOG.exitFn cOG.protFn G0 tabOG && cOG.exit == [0xB36C] && cOG.prot.isEmpty &&
  entryIn G0 tabOG (topBox 0xB35A 0xF5) && allBoxes tabOG segBoxOk

theorem checkOG_ok : checkOG = true := by native_decide

theorem rom_og : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x335A onGroundCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x358C animSpeedCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x35CC imposeFrictionCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3F09 movePlayerHorizontallyCode = true := by native_decide

theorem plain_eta (u : Plain) {pc : UInt16} {s : UInt8} (h1 : u.regs.pc = pc) (h2 : u.regs.s = s) :
    u = ⟨⟨pc, u.regs.a, u.regs.x, u.regs.y, s, u.regs.p⟩, u.ram, u.prg, u.cyc, u.bad⟩ := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _, _⟩ := u
  simp only at h1 h2
  subst h1 h2; rfl

theorem onGround_seg : FSeg 0xB35A 0xB36C 0xF5 (fun a => !(tabOG.at a).isEmpty) onGroundApply := by
  have hk := checkOG_ok
  simp only [checkOG, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_table h1 (fun a ha => by simp [Config.C.exitFn, h2, ha])
    (fun i => by simp [Config.C.protFn, Config.inR, h3]) h4 h5 ?_
  intro δ _ t hpre k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have c1 : CodeAt t.p.prg 0x335A onGroundCode := by
    have h := codeAt_of_matches _ _ _ rom_og.1
    simp only [CodeAt, onGroundCode, UInt16.reduceAdd] at h ⊢
    simp (disch := decide) only [code_prg hc, UInt16.reduceAdd]
    exact h
  have c2 : CodeAt t.p.prg 0x358C animSpeedCode := by
    have h := codeAt_of_matches _ _ _ rom_og.2.1
    simp only [CodeAt, animSpeedCode, UInt16.reduceAdd] at h ⊢
    simp (disch := decide) only [code_prg hc, UInt16.reduceAdd]
    exact h
  have c3 : CodeAt t.p.prg 0x35CC imposeFrictionCode := by
    have h := codeAt_of_matches _ _ _ rom_og.2.2.1
    simp only [CodeAt, imposeFrictionCode, UInt16.reduceAdd] at h ⊢
    simp (disch := decide) only [code_prg hc, UInt16.reduceAdd]
    exact h
  have c4 : CodeAt t.p.prg 0x3F09 movePlayerHorizontallyCode := by
    have h := codeAt_of_matches _ _ _ rom_og.2.2.2
    simp only [CodeAt, movePlayerHorizontallyCode, moveObjectHorizontallyCode, List.cons_append,
      List.nil_append, UInt16.reduceAdd] at h ⊢
    simp (disch := decide) only [code_prg hc, UInt16.reduceAdd]
    exact h
  have hI : (t.p.regs.p &&& 4 == 0) = false := by have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := onGround_call 0xB36C (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad c1 c2 c3 c4 hI
  rw [← plain_eta t.p hpre.pc hpre.sp, runTo_at 0xB36C (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, ?_, hbad, ?_, hnmi, ?_⟩, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · exact hcode
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · refine ⟨?_, ?_⟩
    · show Agree Junk (Plan.Mach.run k t).p.ram (onGroundApply t.p.ram); rw [hp]; exact onGround_agree _
    · intro i h1 h2
      show (Plan.Mach.run k t).p.ram i = _; rw [hp]
      exact ogRam_above _ i (by simpa using h1) h2

end Smb.Sim
