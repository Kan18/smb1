import Smb.Sim.RoutOneTwoShift

/-! SideExitPipeEntry. The two live nested return addresses are $B231
and $B208. The final RTS uses the ordinary $AEF5 frame. -/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play
open Smb.Exec.Game RoutOneTwo

def sideOuter (r : Ram) : Prop := r 0x1F6 = 8 ∧ r 0x1F7 = 0xB2 ∧ FrameOk 0xF7 r
def sideInner (r : Ram) : Prop := r 0x1F4 = 0x31 ∧ r 0x1F5 = 0xB2 ∧ sideOuter r

theorem sidePre_resp : RespM sidePre := by
  intro r t h i hi
  simp only [sidePre, sidePipeJoy, Ram.set, h 0x86 mc, h i hi]; rfl

theorem side_enter {I : Ram → Prop} (hk : FnKeeps I sidePre) (r : Ram) (he : r 14 = 2) :
    Run (Stage I r 0xB04A 0xF7) [0xB04A,0xB0E9] 0xB0E9
      (ShiftStage I (sidePre r) 0xB0E9 0xF3 sideInner) := by
  refine piece 45 (s := 0xF7) (u := 0xF3) (f := sideRam) ?_ ?_ ?_
  · intro c h
    refine ⟨h.here,_,_,side_ok,?_⟩
    have e := (h.agree 14 mc).trans he
    simp [VS.mem,e]
  · intro c h hc hi
    obtain ⟨g,j,_,a,_⟩ := rom_pipeRout
    exact side_call 0 _ _ _ _ _ _ _ _
      (codeAt_rom hc g (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc j (Nat.le_of_ble_eq_true rfl))
      (codeAt_rom hc a (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc RoutOneTwo.rom.2.2 (Nat.le_of_ble_eq_true rfl))
      hi ((h.agree 14 mc).trans he)
  intro c d h hd eq
  have hag : Agree Junk d.p.ram (sidePre c.p.ram) := by
    rw [eq]
    intro i hi
    simp only [Junk] at hi
    unfold sideRam
    bv_decide
  refine ⟨hd,(agreeM_of_agree hag).trans (sidePre_resp _ _ h.agree),hk _ _ h.inv hag,?_⟩
  rw [eq]
  have fr := h.frm
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  simp [FrameOk, frameS] at fr ⊢
  exact fr

theorem side_return {I : Ram → Prop} (hk : FnKeeps I (chgAreaPipe 2)) (r : Ram) :
    Run (ShiftStage I r 0xB232 0xF5 sideOuter) [0xB232,0xAEF6] 0xAEF6
      (Stage I (chgAreaPipe 2 r) 0xAEF6 0xF9) := by
  refine piece 45 (s := 0xF5) (u := 0xF9) (f := chgFlat 2) ?_ ?_ ?_
  · intro c h
    refine ⟨h.here,_,_,tail_ok,?_⟩
    obtain ⟨a,b,fr⟩ := h.frm
    simp [FrameOk, frameS] at fr
    simp [VS.mem,a,b,fr.1,fr.2.1]
  · intro c h hc hi
    obtain ⟨a,b,fr⟩ := h.frm
    exact tail_call 0 _ _ _ _ _ _ _ _ (codeAt_rom hc RoutOneTwo.rom.2.2 (Nat.le_of_ble_eq_true rfl))
      hi a b (fr (0x1F8,0xF5) (by decide)) (fr (0x1F9,0xAE) (by decide))
  intro c d h hd eq
  have hag : Agree Junk d.p.ram (chgAreaPipe 2 c.p.ram) := by
    rw [eq, chgFlat_eq]; exact fun _ _ => rfl
  refine ⟨hd,(agreeM_of_agree hag).trans (chgAreaPipe_respM 2 _ _ h.agree),hk _ _ h.inv hag,?_⟩
  have fr := h.frm.2.2
  rw [eq]
  simp [FrameOk, frameS, chgFlat] at fr ⊢
  exact fr.2.2

theorem done_rout2 {I : Ram → Prop} {F : Fns}
    (ctrl : ShiftCtrl I F 0xF3 sideInner 0xB232 sideOuter)
    (hp : FnKeeps I sidePre) (hx : FnKeeps I (chgAreaPipe 2)) (r : Ram) (he : r 14 = 2) :
    RunC (Stage I r 0xB04A 0xF7) VR 0xAEF6 (Stage I (sideExitPipeEntry F r) 0xAEF6 0xF9) := by
  have h := ctrl (sidePre r) _ (Run.toC (side_return hx (ctrlPart F (sidePre r))))
  exact ((Run.toC (side_enter hp r he)).then h).dom (by decide)

/-- Supply either result directly to the corresponding outcome row. -/
theorem rout12_rows {E : Type} {I : E → Ram → Prop} {F : Fns} {e : E} {r : Ram}
    {outs : List (Ram × E)} (h : r 14 = 1 ∨ r 14 = 2)
    (one : r 14 = 1 → (vineApply F r,e) ∈ outs)
    (two : r 14 = 2 → (sideExitPipeEntry F r,e) ∈ outs)
    {E₀ E₁ E₂ : Ram → Prop} (H : Hyps (I e) E₀ E₁ E₂ F)
    (hv : FnKeeps (I e) vinePre) (he : FnKeeps (I e) vineExit)
    (ctrl : ShiftCtrl (I e) F 0xF3 sideInner 0xB232 sideOuter)
    (hp : FnKeeps (I e) sidePre) (hx : FnKeeps (I e) (chgAreaPipe 2)) :
    RunC (Stage (I e) r 0xB04A 0xF7) VR 0xAEF6
      (fun c => ∃ o ∈ outs, Stage (I o.2) o.1 0xAEF6 0xF9 c) := by
  rcases h with h | h
  · exact (done_rout1 H hv he r h).post fun _ hc => ⟨_,one h,hc⟩
  · exact (done_rout2 ctrl hp hx r h).post fun _ hc => ⟨_,two h,hc⟩

#print axioms done_rout2
#print axioms rout12_rows
end Smb.Sim
