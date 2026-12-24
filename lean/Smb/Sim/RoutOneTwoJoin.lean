import Smb.Sim.RoutOneTwoMechanics
import Smb.Sim.RoutOneTwoScroll
import Smb.Sim.ExecEq

/-! Nested calls use the same Fns0.full as the wide step. Unlike ctrl_run,
returning to the local caller is not a boundary, so attach its continuation
before composing the preceding controller pieces. -/
namespace Smb.Sim.Shifted
open Smb.Hardware Smb.Plan Smb.Model.Play Smb.Sim.Leaf
open Smb.Exec.Game
set_option maxHeartbeats 2000000

structure Hooks (I : Ram → Prop) (s : UInt8) : Prop where
  input : FnKeeps I ctrlInApply
  direction : FnKeeps I ctrl2Apply
  camera : FnKeeps I scrollApply
  offscreen : LeafKeeps I (moved spec_offs1 s)
  relative : FnKeeps I relApply
  box : LeafKeeps I (moved spec_bbox s)
  attr : FnKeeps I holeApply

def Movement (I : Ram → Prop) (s : UInt8) (stk : Ram → Prop) (F : Fns) (r : Ram) : Prop :=
  Run (ShiftStage I r 0xB12B s stk)
    [0xB12B,0xB33E,0xB35A,0xB36C,0xB36D,0xB376,0xB12E] 0xB12E
    (ShiftStage I (movePart F (F.msPre r)) 0xB12E s stk)

def Collision (I : Ram → Prop) (s : UInt8) (stk : Ram → Prop) (F : Fns) (r : Ram) : Prop :=
  RunC (ShiftStage I r 0xB15A s stk) [0xB15A,0xB15D] 0xB15D
    (ShiftStage I (F.bgc r) 0xB15D s stk)

structure Caller (s : UInt8) (stk : Ram → Prop) (ret : UInt16) (out : Ram → Prop) : Prop where
  site : Site s ret
  stable : ShiftStable s stk
  frame : ∀ r, stk r → ReturnBytes s ret r ∧ out r

theorem sideCaller : Caller 0xF3 sideInner 0xB232 sideOuter where
  site := .inl ⟨rfl,rfl⟩
  frame := fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  stable := by
    intro x y h ha
    simp [sideInner,sideOuter,FrameOk,frameS] at h ⊢
    rw [ha 500 (by decide) (by decide),ha 501 (by decide) (by decide),ha 502 (by decide) (by decide),
      ha 503 (by decide) (by decide),ha 504 (by decide) (by decide),ha 505 (by decide) (by decide),
      ha 506 (by decide) (by decide),ha 507 (by decide) (by decide)]
    exact h

theorem castleCaller : Caller 0xF5
    (fun x => x 0x1F6 = 0xCE ∧ x 0x1F7 = 0xB2 ∧ FrameOk 0xF7 x) 0xB2CF (FrameOk 0xF7) where
  site := .inr ⟨rfl,rfl⟩
  frame := fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  stable := by
    intro x y h ha
    simp [FrameOk,frameS] at h ⊢
    rw [ha 502 (by decide) (by decide),ha 503 (by decide) (by decide),ha 504 (by decide) (by decide),
      ha 505 (by decide) (by decide),ha 506 (by decide) (by decide),ha 507 (by decide) (by decide)]
    exact h

private theorem remove_ret {P Q : Plan.Core → Prop} {ret : UInt16} (hn : Bnd ret = false)
    (h : RunC P ([ret,0xAEF6] ++ ret :: [0xB15D,ret]) 0xAEF6 Q) :
    RunC P [0xB15D,0xAEF6] 0xAEF6 Q := by
  intro δ _ t hp k hk cl
  obtain ⟨hb,hg,hd,hq⟩ := h δ t hp k hk cl
  refine ⟨hb,hg,fun j hj => ?_,hq⟩
  rcases hd j hj with h | h
  · left
    by_cases he : pcAt t j = ret
    · simp [dV,he,hn]
    simp [dV,he] at h ⊢
    exact h.imp_right Or.symm
  · exact .inr h

theorem controllerAt {I stk out : Ram → Prop} {s : UInt8} {ret : UInt16}
    (caller : Caller s stk ret out) (G : Fns0) (H : Hooks I s) (r : Ram)
    (hm : Movement I s stk G.full (ctrlInApply r))
    (hb : Collision I s stk G.full (ctrlPreW G.full r))
    (hh : FarModel I s G.full.hole)
    (Q : Plan.Core → Prop)
    (tail : RunC (ShiftStage I (ctrlPart G.full r) ret (s+2) out) [ret,0xAEF6] 0xAEF6 Q) :
    RunC (ShiftStage I r 0xB0E9 s stk) VC 0xAEF6 Q := by
  have hs : Depth s := caller.site.imp And.left And.left
  have hret : Bnd ret = false := by
    rcases caller.site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have st := caller.stable
  have pre := ((((((ctrlIn hs st H.input r).then hm).then (ctrl2 hs st H.direction _)).then
    (scroll hs st H.camera _)).then (offs hs st H.offscreen _)).then
    (rel hs st H.relative _)).then (bbox hs st H.box _)
  have ht := hole caller.site st caller.frame H.attr
    (fun x hx => show G.full.hole x = holeApply x from by change (if holeNear x then holeApply x else G.hole x) = _; simp only [hx,ite_true]) hh (G.full.bgc (ctrlPreW G.full r))
  have last := remove_ret hret ((Run.toC ht).then tail (by
    rcases caller.site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide))
  have bridge : ctrlPreW G.full r = relApply (scrollApply (ctrl2Apply
      (movePart G.full (G.full.msPre (ctrlInApply r))))) := by
    unfold ctrlPreW
    rw [show G.full.scroll = scrollApply from Smb.Exec.Play.scrollApply_eq]
    rfl
  rw [bridge] at hb last
  exact (((Run.toC pre).then hb).then last).dom (by decide)

theorem controller {I stk out : Ram → Prop} {s : UInt8} {ret : UInt16}
    (caller : Caller s stk ret out) (G : Fns0) (H : Hooks I s)
    (hm : ∀ r, Movement I s stk G.full (ctrlInApply r))
    (hb : ∀ r, Collision I s stk G.full (ctrlPreW G.full r))
    (hh : FarModel I s G.full.hole) : ShiftCtrl I G.full s stk ret out :=
  fun r => controllerAt caller G H r (hm r) (hb r) hh

theorem side_run {I : Ram → Prop} (G : Fns0) (H : Hooks I 0xF3)
    (hp : FnKeeps I sidePre) (hx : FnKeeps I (chgAreaPipe 2)) (r : Ram) (he : r 14 = 2)
    (hm : Movement I 0xF3 sideInner G.full (ctrlInApply (sidePre r)))
    (hb : Collision I 0xF3 sideInner G.full (ctrlPreW G.full (sidePre r)))
    (hh : FarModel I 0xF3 G.full.hole) :
    RunC (Stage I r 0xB04A 0xF7) VR 0xAEF6 (Stage I (sideExitPipeEntry G.full r) 0xAEF6 0xF9) := by
  have ctrl := controllerAt sideCaller G H (sidePre r) hm hb hh _
    (Run.toC (side_return hx (ctrlPart G.full (sidePre r))))
  exact ((Run.toC (side_enter hp r he)).then ctrl).dom (by decide)

#print axioms controller
#print axioms side_run
end Smb.Sim.Shifted
