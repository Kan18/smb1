import Smb.Sim.RealHandlerPausedShell
import Smb.Model.Game.RelStepTimer
import Smb.Sim.Leaf.PausedOkSprite

namespace Smb.Sim.RealHandler.Paused
open Smb.Plan Smb.Model.Play Smb.Sim.Leaf Smb.Model.Game

def Hold (r : Ram) : Prop :=
  r 0x770 = 1 ∧ r 0x772 = 3 ∧ paused r = true ∧ r 0x777 ≠ 0

theorem stays (j k : UInt8) {r : Ram} (h : Hold r) : paused (afterPause r j k) = true := by
  simpa [paused,afterPause,pauseSt,pauseApply,pauseOn,Ram.set,h.1,h.2.1,h.2.2.2] using h.2.2.1

theorem timers_pause {r : Ram} (h : paused r = true) : paused (timersApply r) = true := by
  simpa only [paused,timersApply_out r 0x776 (by decide)] using h

theorem debounce_next {r : Ram} (h : Hold r) (j k : UInt8) :
    (timersApply (afterPause r j k)) 0x777 = r 0x777 - 1 := by
  rw [timersApply_out _ 0x777 (by decide)]
  simp [afterPause,pauseSt,pauseApply,pauseOn,Ram.set,h.1,h.2.1,h.2.2.2]

abbrev PausedReady (src x : Ram) := Ready src x ∧ paused x = true

private theorem pauseRow {src r : Ram} (tm : r 0x777 ≠ 0) :
    StSeg (Ready src) r 0x80EA 0xFC (pauseSt r) 0x80ED 0xFC := by
  intro δ _ t st k hk
  obtain ⟨hb,hg,hq⟩ := pause_seg δ t ⟨st.here,trivial⟩ k hk
  refine ⟨hb,fun j hj => ⟨(hg j hj).1,dom_of_all (D := fun a => !(tabPS.at a).isEmpty) (V := [0x80EA,0x80ED]) dom_PS _ (hg j hj).2⟩,fun hit => ?_⟩
  obtain ⟨at',fr,_⟩ := hq hit
  exact ⟨at',(agreeM_of_agree fr).trans (pauseSt_respM _ _ st.agree),⟨pauseKeep st.inv.1
    (by rw [st.agree 0x777 (by decide)]; exact tm) fr,Spike.bufP_congr (fun c hc =>
    (fr c (Spike.bufCell_facts hc).1).trans (Spike.buf_pause _ c hc)) st.inv.2⟩,by simp [FrameOk,frameS]⟩

private theorem readyTimers {src} : FnKeeps (PausedReady src) timersApply := by
  intro x y hx fr
  exact ⟨⟨timersKeep hx.1.1 hx.2 fr, Spike.bufP_congr (fun c hc =>
    (fr c (Spike.bufCell_facts hc).1).trans (Spike.buf_timers x c hc)) hx.1.2⟩,
    (paused_congr (agreeM_of_agree fr)).trans (timers_pause hx.2)⟩

private theorem preTail {src} : LeafPre (PausedReady src) spec_sprT1 := fun _ hx =>
  P_of_cond (tailF true) tail_checks.2.1 tail_checks.2.2.2.1 fun c hc =>
    tailF_of (lt80_of_ctl ((ctl_P_iff _).mp hx.1.1.ctrl)) hx.2
      (List.all_eq_true.mp tail_checks.2.2.2.2.2 c hc)

/-- At 8138 the pause test bypasses both subroutines that write OAM or
shuffle RAM. The device polls can still wait. -/
private theorem spr {src r : Ram} (hp : paused r = true) :
    StSeg (Ready src) r 0x8138 0xFC r 0x8168 0xFC := by
  intro δ _ t st k hk
  obtain ⟨hb,hg,hq⟩ := Ok.pausedSprite_seg δ t ⟨st.here,(paused_congr st.agree).trans hp⟩ k hk
  refine ⟨hb,fun j hj => ⟨(hg j hj).1,?_⟩,fun hit => ?_⟩
  · exact List.all_eq_true.mp (show Ok.pausedSprite.dom.all (dV [0x8138,0x8168]) = true by native_decide)
      _ (List.contains_iff_mem.mp (hg j hj).2)
  · obtain ⟨at',eq⟩ := hq hit
    have spec (T : Spec) (lt : T.cells.all (fun c => decide (c < 0x800)) = true) :=
      T.P_congr (fun a ha => eq a (of_decide_eq_true (List.all_eq_true.mp lt a ha)))
    refine ⟨at',fun a ha => (eq a (Mcell_lt ha)).trans (st.agree a ha),⟨⟨?_,
      spec _ (by native_decide) st.inv.1.ctrl,spec _ (by native_decide) st.inv.1.sound,
      spec _ (by native_decide) st.inv.1.shuffle, audio_frame st.inv.1.audio (fun a ha => eq a
        (of_decide_eq_true (List.all_eq_true.mp (show audioCells.all (fun a => decide (a < 0x800)) = true by native_decide) a ha)))⟩,Spike.bufP_congr (fun a ha => eq a (Spike.bufCell_facts ha).2) st.inv.2⟩,by simp [FrameOk,frameS]⟩
    intro a ha
    have lo : a < 0x800 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1).1).1
    exact (eq a lo).trans (st.inv.1.frame a ha)

/-- The paused branch has exactly one model RAM at the tail for each pair of input bytes. -/
def Tail (src : Ram) (c : Plan.Core) : Prop :=
  ∃ j k, Stage (Ready src) (timersApply (afterPause src j k)) 0x8178 0xFB c

theorem bodyFlow {src : Ram} (h : Hold src) {e : Ext} (ext : ExtRel src e)
    (saved : ChainCase.SavedFrame src) :
    RunC (Stage (Shell src (E₀ 52 33)) src 0x808F 0xFC) (VT ++ 0x808F :: VH) 0x8178 (Tail src) ∧
    LevelPass (Stage (Shell src (E₀ 52 33)) src 0x808F 0xFC) (Tail src) := by
  obtain ⟨pre,prePass⟩ := shellReadFlow src src
  have rest (j k : UInt8) :
      RunC (Stage (Ready src) ((src.set 0x6FC j).set 0x6FD k) 0x80EA 0xFC)
        (VT ++ [0x80EA,0x80ED,0x80F0]) 0x8178
        (Stage (Ready src) (timersApply (afterPause src j k)) 0x8178 0xFB) ∧
      LevelPass (Stage (Ready src) ((src.set 0x6FC j).set 0x6FD k) 0x80EA 0xFC)
        (Stage (Ready src) (timersApply (afterPause src j k)) 0x8178 0xFB) := by
    let p := afterPause src j k
    have hp : paused p = true := stays j k h
    have ps := pauseRow (src := src) (r := (src.set 0x6FC j).set 0x6FD k) (by simpa [Ram.set] using h.2.2.2)
    have top := done_topScore (Inv := Ready src) (pre_of_empty rfl rfl)
      (lateLeaf (by simp [leaves]) (by native_decide)) p
    have tm := timed_stage (readyTimers (src := src)) e p
    have tmr : StSeg (Ready src) p 0x80F0 0xFC (timersApply p) 0x8138 0xFC := by
      apply run_post (Q := Stage (fun y => PausedReady src y ∧ ExtRel y (timersE e p)) _ _ _)
      · apply run_pre tm
        intro c sc
        exact ⟨sc.here,sc.agree,⟨⟨sc.inv,(paused_congr sc.agree).trans hp⟩,(ext_saved sc.inv.1 ext saved).1⟩,sc.frm⟩
      · intro c sc; exact ⟨sc.here,sc.agree,sc.inv.1.1,sc.frm⟩
    have sprite := spr (src := src) (timers_pause hp)
    have sp := run_post sprite (fun _ hc => stage_and (J := fun r => paused r = true)
      (fun _ ag => (paused_congr ag).trans (timers_pause hp)) hc)
    have endRow := done_sprT1 (preTail (src := src)) (fun x y hx q fr => lateLeaf (L := spec_sprT1)
      (by simp [leaves]) (by native_decide) (by native_decide) x y hx.1 q fr) (timersApply p)
    have sprites := sp.then endRow
    refine ⟨(Run.toC (((ps.then top).then tmr).then (run_dom' sprites (W := [0x8138,0x8178]) (by decide)))).dom
      (by decide),?_⟩
    have f₁ := levelRaw pause_seg (by native_decide) (fun _ h => ⟨h.here,trivial⟩) ps (LevelPrefix.pause.pre (fun _ h => h.1))
    have f₂ := levelLeaf spec_topScore check_topScore (pre_of_empty rfl rfl) top (by native_decide) (by native_decide) (by native_decide)
    have f₃ := levelRaw timers_seg (by native_decide) (fun _ h => ⟨h.here,trivial⟩) tmr (LevelPrefix.timers.pre (fun _ h => h.1))
    have f₄ := levelRaw Ok.pausedSprite_seg (by native_decide)
      (fun _ h => ⟨h.here,(paused_congr h.agree).trans (timers_pause hp)⟩) sp LevelPrefix.sprite
    have f₅ := levelRaw (segOk_of_checkS spec_sprT1 0xFB check_sprT1) (by native_decide)
      (fun _ h => ⟨h.here,spec_sprT1.R_of_top (by native_decide) _,preTail _ h.inv⟩) endRow
      (LevelPrefix.of_specS _ _ check_sprT1 (by native_decide))
    exact (((f₁.then f₂).then f₃).then f₄).then f₅
  refine ⟨((Run.toC pre).then (RunC.ex (fun j k => (rest j k).1))).dom (by decide),prePass.then ?_⟩
  exact LevelPass.choose (fun j k => (rest j k).2.post (fun _ st => ⟨j,k,st⟩))

theorem bodyBoth {src : Ram} (h : Hold src) {e : Ext} (ext : ExtRel src e)
    (saved : ChainCase.SavedFrame src) :
    RunC (Stage (Shell src (E₀ 52 33)) src 0x808F 0xFC) (VT ++ 0x808F :: VH) 0x8178 (Tail src) ∧
    Pass (Stage (Shell src (E₀ 52 33)) src 0x808F 0xFC) (Tail src) :=
  let b := bodyFlow h ext saved
  ⟨b.1,b.2.pass⟩

end Smb.Sim.RealHandler.Paused
