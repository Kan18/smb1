import Smb.Model.Game.ExtTimers
import Smb.Model.Game.RelStep
import Smb.Sim.TimersSeg
import Smb.Sim.RunPlayW

/-! # The hardware timer row with a changing game extension -/
namespace Smb.Model.Game
open Smb.Plan Smb.Model.Play Smb.Sim

theorem timersE_agreeM {r t : Ram} (h : AgreeM r t) (e : Ext) : timersE e r = timersE e t := by
  simp only [timersE,timersRuns,h 0x776 (by decide),h 0x747 (by decide),h 0x77F (by decide)]

/-- The ROM's timer segment updates its description using the modeled row input.
The auxiliary invariant only needs its original RAM preservation theorem. -/
theorem timed_stage {J : Ram → Prop} (keep : FnKeeps J timersApply) (e : Ext) (r : Ram) :
    StSeg2 (fun x => J x ∧ ExtRel x e) (fun y => J y ∧ ExtRel y (timersE e r))
      r 0x80F0 0xFC (timersApply r) 0x8138 0xFC := by
  unfold StSeg2 Run
  refine seg_mono (P := Stage (fun x => J x ∧ ExtRel x e) r 0x80F0 0xFC) ?_
    (dom_of_all (D := fun a => !(tabTM.at a).isEmpty) (V := [0x80F0,0x8138]) dom_TM) (fun _ _ _ h => h)
  intro δ _ t st k hk
  obtain ⟨safe,good,hit⟩ := timers_seg δ t ⟨st.here,trivial⟩ k hk
  refine ⟨safe,good,fun pc => ?_⟩
  obtain ⟨at',ag,_⟩ := hit pc
  have outside : ∀ a ∈ extCells, ¬ Junk a := by unfold Junk; decide +kernel
  have ext := extRel_timers st.inv.2
  rw [timersE_agreeM st.agree] at ext
  exact ⟨at',(agreeM_of_agree ag).trans (timers_respM _ _ st.agree),
    ⟨keep _ _ st.inv.1 ag,(extRel_congr (fun a ha => ag a (outside a ha))).mpr ext⟩,
    by intro item hi; simp [frameS] at hi⟩

/-- The timer input is after the pause row. The extension supplied to the
remaining wide step is precisely the one proved by `timed_stage`. -/
def timedPlayStep (F : FnsW Ext) (j k : UInt8) (e : Ext) (r : Ram) : List (Ram × Ext) :=
  let p := F.d.pause ((r.set 0x6FC j).set 0x6FD k)
  tailOutW F (timersE e p) (F.d.timers p)

theorem timed_game_step (w : WideRows) (slot coin : Bool) (e : Ext) (r : Ram) (j k : UInt8) :
    timedPlayStep (w.gameFns slot coin) j k e r =
      playStepW (w.gameFns slot coin) j k (timersE e (afterPause r j k)) r := rfl

/-- Select game enemy outcomes whose input extension was already updated by the timer row.
This replaces the legacy enemy callback. The load row and the ROM functions
for other sites retain their supplied implementations. -/
def WideRows.afterTimers (w : WideRows) (withStomp : Bool) : WideRows :=
  { w with rom := { w.rom with
      enemies := enemiesAfterTimers withStomp } }

/-- At castle task 4, a long tick from two leaves one. The game's no-contact
enemy outcome retains one, and the star-flag task itself cannot advance to task 5. -/
theorem wait_two_to_one {r q : Ram} {e : Ext} {s y : UInt8} (tick : timersRuns r = true)
    (flag : e.starFlag = some (s,y,2)) (pu : e.pu = .none) (task : q 0x746 = 4) :
    let next := timersE e r
    next.starFlag = some (s,y,1) ∧
      (q,next) ∈ enemiesAfterTimers true next q ∧
      Smb.Exec.Game.starFlagTasks next.starFlag q = [(q,next.starFlag)] := by
  have sf : (timersE e r).starFlag = some (s,y,1) := by simp [timersE,tickE,tick,flag,tdec] <;> decide
  exact ⟨sf, enemiesAfterTimers_wait _ sf (by decide) pu task, by simp [sf,Smb.Exec.Game.starFlagTasks,task]⟩

/-- Compose the real handler prefix up to $80F0 with the proved timer row
and the tail rows starting at $8138. The tail is instantiated at the updated
extension. Neither input contract mentions an unchanged timer extension. -/
theorem timed_body (w : WideRows) (J : Ram → Prop) (e : Ext) (r : Ram)
    {P : Plan.Core → Prop} {V : List UInt16}
    (before : RunC P V 0x80F0 (fun c => ∃ j k,
      Stage (fun x => J x ∧ ExtRel x e) (afterPause r j k) 0x80F0 0xFC c))
    (boundary : (Bnd 0x8178 && !V.contains 0x8178 && (0x80F0 : UInt16) != 0x8178) = true)
    (keep : FnKeeps J timersApply)
    (tail : ∀ e' t, RunC (Stage (fun x => J x ∧ ExtRel x e') t 0x8138 0xFC) VT 0x8178
      (fun c => ∃ o ∈ tailOutW w.handler.full e' t,
        Stage (fun x => J x ∧ ExtRel x o.2) o.1 0x8178 0xFB c)) :
    RunC P ((VT ++ 0x8138 :: [0x80F0,0x8138]) ++ 0x80F0 :: V) 0x8178
      (fun c => ∃ j k, ∃ o ∈ timedPlayStep w.handler.full j k e r,
        Stage (fun x => J x ∧ ExtRel x o.2) o.1 0x8178 0xFB c) := by
  apply before.then _ boundary
  apply RunC.ex
  intro j k
  exact (Run.toC (timed_stage keep e (afterPause r j k))).then (tail _ _)

#print axioms timed_body
#print axioms timed_stage
end Smb.Model.Game
