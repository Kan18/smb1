import Smb.Model.Game.BonusFramePause
import Smb.Model.Game.BonusHeadStage
import Smb.Model.Game.BonusFrameDomain
import Smb.Model.Game.BonusSideCertificate
import Smb.Model.Game.BonusSideStage
import Smb.Bound.BonusRoomLink

namespace Smb.Model.Game.BonusFrame
open Smb Smb.Plan Smb.Sim Smb.Model.Play Smb.Movement Smb.Routine.BonusBG
open Smb.Model.Game.BonusCoinLink (tR bufMapOf)
open Smb.Routine.BonusBufSub (preT)
open Smb.Goal.BonusFaithDP
variable {δ : Type} [Device δ]

/-- Semantics at the first collision return, measured against the RAM at the
call site. The coin observation uses the state seen by the probes. -/
structure Collision (call ret : Ram) (down : Bool) : Prop where
  motion : tR ret = collideF (bufMapOf call) down (tR call)
  mono : CoinMono (bufMapOf ret) (bufMapOf call)
  gone : CoinGone (bufMapOf call) (tR call) (bufMapOf ret)

theorem head_collision (G : Fns0) (t : Mach δ) {inv r} (st : Stage inv r 0xB15A 0xF7 t.core)
    (h : BonusHead.HeadRoom t.p.ram) (n : Nat) (before : ∀ j < n, (Mach.run j t).p.regs.pc ≠ 0xB15D)
    (arrived : (Mach.run n t).p.regs.pc = 0xB15D) (d : Bool) : Collision r (Mach.run n t).p.ram d := by
  obtain ⟨motion,map⟩ := BonusHead.at_first_return G t st h n before arrived
  obtain ⟨faith,mono,gone⟩ := Bound.BonusRoomLink.head_successor G st.agree h d
  exact ⟨motion.trans faith,map ▸ mono,map ▸ gone⟩

theorem lower_collision (G : Fns0) (t : Mach δ) {inv r} (st : Stage inv r 0xB15A 0xF7 t.core)
    (h : BonusFoot.Start t.p.ram) (spring : t.p.ram 0x70E = 0) (speed : t.p.ram 0x57 ≠ 128)
    {v} (pick : BonusFoot.predictAt t.p.ram = some v) (n : Nat)
    (before : ∀ j < n, (Mach.run j t).p.regs.pc ≠ 0xB15D) (arrived : (Mach.run n t).p.regs.pc = 0xB15D) (d : Bool) :
    Collision r (Mach.run n t).p.ram d := by
  obtain ⟨motion,map⟩ := BonusFoot.at_first_return G t st h spring speed pick n before arrived
  obtain ⟨faith,_,mono,gone⟩ := BonusFoot.pickup_successor G st.agree h spring speed pick d
  exact ⟨motion.trans faith,map ▸ mono,map ▸ gone⟩

/-- Physical endpoint evidence accepted by the faithful path construction. -/
inductive Frame (δ : Type) [Device δ] : Ram → Ram → Prop where
  | hold (t : Mach δ) (w : WideRows) {g} (ok : Leaf.Ok.HandlerEntryOk t.core) (hg : Abs t.core g)
      (hold : RealHandler.Paused.Hold t.p.ram) {n} (done : t.Done n) (clean : t.Clean n) :
      Frame δ t.p.ram (enterCore (Mach.run n t).core).p.ram
  | enterPause (t : Mach δ) {n : Nat} (done : t.Done n)
      (awake : t.p.ram 0x776 &&& 1 = 0)
      (paused : (enterCore (Mach.run n t).core).p.ram 0x776 &&& 1 ≠ 0)
      (motion : tR (enterCore (Mach.run n t).core).p.ram = tR t.p.ram)
      (map : bufMapOf (enterCore (Mach.run n t).core).p.ram = bufMapOf t.p.ram) :
      Frame δ t.p.ram (enterCore (Mach.run n t).core).p.ram
  | moving (start call : Ram) (t : Mach δ) (k : Fin 4) (ab : UInt8) (x : In)
      (room : RoomStep (bufMapOf start) x (tR start))
      (hpre : tR call = withA (preT x (tR start)) (tR start).s.prevA)
      (map : bufMapOf call = bufMapOf start) (collision : Collision call t.p.ram x.down)
      (pad : ab &&& 0x80 = if x.a then 0x80 else 0)
      (row : Admitted k ab t.p) (saved : ChainCase.SavedFrame t.p.ram) (off : t.ctrl &&& 0x80 = 0) :
      Frame δ start (enterCore (Mach.run (duration k) t).core).p.ram

private theorem gone_withA (b b' : Map) (t : T) (a : UInt8) :
    CoinGone b (withA t a) b' = CoinGone b t b' := rfl

private theorem replaceA (t : T) (a : UInt8) : withA (withA t a) t.s.prevA = t := rfl

set_option maxHeartbeats 1000000 in
theorem path_of_frames (r : Nat → Ram) (k : Nat) (steps : ∀ j < k, Frame δ (r j) (r (j+1)))
    (fire : ∃ x, RoomStep (bufMapOf (r k)) x (tR (r k)) ∧ (tStepF (bufMapOf (r k)) x (tR (r k))).evt = 1) :
    FCanFire (k+1) (tR (r 0)) (bufMapOf (r 0)) := by
  apply Bound.BonusRoomLink.path_of_steps r k _ fire
  intro j hj
  generalize e1 : r j = start
  generalize e2 : r (j+1) = next
  have h := e1 ▸ steps j hj
  rw [e2] at h
  cases h with
  | hold t w ok hg hold done clean =>
    obtain ⟨s,m⟩ := paused_return t w ok hg hold done clean
    exact Or.inl ⟨s,by rw [m]; exact fun _ h => h⟩
  | enterPause t done awake paused motion map =>
    exact Or.inl ⟨motion,by rw [map]; exact fun _ h => h⟩
  | moving start call t k ab x room hpre map collision pad row saved off =>
    obtain ⟨_,_,_,motion,_,buf⟩ := suffix k ab t row saved off
    refine Or.inr ⟨x,room,?_,?_,?_⟩
    · rw [motion,collision.motion,hpre,map,collideF_withA,pad,← tStepF_prevA (bufMapOf start) x (tR start)]
      exact (replaceA (tStepF _ _ _) _).symm
    · rw [buf,←map]; exact collision.mono
    · have g := collision.gone
      rw [map,hpre,gone_withA] at g
      rw [buf]; exact g

#print axioms path_of_frames
end Smb.Model.Game.BonusFrame
