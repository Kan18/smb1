import Smb.Bound.RoomPathsBudget
import Smb.Bound.RoomPathsTail
import Smb.Bound.RoomPathsCoins
import Smb.Model.Game.RoomFireRom

/-! From a game edge to a continuation in the faithful search. Adapt the
still/moving split of old Goal/BonusRoom and the latch calculation of
BonusFrame.path_of_frames. No machine trajectory or frame relation is input. -/
namespace Smb.Bound.RoomPaths
open Smb Smb.Plan Smb.Model.Play Smb.Model.Game Smb.Sim Smb.Movement
open Smb.Model.Game.BonusCoinLink (tR bufMapOf)
open Smb.Model.Game.BonusFrame (withA collideF_withA tStepF_prevA)
open Smb.Goal.BonusRoom Smb.Goal.BonusFaithDP Smb.Routine.BonusBG
open Smb.Routine.BonusBufSub (preT)
open Smb.Routine.BonusMapKeep (CoinSub)
open SurfaceTiming
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def Playing (g : Game) : Prop := inPlay (toRam g) = true ∧ toRam g 0x0E = 8

def Can (g : Game) (k : Nat) : Prop := FCanFire k (tR (toRam g)) (bufMapOf (toRam g))

def ctrl (g : Game) (a b : UInt8) := controlRam (toRam g) a b

def afterHit (w : WideRows) (g : Game) (a b : UInt8) (slot coin : Bool) :=
  (w.gameFns slot coin).ctrlE (timersE g.ext (afterPause (toRam g) a b)) (preProbe (ctrl g a b))

/-- Checks on the non-trigger branch. Fallback is vacuous for bgcOk.
An opaque collision is required to respect the ROM return on the projected
cells, the AB latch input and phase, including the routine byte. -/
structure ReturnGuards (w : WideRows) (e : Ext) (call : Ram) : Prop where
  contact : (BonusFoot.Start call ∧ call 0x57 ≠ 128) ∨ BonusHead.HeadRoom call
  link : RoomContact.Fallback w.rom.d call
  tail : Tail w e (w.rom.d.full.bgc call)

/-- Local guards on the selected pad pair. Only the nonfiring collision
needs a return and engine tail. The map may have lost any subset of coins. -/
structure Active (w : WideRows) (g : Game) (a b : UInt8) (slot coin : Bool) : Prop where
  run : toRam g 0x747 = 0
  motion : Motion (ctrl g a b)
  buffer : CoinSub (bufMapOf (toRam g)) bonusMap
  guards : let q := ctrl g a b
           let call := preProbe q
           (collideF (bufMapOf call) (input q).down (tR call)).evt ≠ 1 →
           ReturnGuards w (afterHit w g a b slot coin) call

theorem room_step {B : Map} (sub : CoinSub B bonusMap) (x : In) (t : T) : RoomStep B x t :=
  ⟨B,fun _ _ _ => Or.inl rfl,sub,fun ne => False.elim (ne rfl)⟩

theorem nonfire_return {w : WideRows} {e : Ext} {call : Ram} {d : Bool}
    (h : ReturnGuards w e call) (play : inPlay call = true) (spring : call 0x70E = 0)
    (room : RoomBuf (bufMapOf call)) (nf : (collideF (bufMapOf call) d (tR call)).evt ≠ 1) :
    let out := w.rom.d.full.bgc call
    BonusFrame.Collision call out d ∧ out 0x0A = call 0x0A ∧ inPlay out = true ∧ out 0x0E = 8 := by
  rcases h.contact with ⟨start,speed⟩|head
  · exact RoomContact.model_nonfire _ start spring speed room play h.link nf
  · exact RoomContact.model_head _ head play h.link d

theorem nonfire_coins {w : WideRows} {call : Ram} {d : Bool}
    (contact : (BonusFoot.Start call ∧ call 0x57 ≠ 128) ∨ BonusHead.HeadRoom call)
    (link : RoomContact.Fallback w.rom.d call) (play : inPlay call = true) (spring : call 0x70E = 0)
    (room : RoomBuf (bufMapOf call)) (nf : (collideF (bufMapOf call) d (tR call)).evt ≠ 1) :
    CoinSub (bufMapOf (w.rom.d.full.bgc call)) (bufMapOf call) := by
  rcases contact with ⟨start,speed⟩|head
  · exact coinSub_effect (RoomContact.model_supported w.rom.d start spring speed
      (RoomContact.room_supported room _) play link nf).1
  · exact coinSub_head head (RoomContact.model_head_cells w.rom.d head play link).1

private theorem gone_phase (B C : Map) (p : T) (a : UInt8) :
    CoinGone B (withA p a) C = CoinGone B p C := rfl

private theorem restore (t : T) (a : UInt8) : withA (withA t a) t.s.prevA = t := rfl

private theorem withA_evt (t : T) (a : UInt8) : (withA t a).evt = t.evt := rfl

private theorem fire_phase (B : Map) (t : T) (a : UInt8) (x : In)
    (fire : (collideF B x.down (withA (preT x t) a)).evt = 1) : (tStepF B x t).evt = 1 := by
  rw [collideF_withA,withA_evt] at fire
  unfold tStepF; exact fire

attribute [local irreducible] collideF preT withA preProbe

private theorem saved_step (B : Map) (t : T) (a : UInt8) (x : In) :
    withA (collideF B x.down (withA (preT x t) a)) (LaunchMotion.heldA x) = tStepF B x t := by
  rw [collideF_withA,LaunchMotion.heldA,← tStepF_prevA B x t]
  exact restore (tStepF B x t) a

private theorem pull {B C : Map} {t u : T} (x : In) (room : RoomStep B x t)
    (eq : u = tStepF B x t) (none : u.evt = 0) (mono : CoinMono C B)
    (gone : CoinGone B (preT x t) C) (k : Nat) (later : FCanFire k u C) : FCanFire (1+k) t B := by
  rw [Nat.add_comm]
  exact Or.inr ⟨x,room,Or.inr ⟨eq ▸ none,C,mono,gone,eq ▸ later⟩⟩

theorem pull_move {g v : Game} {x : In} {call ret : Ram}
    (room : RoomStep (bufMapOf (toRam g)) x (tR (toRam g)))
    (pose : tR call = withA (preT x (tR (toRam g))) (tR (toRam g)).s.prevA)
    (map : bufMapOf call = bufMapOf (toRam g))
    (pad : call 0x0A &&& 0x80 = LaunchMotion.heldA x)
    (coll : BonusFrame.Collision call ret x.down) (ab : ret 0x0A = call 0x0A)
    (out : Keeps (latch ret) (toRam v)) :
    ∀ k, Can v k → Can g (1+k) := by
  obtain ⟨motion,buf⟩ := out.obs
  obtain ⟨save,keep⟩ := latch_obs ret
  rw [save,coll.motion,pose,map,ab,pad,saved_step] at motion
  have mono := coll.mono
  have gone := coll.gone
  rw [map] at mono
  rw [map,pose,gone_phase] at gone
  rw [keep] at buf
  intro k later
  apply pull x room motion rfl _ _ k later
  · rw [buf]; exact mono
  · rw [buf]; exact gone

theorem active_pull {w : WideRows} {g v : Game} {a b : UInt8} {slot coin : Bool} {j N : Nat}
    (p : Playing g) (budget : Budget Can N g j) (early : j+1 < N)
    (awake : paused (afterPause (toRam g) a b) = false) (h : Active w g a b slot coin)
    {o : Ram × Ext} (eq : v.ram = canon o.1)
    (mem : o ∈ coreOutW (w.gameFns slot coin) (timersE g.ext (afterPause (toRam g) a b))
      (timed (toRam g) a b)) :
    Playing v ∧ CoinSub (bufMapOf (toRam v)) (bufMapOf (toRam g)) ∧ ∀ k, Can v k → Can g (1+k) := by
  let q := ctrl g a b
  let x := input q
  let call := preProbe q
  let ret := w.rom.d.full.bgc call
  let e := afterHit w g a b slot coin
  let F := w.gameFns slot coin
  obtain ⟨pose,map,pad⟩ := probe_obs w.rom.d awake h.run h.motion
  have room := room_step h.buffer x (tR (toRam g))
  have nf : (collideF (bufMapOf call) x.down (tR call)).evt ≠ 1 := by
    intro fire
    unfold call at fire
    rw [show tR (preProbe q) = _ from pose,show bufMapOf (preProbe q) = _ from map] at fire
    exact Nat.not_le_of_gt early (budget 1 (Or.inr ⟨x,room,Or.inl (fire_phase _ _ _ x fire)⟩))
  have guards : ReturnGuards w e call := h.guards nf
  obtain ⟨play,spring,_⟩ := probe_control p.1 h.motion
  have cr : RoomBuf (bufMapOf call) := by rw [show bufMapOf call = _ from map]; exact room.buf
  obtain ⟨coll,ab,pr,eng⟩ := nonfire_return guards play spring cr nf
  obtain ⟨mid,m,post⟩ := List.mem_flatMap.mp mem
  change mid ∈ routOutW F _ q at m
  rw [routOutW,ite_eq_left (show q 0x0E = 8 from h.motion.mobile.routine),
    List.mem_singleton,show ctrlPreW F.d q = call from pre_eq w slot coin h.motion.mobile] at m
  subst mid
  have tail : Keeps (latch ret) o.1 := tail_keeps slot coin pr guards.tail post
  have live : inPlay (latch ret) = true := pr
  have out := tail.trans (canon_keeps eq (tail.play live))
  have sub : CoinSub (bufMapOf (toRam v)) (bufMapOf (toRam g)) := by
    rw [out.obs.2,(latch_obs ret).2,← map]
    exact nonfire_coins (w := w) guards.contact guards.link play spring cr nf
  exact ⟨⟨out.play live,(out 0x0E (by decide)).trans eng⟩,sub,
    pull_move room pose map pad coll ab out⟩

theorem trigger_budget {g : Game} {a b : UInt8} {j N : Nat} (F : Fns0)
    (budget : Budget Can N g j) (awake : paused (afterPause (toRam g) a b) = false)
    (run : toRam g 0x747 = 0) (m : Motion (ctrl g a b))
    (room : RoomBuf (bufMapOf (toRam g))) (hit : RoomFire.Trigger (preProbe (ctrl g a b))) :
    N ≤ j+1 := by
  obtain ⟨pose,map,_⟩ := probe_obs F awake run m
  obtain ⟨step,evt⟩ := RoomFire.witness (input (ctrl g a b)) room pose map hit
  exact budget 1 (Or.inr ⟨_,step,Or.inl evt⟩)

#print axioms active_pull
#print axioms trigger_budget
end Smb.Bound.RoomPaths
