import Smb.Bound.RoomPathsStep

/-! Local byte tests for the moving case. The motion calculation uses
LaunchPrepared and the jump cases of LaunchTerrainStep.admissible_jump.
The scan argument adapts RelStepInputs.hitInputs_scan to every choice of
the missing bytes. The address inversion follows RoomIngressSeed. -/
namespace Smb.Bound.RoomPaths
open Smb Smb.Model.Play Smb.Model.Game Smb.Sim Smb.Movement
open Smb.Model.Game.BonusCoinLink (tR bufMapOf cellAddr tile_bufMap)
open Smb.Goal.BonusRoom Smb.Goal.BonusFaithDP Smb.Routine.BonusBG
open Smb.Routine.BonusMapKeep (CoinSub)
open SurfaceTiming LaunchMotion
set_option maxRecDepth 10000

private def speedOK (s : S) := (s.st = 0 ∨ s.st = 1 ∨ s.st = 2) ∧ s.vy + 0x40 < 0x80

private theorem updated_speed (s : S) (i : In) (h : speedOK s) :
    speedOK (timerSet (effectiveLR i s) i.b (Movement.jumpStart (heldA i) s)) := by
  have ok : speedOK (Movement.jumpStart (heldA i) s) := by
    unfold Movement.jumpStart
    split
    · refine ⟨Or.inr (Or.inl rfl),?_⟩
      generalize Movement.jumpClass s.abs = c
      rcases c with _|_|_|_|k <;> simp only [Movement.tbl5] <;> decide
    · exact h
  unfold timerSet
  split <;> exact ok

structure Controls (q : Ram) : Prop where
  land : q 0x74E ≠ 0
  dry : q 0x704 = 0
  spring : q 0x70E = 0
  enabled : q 0x70B = 0
  states : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2
  speed : q 0x9F + 0x40 < 0x80
  left : Exec.Routine.clampLeft (moved q) = false
  right : Exec.Routine.clampRight (moved q) = false

theorem Controls.motion {q : Ram} (h : Controls q) (eng : q 0x0E = 8) : Motion q := by
  have good : speedOK (tR (prepared q)).s := by
    rw [(prepared_project q eng h.land h.dry h.spring).1]
    exact updated_speed (tR q).s (input q) ⟨h.states,h.speed⟩
  have keep (i : UInt16) (hi : i ∈ ([0x704,0x70B,0x70E] : List UInt16)) : prepared q i = q i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;>
      exact (prepared_carried q _ (by decide)).trans (ctrl_frame _ _ (by decide) (by decide) (by decide) (by decide))
  have climb : ctrlInApply q 0x1D ≠ 3 := by
    rw [ctrl_frame _ _ (by decide) (by decide) (by decide) (by decide)]
    rcases h.states with e|e|e <;> rw [e] <;> decide
  exact ⟨⟨eng,climb,(keep _ (by decide)).trans h.enabled,good.1,(keep _ (by decide)).trans h.dry,
    (keep _ (by decide)).trans h.spring,good.2⟩,h.land,h.dry,h.spring,h.enabled,h.states,h.speed,h.left,h.right⟩

private theorem scan : ∀ n : Fin 416,
    let i := (0x500 + n.val.toUInt16 : UInt16)
    let c := n.val%16 + (if n.val < 208 then 0 else 16)
    let y := n.val%208/16
    c < 32 ∧ y < 13 ∧ cellAddr c y = i ∧ i ≠ 0x3EE ∧ i ≠ 0x6BC ∧ i ≠ 0x79D := by native_decide

/-- Absence of new $23 cells follows from the observed pickup effect.
Even the hidden slot and coin-brick choices cannot start a block object. -/
theorem ctrlE_unchanged (e : Ext) (slot coin : Bool) {r out : Ram}
    (sub : CoinSub (bufMapOf out) (bufMapOf r)) :
    ctrlE (fun _ => out) e (hitInputs r slot coin) = e := by
  have none : hitCell (fun _ => out) (hitInputs r slot coin) = none := by
    unfold hitCell
    apply List.find?_eq_none.mpr
    intro i hi
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hc,hy,addr,a,b,c⟩ := scan ⟨n,List.mem_range.mp hn⟩
    have h := sub (n%16 + (if n < 208 then 0 else 16)) _ hy
    rw [tile_bufMap _ _ _ hc hy,tile_bufMap _ _ _ hc hy,addr] at h
    dsimp only at a b c h
    rcases h with same|⟨_,same⟩ <;> simp [hitInputs,Ram.set,a,b,c,same]
  simp only [ctrlE,none]

/-- Bounds at the controller and the post-scroll player position. -/
structure Probes (q : Ram) : Prop where
  controls : Controls q
  enabled : q 0x716 = 0
  small : q 0x754 = 1
  player : q 0x753 = 0
  vram : q 0x300 ≤ 0xE0
  page : preProbe q 0x6D = 0
  ypage : preProbe q 0xB5 = 1
  high : preProbe q 0xCE < 207
  speed : preProbe q 0x57 ≠ 128
  region : let p := tR (preProbe q)
           128 ≤ p.s.vy → 4 ≤ p.s.y &&& 15 → p.t784 = 0 → RoomContact.HeadRegion p.pixel p.s.y.toNat

theorem Probes.contact {g : Game} {a b : UInt8} (h : Probes (ctrl g a b))
    (play : Playing g) (room : RoomBuf (bufMapOf (preProbe (ctrl g a b)))) :
    let call := preProbe (ctrl g a b)
    (BonusFoot.Start call ∧ call 0x57 ≠ 128) ∨ BonusHead.HeadRoom call := by
  let q := ctrl g a b
  have eng : q 0x0E = 8 := (timer_dispatch _ a b).2.2.trans play.2
  obtain ⟨_,_,engine,dry,land⟩ := probe_control play.1 (h.controls.motion eng)
  have ready : RoomContact.Ready (preProbe q) :=
    ⟨(probe_static q (by decide)).trans h.enabled,engine,dry,(probe_static q (by decide)).trans h.small,
      probe_small h.small,h.page,h.ypage,h.high,land,(probe_static q (by decide)).trans h.player,
      (probe_static q (i := 0x300) (by decide)) ▸ h.vram⟩
  have px : (tR (preProbe q)).pixel < 256 := by
    rw [BonusHead.tR_pixel _ h.page]; exact UInt8.toNat_lt _
  exact ready.contact h.speed (RoomContact.clear_of_region room _ px h.region)

/-- Mode-independent byte preservation needed by the standard engine tail.
This is automatic on bgcOk. The callback must establish it on its own rows. -/
def AuxFrame (call ret : Ram) :=
  ∀ i ∈ (0xB5 :: aux), ret i = call i

theorem aux_frame (G : Fns0) (call : Ram)
    (other : bgcOk call = false → AuxFrame call (G.bgc call)) : AuxFrame call (G.full.bgc call) := by
  simp only [Fns0.full,Exec.Play.bgcOk_eq,Exec.Play.bgcApply_eq]
  split
  · intro i hi
    have check : (0xB5 :: aux).all (fun i => !bgcW.contains i) = true := by native_decide
    exact bgcApply_keep _ (by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp check i hi)
  · next n => exact other (Bool.eq_false_iff.mpr n)

theorem Idle.aux {r s : Ram} (h : Idle r) (k : AuxFrame r s) : Idle s := by
  constructor
  · rw [Exec.Play.flagHere,k 0x1B (by decide)]; exact h.flag
  · rw [clockZero,k 0x7F8 (by decide),k 0x7F9 (by decide),k 0x7FA (by decide)]; exact h.clock
  · rw [starNarrow,k 0x79F (by decide)]; exact h.star
  · rw [engIdle,k 0x71F (by decide),k 0x73D (by decide)]; exact h.parser

/-- Residual conditions on the open functions only, at the concrete calls.
The extension supplied to Extra does not depend on either hidden hit bit. -/
structure Callbacks (w : WideRows) (e : Ext) (call : Ram) : Prop where
  bg : RoomContact.Fallback w.rom.d call
  frame : bgcOk call = false → AuxFrame call (w.rom.d.bgc call)
  extra : Extra w e (holeApply (w.rom.d.full.bgc call))

structure Checks (w : WideRows) (g : Game) (a b : UInt8) : Prop where
  run : toRam g 0x747 = 0
  probes : Probes (ctrl g a b)
  mt : blockMTT g.ext = true
  obj : blockObjT g.ext = true
  fire : fireNarrow (preProbe (ctrl g a b)) = true
  idle : Idle (preProbe (ctrl g a b))
  callbacks : let q := ctrl g a b
              let call := preProbe q
              (collideF (bufMapOf call) (input q).down (tR call)).evt ≠ 1 →
              Callbacks w (timersE g.ext (afterPause (toRam g) a b)) call

set_option maxHeartbeats 700000 in
theorem Checks.active {w : WideRows} {g : Game} {a b : UInt8}
    (h : Checks w g a b) (p : Playing g) (awake : paused (afterPause (toRam g) a b) = false)
    (sub : CoinSub (bufMapOf (toRam g)) bonusMap) (slot coin : Bool) : Active w g a b slot coin := by
  let q := ctrl g a b
  let r := preProbe q
  let e := timersE g.ext (afterPause (toRam g) a b)
  have eng : q 0x0E = 8 := (timer_dispatch _ a b).2.2.trans p.2
  have m := h.probes.controls.motion eng
  refine ⟨h.run,m,sub,?_⟩
  dsimp only
  intro nf
  have cb := h.callbacks nf
  have k := aux_frame w.rom.d r cb.frame
  have room : RoomBuf (bufMapOf r) := by
    rw [show bufMapOf r = _ from (probe_map q).trans (control_obs awake h.run).2]
    exact ⟨_,fun _ _ _ => Or.inl rfl,sub⟩
  have contact := h.probes.contact p room
  obtain ⟨play,spring,_⟩ := probe_control p.1 m
  have sub' := nonfire_coins (w := w) contact cb.bg play spring room nf
  have same : afterHit w g a b slot coin = e := ctrlE_unchanged e slot coin sub'
  refine ⟨contact,cb.bg,?_⟩
  rw [same]
  refine ⟨?_,?_,h.idle.aux k,h.mt,h.obj,cb.extra⟩
  · rw [holeNear,k 0xB5 (by decide),show r 0xB5 = 1 from h.probes.ypage]; decide
  · rw [fireNarrow,k 0x756 (by decide)]; exact h.fire

#print axioms Checks.active
#print axioms ctrlE_unchanged
#print axioms Probes.contact
end Smb.Bound.RoomPaths
