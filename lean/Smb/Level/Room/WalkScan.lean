import Smb.Model.Game.RoomContact
import Smb.Model.Game.RoomFireRom

/-!
# The bonus room: a collision that the faithful scan calls quiet is one that `Bgc.bgcOk` covers

A port of `RoomCoverageQuiet`, `RoomCoverageFeet` and the first half of `RoomCoverageClassify`; see `WalkKeep`.
-/
namespace Smb.Level.Room.Call
open Smb Smb.Plan Smb.Sim Smb.Sim.Bgc Smb.Model.Play Smb.Model.Game Smb.Movement
open Smb.Routine Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin
open Smb.Routine.BonusCoinPath
open Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Model.Game.BonusCoinLink (bufMapOf tR projections_agree)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

open BonusFoot RoomContact Smb.Goal.BonusFaithDP
open Smb.Routine.BonusBG (coin_at near_zc)
variable {B : Map} {t u : T} {r s : Ram}

def ScanMiss (B : Map) (t : T) :=
  ∀ u, feet B t = some u → ∀ c d, side B u = some (c,d) → coinT c = false

private theorem both_miss (room : RoomBuf B) (ord : ScanMiss B t)
    (fe : feet B t = some u) (low : 8 ≤ u.s.y) :
    coinT (tileAt B u 2 24) = false ∧ coinT (tileAt B u 13 24) = false := by
  have left : coinT (tileAt B u 2 24) = false := by
    by_cases l : tileAt B u 2 24 = 0
    · rw [l]; decide
    exact ord _ fe _ 2 (by simp [side,sideAct,UInt8.not_lt.mpr low,l])
  refine ⟨left,Bool.eq_false_iff.mpr ?_⟩
  intro right
  obtain ⟨lim,a,b,rows⟩ := coin_at room.geom right
  have near := near_zc room.geom u 13 2 24 a b (by decide) (by decide)
    ⟨lim,by omega,by omega⟩
  have zero := near.resolve_right (by simp [left])
  have nz : tileAt B u 13 24 ≠ 0 := by intro eq; rw [eq] at right; contradiction
  have scan : side B u = some (tileAt B u 13 24,1) := by
    simp [side,sideAct,UInt8.not_lt.mpr low,zero,nz]
  rw [ord _ fe _ _ scan] at right; contradiction

theorem quiet_side_scan (room : RoomBuf B) (ord : ScanMiss B t) (fe : feet B t = some u)
    (map : bufMapOf s = B) (pg : s 0x6D = 0) (eb : s 0xEB = 14)
    (px : (tR s).pixel = u.pixel) (y : s 0xCE = u.s.y) (high : s 0xCE < 207) :
    noSideCoin cart s = true ∧ noSideClimb cart s = true := by
  by_cases low : 8 ≤ s 0xCE
  · obtain ⟨a,b,c,d,_⟩ := side_tileAt (prg := cart)
      (codeAt_of_matches _ _ _ (by native_decide)) (codeAt_of_matches _ _ _ (by native_decide)) s pg eb low high
    have atTile (k : Nat) : tileAt (bufMapOf s) (tR s) k 24 = tileAt B u k 24 := by
      rw [map,Routine.BonusBG.tileAt_eq,Routine.BonusBG.tileAt_eq,px,show (tR s).s.y = u.s.y from y]
    have clear (k : Nat) : climbable (tileAt B u k 24) = false := by
      rw [climbable_eq]; exact (roomTile_ok _ (RoomContact.probe room u k 24)).1
    obtain ⟨l,r⟩ := both_miss room ord fe (y ▸ low)
    have coins (v : UInt8) : isCoin v = coinT v := rfl
    simp [noSideCoin,noSideClimb,a,b,c,d,atTile,clear,coins,l,r]
  · have no : ¬32 ≤ s 0xCE := fun h => low (UInt8.le_trans (by decide) h)
    simp [noSideCoin,noSideClimb,upperProbes,lowerProbes,low,no]

theorem quiet_side (room : RoomBuf B) (ord : Ordinary B t) (fe : feet B t = some u)
    (map : bufMapOf s = B) (pg : s 0x6D = 0) (eb : s 0xEB = 14)
    (px : (tR s).pixel = u.pixel) (y : s 0xCE = u.s.y) (high : s 0xCE < 207) :
    noSideCoin cart s = true ∧ noSideClimb cart s = true :=
  quiet_side_scan room (fun u fe c d scan => (ord.scan u fe c d scan).1) fe map pg eb px y high

theorem no_pipe {d : Bool} (room : RoomBuf (bufMapOf r)) (pg : r 0x6D = 0)
    (small : r 0x754 = 1) (spring : r 0x70E = 0)
    (nf : (Routine.BonusBG.collideF (bufMapOf r) d (tR r)).evt ≠ 1)
    (go : bgcGo r = true) :
    noSidePipeEntry cart (RoomFire.probes r) = true := by
  have box : bgcY (bgcPre r) = 2 := by
    rw [bgcY,bgcPre_other r (i := 0x754) (by decide) (by decide),small]
    cases bgcPre r 0x714 != 0 <;> rfl
  apply Classical.byContradiction
  intro hit
  exact nf (RoomFire.bgc_fire room ⟨go,pg,box,spring,Bool.eq_false_iff.mpr hit⟩ d)


open BonusFoot RoomContact Smb.Goal.BonusFaithDP
variable {B : Map} {t : T} {r q : Ram}

structure Aligned (q : Ram) (B : Map) (t : T) : Prop where
  map : bufMapOf q = B
  pg : q 0x6D = 0
  x : t.pixel = (q 0x86).toNat
  y : t.s.y = q 0xCE
  high : q 0xCE < 207
  speed : t.s.vy = headSpeed cart q 2
  spring : q 0x70E = 0

theorem aligned (h : Start r) (spring : r 0x70E = 0) :
    Aligned (bgcPre r) (bufMapOf r) (t3 (bufMapOf r) (tR r)) := by
  let q := bgRam r
  have k (i : UInt16) (a : i ≠ 0x1D) (b : i ≠ 0x490) : q i = r i := bgRam_keep r i a b
  have pg : q 0x6D = 0 := (k _ (by decide) (by decide)).trans h.page
  have high : q 0xCE < 207 := by rw [k _ (by decide) (by decide)]; exact h.high
  have eq := headCheck_none_model (prg := BonusHead.rom) (codeAt_of_matches _ _ _ (by native_decide))
    (codeAt_of_matches _ _ _ (by native_decide)) (codeAt_of_matches _ _ _ (by native_decide))
    q pg ((k _ (by decide) (by decide)).trans h.small) ((k _ (by decide) (by decide)).trans h.crouch)
    high (by rw [k _ (by decide) (by decide)]; exact h.area) h.noBrickHit
  have m : bufMapOf q = bufMapOf r := bufMapOf_bgRam r
  have pose : tR q = BonusCoinLink.cColl (BonusCoinLink.c1 (tR r)) := pre_motion h
  rw [m,pose] at eq
  rw [← Bgc.bgRam_eq]
  refine ⟨m,pg,?_,?_,high,?_,(k _ (by decide) (by decide)).trans spring⟩
  · have pos := (t3_height (bufMapOf r) (tR r)).2
    rw [T.pixel,pos,← T.pixel,BonusHead.tR_pixel r h.page,bgRam_keep r _ (by decide) (by decide)]
  · exact (t3_height _ _).1.trans (k _ (by decide) (by decide)).symm
  · unfold t3
    rw [eq,← show BonusHead.rom = cart from Exec.Play.cart_eq]

theorem Aligned.feet_tiles (h : Aligned q B t) :
    footTileL cart q 2 = leftFoot B t ∧ footTileR cart q 2 = rightFoot B t := by
  obtain ⟨off,_,_,hx,hy,hx',hy',_⟩ := small_adders (prg := cart)
    (codeAt_of_matches _ _ _ (by native_decide)) (codeAt_of_matches _ _ _ (by native_decide))
  have l := probe_tile cart q 15 t h.x h.y h.pg (by rw [hx]; decide)
    (by rw [hy]; decide) (by rw [hy]; exact row_foot _ h.high)
  have r := probe_tile cart q 16 t h.x h.y h.pg (by rw [hx']; decide)
    (by rw [hy']; decide) (by rw [hy']; exact row_foot _ h.high)
  rw [hx,hy,h.map] at l
  rw [hx',hy',h.map] at r
  unfold footTileL footTileR
  rw [off]
  exact ⟨l,r⟩

theorem Aligned.ordinary (h : Aligned q B t) (fs : NormalFeet B t) :
    footCoin cart q 2 = false ∧ footAxeAt cart q 2 = false ∧
      pipeEntryAt cart q 2 = false ∧ springLand cart q 2 = false := by
  obtain ⟨a,b⟩ := h.feet_tiles
  have miss := fs.miss
  unfold footTakes at miss
  have pipe : (rightFoot B t == 17 && leftFoot B t == 16) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    exact fs.noPipe ⟨yes.2,yes.1⟩
  refine ⟨?_,?_,?_,?_⟩
  · simp only [footCoin,a,b,coinTile_eq,miss,Bool.and_false]
  · simp only [footAxeAt,footTile,a,b,beq_eq_false_iff_ne.mpr fs.noAxe,Bool.and_false]
  · simp only [pipeEntryAt,a,b,Bool.and_assoc,pipe,Bool.and_false]
  · simp only [springLand,footTile,a,b,beq_eq_false_iff_ne.mpr fs.noSpring1,
      beq_eq_false_iff_ne.mpr fs.noSpring2,Bool.or_self,Bool.and_false]

theorem Aligned.feet_out (h : Aligned q B t) (fs : NormalFeet B t)
    (free : impeded cart q 2 = false) :
    ∃ u, feet B t = some u ∧ u.pixel = t.pixel ∧ bgcSideRam q 2 0xCE = u.s.y := by
  obtain ⟨a,b⟩ := h.feet_tiles
  have solid : footSolid cart q 2 =
      (footTile cart q 2 != 0 && !climbT (footTile cart q 2) && decide (t.s.vy < 128) &&
       footTile cart q 2 != 0x5F && footTile cart q 2 != 0x60) := by
    have na : footTile cart q 2 ≠ 0xC5 := by rw [footTile,a,b]; exact fs.noAxe
    simp [footSolid,footProbed,h.high,climbable_eq,h.speed,bne_iff_ne.mpr na,h.spring]
  rw [footTile,a,b] at solid
  rw [feet,feetV_rom _ _ _ _ fs.miss fs.noAxe fs.noPipe,← solid]
  have y : bgcSideRam q 2 0xCE = (bif lands cart q 2 then q 0xCE &&& 240 else q 0xCE) := by
    rw [sideRam_CE]; simp [footApply]
  rw [y]
  cases g : footSolid cart q 2 with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact ⟨t,rfl,rfl,by simp [lands,g,h.y]⟩
  | true =>
    have nib : q 0xCE &&& 15 < 5 := by simpa [impeded,g] using free
    rw [ite_eq_left rfl,ite_eq_left (by rw [h.y]; exact nib)]
    exact ⟨_,rfl,rfl,by simp [lands,g,nib,h.y]⟩


open BonusFoot RoomContact Smb.Goal.BonusFaithDP
open Smb.Model.Game.BonusCoinLink (bufMapOf_congr)
open Smb.Routine.BonusBG (collideF)
variable {B : Map} {t : T} {r q : Ram}

private theorem side_keep (free : impeded cart q 2 = false) (i : UInt16)
    (ok : i ≠ 0x1D ∧ i ≠ 0xCE ∧ i ≠ 0x9F ∧ i ≠ 0x433 ∧ i ≠ 0x484 ∧ i ≠ 0x490 ∧ i ≠ 0xEB) :
    bgcSideRam q 2 i = q i := by
  obtain ⟨a,b,c,d,e,f,g⟩ := ok
  unfold bgcSideRam
  rw [show (i == 0xEB) = false by simp [g],Bool.cond_false,
    footApply_hc _ _ (by simp [a]) (by simp [b]) (by simp [c]) (by simp [d]) (by simp [e]) (by simp [f]),
    free,Bool.and_false,Bool.cond_false]

private theorem small_eb (q : Ram) : bgcSideRam q 2 0xEB = 14 := by
  rw [sideRam_EB]
  exact (by native_decide : bbOffset cart 2 = 14)

private theorem at_side {s : Ram} {u : T} (h : Aligned q B t) (room : RoomBuf B) (fs : NormalFeet B t) (scan : ScanMiss B t)
    (fe : feet B t = some u) (x : u.pixel = t.pixel) (y : s 0xCE = u.s.y)
    (map : bufMapOf s = B) (pg : s 0x6D = 0) (eb : s 0xEB = 14) (loc : s 0x86 = q 0x86) :
    noSideCoin cart s = true ∧ noSideClimb cart s = true := by
  have px : (tR s).pixel = u.pixel := by rw [BonusHead.tR_pixel _ pg,x,h.x,loc]
  have hi : s 0xCE < 207 := by
    have height := (feetV_some fs.miss fs.noAxe fs.noPipe fe).2.2
    rw [y]
    exact UInt8.lt_of_le_of_lt height (by rw [h.y]; exact h.high)
  exact quiet_side_scan room scan fe map pg eb px y hi

private theorem side_map (free : impeded cart q 2 = false) :
    bufMapOf (bgcSideRam q 2) = bufMapOf q := by
  apply bufMapOf_congr
  intro i lo hi
  exact side_keep free i (by revert lo hi; bv_decide)

private theorem side_page (free : impeded cart q 2 = false) (p : q 0x6D = 0) :
    bgcSideRam q 2 0x6D = 0 :=
  Eq.trans (side_keep free 0x6D (by decide)) p

theorem Aligned.sides (h : Aligned q B t) (room : RoomBuf B) (fs : NormalFeet B t) (scan : ScanMiss B t)
    (free : impeded cart q 2 = false) :
    noSideCoin cart (bgcSideRam q 2) = true ∧ noSideClimb cart (bgcSideRam q 2) = true := by
  obtain ⟨u,fe,x,y⟩ := h.feet_out fs free
  exact at_side (s := bgcSideRam q 2) h room fs scan fe x y ((side_map free).trans h.map)
    (side_page free h.pg) (small_eb q) (side_keep free 0x86 (by decide))

theorem quiet_narrow_scan (h : Start r) (spring : r 0x70E = 0)
    (room : RoomBuf (bufMapOf r))
    (fs : NormalFeet (bufMapOf r) (t3 (bufMapOf r) (tR r)))
    (scan : ScanMiss (bufMapOf r) (t3 (bufMapOf r) (tR r)))
    (pipe : noSidePipeEntry cart (RoomFire.probes r) = true) : bgcOk r = true := by
  have box : bgcY (bgcPre r) = 2 := by
    rw [bgcY,bgcPre_other r (i := 0x754) (by decide) (by decide),h.small]
    cases bgcPre r 0x714 != 0 <;> rfl
  have a := aligned h spring
  obtain ⟨coin,axe,down,land⟩ := a.ordinary fs
  have hc := h.noHeadCoin
  have hh := h.noBrickHit
  rw [Bgc.bgRam_eq,show BonusHead.rom = cart from Exec.Play.cart_eq] at hc hh
  rw [RoomFire.probes,box] at pipe
  unfold bgcOk
  simp only [box,hc,hh,coin,axe,down,land,Bool.not_false,Bool.true_and,pipe,Bool.and_true]
  apply Bool.or_eq_true_iff.mpr
  right
  cases f : impeded cart (bgcPre r) 2 with
  | true => simp
  | false => exact Bool.and_eq_true_iff.mpr (a.sides room fs scan f)

theorem quiet_narrow (h : Start r) (spring : r 0x70E = 0)
    (room : RoomBuf (bufMapOf r)) (ord : Quiet r)
    (pipe : noSidePipeEntry cart (RoomFire.probes r) = true) : bgcOk r = true :=
  quiet_narrow_scan h spring room ord.toNormalFeet (fun u fe c d side => (ord.scan u fe c d side).1) pipe


end Smb.Level.Room.Call
