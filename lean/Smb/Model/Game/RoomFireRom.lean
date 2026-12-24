import Smb.Model.Game.RoomFire
import Smb.Model.Play.BgcShape

/-! The side-pipe exclusion in bgcOk tests every active probe. In the
small room this suffices even without a first-hit hypothesis. The address
proofs are the adaptations of old BonusL1Side and BonusL1Head in BonusFoot.
The position frame follows SurfaceSide.foot_pixel. -/
namespace Smb.Model.Game.RoomFire
open Smb.Model.Play Smb.Routine Smb.Movement Smb.Goal.BonusFaithDP
open Smb.Model.Game.BonusCoinLink (bufMapOf tR bufMapOf_congr)
open Smb.Sim.Bgc (bgcPre_other sideRam_EB sideRam_CE)
set_option maxRecDepth 12000
set_option maxHeartbeats 350000

private theorem sideKeep {r : Ram} (h : Trigger r) (i : UInt16)
    (ok : i ≠ 0x1D ∧ i ≠ 0xCE ∧ i ≠ 0x9F ∧ i ≠ 0x433 ∧ i ≠ 0x484 ∧ i ≠ 0x490 ∧ i ≠ 0xEB) :
    probes r i = r i := by
  obtain ⟨a,b,c,d,e,f,g⟩ := ok
  have off : impeded cart (bgcPre r) 2 = false := by
    have lt := (Bool.and_eq_true_iff.mp (h.landed)).2
    simp [impeded,UInt8.not_le.mpr (of_decide_eq_true lt)]
  unfold probes bgcSideRam
  rw [h.box,show (i == 0xEB) = false by simp [g],Bool.cond_false,
    footApply_hc _ _ (by simp [a]) (by simp [b]) (by simp [c]) (by simp [d]) (by simp [e]) (by simp [f]),
    off,Bool.and_false,Bool.cond_false,bgcPre_other _ a f]

private theorem sideMap {r : Ram} (h : Trigger r) : bufMapOf (probes r) = bufMapOf r := by
  apply bufMapOf_congr
  intro i lo hi
  exact sideKeep h i (by revert lo hi; bv_decide)

private theorem loc {s : Ram} (room : RoomBuf (bufMapOf s))
    (pg : s 0x6D = 0) (eb : s 0xEB = 14) (high : s 0xCE < 207)
    (hit : noSidePipeEntry cart s = false) :
    195 ≤ (tR s).pixel ∧ (tR s).pixel ≤ 221 ∧ rowN (s 0xCE) 24 / 16 = 10 := by
  obtain ⟨_,_,lo,i,mem,tile⟩ := contact hit
  obtain ⟨a,b,c,d,_⟩ := BonusFoot.side_tileAt (prg := cart)
    (codeAt_of_matches _ _ _ (by native_decide)) (codeAt_of_matches _ _ _ (by native_decide)) s pg eb lo high
  have atProbe (x : Nat) (hx : x = 2 ∨ x = 13) (h : tileAt (bufMapOf s) (tR s) x 24 = 108 ∨
      tileAt (bufMapOf s) (tR s) x 24 = 31) :
      195 ≤ (tR s).pixel ∧ (tR s).pixel ≤ 221 ∧ rowN (s 0xCE) 24 / 16 = 10 := by
    obtain ⟨col,row⟩ := Goal.BonusDP.tileAt_1F _ _ _ (room.of1F _ _ _ (h.resolve_left (room.no6C _ _ _)))
    exact ⟨by omega,by omega,row⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · rw [a] at tile; exact atProbe 2 (Or.inl rfl) tile
  · rw [b] at tile; exact atProbe 2 (Or.inl rfl) tile
  · rw [c] at tile; exact atProbe 13 (Or.inr rfl) tile
  · rw [d] at tile; exact atProbe 13 (Or.inr rfl) tile

private theorem rowBounds (y : UInt8) (nib : y &&& 15 < 5) (row : rowN (y &&& 240) 24 / 16 = 10) :
    176 ≤ y ∧ y ≤ 180 := by
  have all : ∀ i : Fin 256, let v := i.val.toUInt8
                           v &&& 15 < 5 → rowN (v &&& 240) 24 / 16 = 10 → 176 ≤ v ∧ v ≤ 180 := by native_decide
  have e := all ⟨y.toNat,y.toNat_lt⟩
  simpa using e (by simpa using nib) (by simpa using row)

private theorem nibble (y : UInt8) (lo : 176 ≤ y) (hi : y ≤ 180) (nib : 4 ≤ y &&& 15) : y = 180 := by
  revert lo hi nib; bv_decide

private theorem mask (v : UInt8) : v &&& 240 ≤ v := by bv_decide

private theorem upward {q : Ram} (room : RoomBuf (bufMapOf q)) (pg : q 0x6D = 0)
    (l : 195 ≤ (tR q).pixel) (r : (tR q).pixel ≤ 221) (lo : 176 ≤ q 0xCE) (hi : q 0xCE ≤ 180)
    (speed : headSpeed cart q 2 < 128) (up : ¬ q 0x9F < 128) :
    q 0xCE = 180 ∧ 200 ≤ (tR q).pixel := by
  have bump : headBumps cart q 2 = true := by
    cases e : headBumps cart q 2
    · simp [headSpeed,e,up] at speed
    · rfl
  unfold headBumps headBlocked at bump
  simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at bump
  have nib := bump.1.2
  have ne := bump.1.1.1.1.2
  have tile := (BonusFoot.headTile_tileAt (prg := cart)
    (codeAt_of_matches _ _ _ (by native_decide)) (codeAt_of_matches _ _ _ (by native_decide)) q pg
    (UInt8.le_trans (by decide) lo) (UInt8.lt_of_le_of_lt hi (by decide))).1
  rw [tile] at ne
  refine ⟨?_,?_⟩
  · exact nibble _ lo hi nib
  · exact ((headTile room l r lo hi).resolve_left (fun a => ne a.1)).2

attribute [local irreducible] probes cart bgcPre bufMapOf

private theorem probe_y {r : Ram} (h : Trigger r) : probes r 0xCE = r 0xCE &&& 240 := by
  unfold probes
  rw [h.box,sideRam_CE]
  change (bif lands cart (bgcPre r) 2 then bgcPre r 0xCE &&& 240 else bgcPre r 0xCE) = _
  rw [h.landed,Bool.cond_true,bgcPre_other _ (by decide) (by decide)]

private theorem probe_eb {r : Ram} (h : Trigger r) : probes r 0xEB = 14 := by
  unfold probes
  rw [sideRam_EB,h.box]
  exact (by native_decide : bbOffset cart 2 = 14)

private theorem location {r : Ram} (room : RoomBuf (bufMapOf r)) (h : Trigger r) :
    195 ≤ (tR r).pixel ∧ (tR r).pixel ≤ 221 ∧ 176 ≤ r 0xCE ∧ r 0xCE ≤ 180 := by
  have land := h.landed
  have y := probe_y h
  have eb := probe_eb h
  have pg := (sideKeep h 0x6D (by decide)).trans h.page
  have px : (tR (probes r)).pixel = (tR r).pixel := by
    rw [BonusHead.tR_pixel _ pg,BonusHead.tR_pixel _ h.page,sideKeep h 0x86 (by decide)]
  have go := h.go
  simp only [bgcGo,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at go
  have high : probes r 0xCE < 207 := by
    rw [y]
    exact UInt8.lt_of_le_of_lt (mask _) go.2
  obtain ⟨l,u,row⟩ := loc (s := probes r) (by rw [sideMap h]; exact room) pg eb high h.touch
  rw [px] at l u
  rw [y] at row
  simp only [lands,footSolid,Bool.and_eq_true,decide_eq_true_eq] at land
  have nib := land.2
  rw [bgcPre_other r (by decide) (by decide)] at nib
  obtain ⟨lo,hi⟩ := rowBounds _ nib row
  exact ⟨l,u,lo,hi⟩

theorem mouth_of_trigger {r : Ram} (room : RoomBuf (bufMapOf r)) (h : Trigger r) :
    Mouth (tR r) := by
  obtain ⟨l,u,lo,hi⟩ := location room h
  have go := h.go
  simp only [bgcGo,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at go
  have face := (contact h.touch).2.1
  rw [sideKeep h 0x33 (by decide)] at face
  refine ⟨go.1.2,face,l,u,lo,hi,?_⟩
  by_cases v : r 0x9F < 128
  · exact Or.inl v
  have pos : (tR (bgcPre r)).pixel = (tR r).pixel := by
    rw [BonusHead.tR_pixel _ ((bgcPre_other r (i := 0x6D) (by decide) (by decide)).trans h.page),BonusHead.tR_pixel _ h.page,
      bgcPre_other r (by decide) (by decide)]
  have map : bufMapOf (bgcPre r) = bufMapOf r := by
    apply bufMapOf_congr
    intro i a b
    exact bgcPre_other r (by revert a b; bv_decide) (by revert a b; bv_decide)
  have land := h.landed
  simp only [lands,footSolid,Bool.and_eq_true,decide_eq_true_eq] at land
  have speed : headSpeed cart (bgcPre r) 2 < 128 := land.1.1.1.1.1.2
  have k := upward (q := bgcPre r) (by rw [map]; exact room) ((bgcPre_other r (i := 0x6D) (by decide) (by decide)).trans h.page)
    (by rw [pos]; exact l) (by rw [pos]; exact u) (by rw [bgcPre_other r (by decide) (by decide)]; exact lo)
    (by rw [bgcPre_other r (by decide) (by decide)]; exact hi) speed
    (by rw [bgcPre_other r (by decide) (by decide)]; exact v)
  rw [pos,bgcPre_other r (by decide) (by decide)] at k
  exact Or.inr k

/-- In 1-1 the exclusion failure really is the selected pipe. For a
different map, an earlier probe could select an unrelated metatile. -/
theorem selected_of_trigger {r : Ram} (room : RoomBuf (bufMapOf r)) (h : Trigger r) :
    Selected (probes r) := by
  obtain ⟨l,u,lo,hi⟩ := location room h
  have pg := (sideKeep h 0x6D (by decide)).trans h.page
  have px : (tR (probes r)).pixel = (tR r).pixel := by
    rw [BonusHead.tR_pixel _ pg,BonusHead.tR_pixel _ h.page,sideKeep h 0x86 (by decide)]
  have y : probes r 0xCE = 176 := by
    rw [probe_y h]
    generalize r 0xCE = v at lo hi ⊢
    revert lo hi; bv_decide
  have sm : RoomBuf (bufMapOf (probes r)) := by rw [sideMap h]; exact room
  rw [←px] at l u
  obtain ⟨d,scan⟩ := mouth_scan sm l u y
  obtain ⟨miss,hit⟩ := BonusFoot.scan_model (prg := cart)
    (codeAt_of_matches _ _ _ (by native_decide)) (codeAt_of_matches _ _ _ (by native_decide))
    (probes r) pg (probe_eb h) (by rw [y]; decide)
  have nz : sideHitProbe cart (probes r) ≠ 0 := by
    intro e
    rw [miss e] at scan
    cases scan
  have eq := (hit nz).1.symm.trans scan
  have tile := congrArg Prod.fst (Option.some.inj eq)
  obtain ⟨st,f,_⟩ := contact h.touch
  refine ⟨nz,?_⟩
  change sideTile cart (probes r) (sideHitProbe cart (probes r)) = 31 at tile
  simp [pipeEntry,tile,st,f]

theorem bgc_fire {call : Ram} (room : RoomBuf (bufMapOf call)) (hit : Trigger call) (d : Bool) :
    (BonusBG.collideF (bufMapOf call) d (tR call)).evt = 1 :=
  collide room (mouth_of_trigger room hit) rfl d

private theorem unphase (t : T) (a : UInt8) (h : Mouth (BonusFrame.withA t a)) : Mouth t :=
  ⟨h.page,h.face,h.left,h.right,h.low,h.high,h.speed⟩

private theorem phaseEvt (B : Map) (t : T) (a : UInt8) (d : Bool)
    (e : (BonusBG.collideF B d (BonusFrame.withA t a)).evt = 1) :
    (BonusBG.collideF B d t).evt = 1 := by
  rw [BonusFrame.collideF_withA] at e
  exact e

attribute [local irreducible] BonusBG.collideF BonusBufSub.preT BonusFrame.withA

theorem witness {start call : Ram} (x : In) (room : RoomBuf (bufMapOf start))
    (motion : tR call = BonusFrame.withA (BonusBufSub.preT x (tR start)) (tR start).s.prevA)
    (map : bufMapOf call = bufMapOf start) (hit : Trigger call) :
    RoomStep (bufMapOf start) x (tR start) ∧ (BonusBG.tStepF (bufMapOf start) x (tR start)).evt = 1 := by
  have cr : RoomBuf (bufMapOf call) := by rw [map]; exact room
  have h := mouth_of_trigger cr hit
  rw [motion] at h
  have e := bgc_fire cr hit x.down
  rw [motion,map] at e
  refine ⟨roomStep room (unphase _ _ h),?_⟩
  unfold BonusBG.tStepF
  exact phaseEvt _ _ _ _ e

#print axioms selected_of_trigger
#print axioms bgc_fire
#print axioms witness
end Smb.Model.Game.RoomFire
