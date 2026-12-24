import Smb.Level.Room.WalkKeepSide
import Smb.Level.Room.WalkScan
import Smb.Level.Room.WalkMove
import Smb.Bound.RoomPathsCoins

/-!
# The bonus room: the call of `PlayerBGCollision` on the cartridge

`call`: from `$B15A` to its return at `$B15D`, for every register state, in the bonus room (`Site`). Small Mario ends as the faithful
collision `collideF` on the live block buffer says, a coin goes only where it says, and the cells `callerCells`, `$0E` among them, are
kept. This is for a call in which `collideF` enters no side pipe. The other calls need no theorem: the bound counts them as arrivals.

The parts are the theorems of `RoomContact`, `BonusHead` and `RoomFire`. New here is only that the kept cells do not depend on the registers.
-/
namespace Smb.Level.Room
open Smb Smb.Plan Smb.Sim Smb.Sim.Bgc Smb.Model.Play Smb.Model.Game Smb.Movement
open Smb.Routine Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin Smb.Routine.BonusCoinPath
open Smb.Routine.BonusBG
open Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Model.Game.BonusCoinLink (bufMapOf tR projections_agree)
open Smb.Model.Game.BonusFrame (Collision)
open Smb.Goal.BonusFaithDP
open BonusFoot RoomContact
open Call
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- What the call needs: Mario is small, in normal control and on the screen's page, the buffer is the room's, and his head is not at a
brick that it could bump. -/
structure Site (r : Ram) : Prop where
  ready : Ready r
  spring : r 0x70E = 0
  speed : r 0x57 ≠ 128
  room : RoomBuf (bufMapOf r)
  clear : ClearHead (bufMapOf r) (tR r)

/-- How it returns. -/
structure Returned (r : Ram) (down : Bool) (v : Plain) : Prop where
  pc : v.regs.pc = 0xB15D
  bad : v.bad = false
  sp : v.regs.s = 0xF7
  coll : Collision r v.ram down
  /-- Only coins are gone from the block buffer. -/
  sub : BonusMapKeep.CoinSub (bufMapOf v.ram) (bufMapOf r)
  kept : CallerCopy r v.ram

variable {P r : Ram}

private theorem more (B : UInt16) (n k : Nat) (s : Plain) (h : ((CPU.runTo B n).run s).2.regs.pc = B) :
    ((CPU.runTo B (n+k)).run s).2 = ((CPU.runTo B n).run s).2 := by
  induction n generalizing s with
  | zero => exact Slice.runTo_at B _ _ h
  | succ n ih =>
    by_cases hs : s.regs.pc = B
    · rw [Slice.runTo_at B _ s hs, Slice.runTo_at B _ s hs]
    · rw [Abs.runTo_succ B n s hs] at h
      rw [show n+1+k = (n+k)+1 by omega, Abs.runTo_succ B (n+k) s hs, Abs.runTo_succ B n s hs]
      exact ih _ h

/-! ## The cells that are kept -/

/-- The program is the cartridge's. -/
def Cartridge (P : UInt16 → UInt8) : Prop := ∀ a : UInt16, 0x8000 ≤ a → P (a &&& 0x7FFF) = Slice.rom a

private theorem high (a : UInt16) : 0x8000 ≤ (a &&& 0x7FFF) ||| 0x8000 := by bv_decide
private theorem masked (a : UInt16) : ((a &&& 0x7FFF) ||| 0x8000) &&& 0x7FFF = a &&& 0x7FFF := by bv_decide
private theorem rom_rows : ∀ i : Fin 65536, Slice.rom ((i.val.toUInt16 &&& 0x7FFF) ||| 0x8000) = BonusHead.rom (i.val.toUInt16 &&& 0x7FFF) := by
  native_decide
private theorem rom_same (a : UInt16) : Slice.rom ((a &&& 0x7FFF) ||| 0x8000) = BonusHead.rom (a &&& 0x7FFF) := by
  simpa using rom_rows ⟨a.toNat, a.toNat_lt⟩

theorem Cartridge.image {P : UInt16 → UInt8} (h : Cartridge P) : PrgEq P BonusHead.rom := fun a =>
  ((congrArg P (masked a)).symm.trans (h _ (high a))).trans (rom_same a)

theorem plain_copy (code : Cartridge P) (small : r 0x754 = 1) (ok : bgcOk r = true) (a x y p : UInt8) (cyc : UInt64)
    (irq : (p &&& 4 == 0) = false) : CallerCopy r (BonusHead.run r a x y p cyc 2000 P).ram := by
  let s : Plain := ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
  obtain ⟨a',x',y',p',c',R,eq,_,frame⟩ := bgc_plain s (fun a h => code a h) rfl rfl irq ok (show r 0x754 ≤ 1 by rw [small]; decide)
  have e : BonusHead.run r a x y p cyc 2000 P = _ := (more 0xB15D 1210 790 s (by rw [eq])).trans eq
  rw [e]
  have ck : callerCells.all (fun i => !bgcOut i && !bgcW.contains i) = true := by native_decide
  intro i hi
  have k := List.all_eq_true.mp ck i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
  exact (frame i k.1).trans (bgcApply_keep _ k.2)

private theorem prediction_frame (image : PrgEq P BonusHead.rom) (h : Start r) {t : T} {v : Pickup}
    (high : t.s.y < 207) (speed : t.s.v ≠ 128) (spring : r 0x70E = 0)
    (pick : predict (bufMapOf r) t = some v) : AfterHead P r t 1810 := by
  unfold predict at pick
  split at pick
  · next yes =>
      cases pick
      intro u hu a b
      exact fun m => reach_mono (by decide : 770 ≤ 1810) (foot_caller image h t yes high u hu a b) m
  · next no =>
      dsimp only at pick
      split at pick
      · contradiction
      · next ordinary =>
          split at pick
          · contradiction
          · next u feetEq =>
              split at pick
              · contradiction
              · next geom =>
                  split at pick
                  · contradiction
                  · next c d scan =>
                      split at pick
                      · next coin =>
                          cases pick
                          have fs : NormalFeet (bufMapOf r) t := ⟨Bool.eq_false_iff.mpr no,
                            fun e => ordinary (.inl e),fun e => ordinary (.inr (.inl e)),
                            fun e => ordinary (.inr (.inr (.inl e))),fun e => ordinary (.inr (.inr (.inr e)))⟩
                          have pg := Classical.not_not.mp (fun ne => geom (.inl ne))
                          have hh : u.s.y < 207 := UInt8.not_le.mp (fun hh => geom (.inr hh))
                          have tail := side_caller image h fs spring speed high feetEq pg hh scan coin
                          intro a ha vr ram m
                          exact reach_mono (by decide) (tail a ha vr ram) m
                      · contradiction

theorem pickup_copy (image : PrgEq P BonusHead.rom) (h : Start r) (spring : r 0x70E = 0) (speed : r 0x57 ≠ 128) {v : Pickup}
    (pk : predictAt r = some v) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    CallerCopy r (BonusHead.run r a x y p cyc 2000 P).ram := by
  let R := pushB r
  have agree : AgreeM R r := pushB_agree r
  have H : Start R := start_agree agree h h.vram
  have pick : predictAt R = some v := (predict_agree agree).trans pk
  have sp : R 0x70E = 0 := spring
  have vel : (t3 (bufMapOf R) (tR R)).s.v ≠ 128 := by rw [t3_speed]; exact speed
  have hi : (t3 (bufMapOf R) (tR R)).s.y < 207 := by rw [(t3_height _ _).1]; exact H.high
  exact caller_return image (miss_body image H (prediction_frame image H hi vel sp pick)) a x y p cyc irq

private theorem addr_image (image : PrgEq P BonusHead.rom) (q : Ram) (x k : UInt8) :
    bbAddr P q x k = bbAddr BonusHead.rom q x k := by
  simp only [bbAddr,bbLo,bbRow,bbColumn,bbXSum,bbXAdd_prg image,bbYAdd_prg image]

private theorem head_erased (image : PrgEq P BonusHead.rom) (h : HeadRoom r) :
    erAddr (headCoinRam 0xF5 r P) = headCell r := by
  have table : P 0x5F8B = 0x10 ∧ P 0x5F8C = 0x61 ∧ P 0x5F8D = 0x88 ∧ P 0x5F8E = 0xC4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact rom_byte image _ (by decide) (by native_decide)
  obtain ⟨_,two,six,seven⟩ := headPart_coin (bgY r) 0xF5 (bgRam r) P table ((headCoin_prg image _ _).trans (hit r h))
  unfold erAddr headCoinRam
  rw [two,six,seven]
  change bbAddr P (bgRam r) 0 (bbOffset P (bgY r)) = _
  rw [addr_image image, bbOffset_prg image, BonusHead.size h,
    address _ (by rw [Bgc.bgRam_eq,bgcPre_other _ (by decide) (by decide)]; exact h.page)]
  simp [headCell,Bgc.bgRam_eq,bgcPre]

private theorem head_body (image : PrgEq P BonusHead.rom) (h : HeadRoom r) : CallerBody P r 750 := by
  intro a x y p cyc irq
  have go : bgcGo r = true := by simp [bgcGo,bgcEnter,h.enabled,h.engine,h.ypage,h.high]
  have buf : Smb.Routine.BonusHandleCoin.inBuf (erAddr (headCoinRam 0xF5 r P)) = true := by
    rw [head_erased image h]; exact headCell_range r h
  have reach : Reach 0xB15D 750 ⟨⟨0xDC64,a,x,y,0xF5,p⟩,r,P,cyc,false⟩ (HcPost 0xF5 (headCoinRam 0xF5 r P) P) := by
    apply bgHeadCoin
    · intro z hz eq; subst z; revert hz; decide
    all_goals first
      | exact pickup_code image
      | exact h.vram
      | exact h.player
      | exact (headCoin_prg image _ _).trans (hit r h)
      | exact irq
      | exact (by rw [Bgc.bgPre_pc_eq,go]; rfl)
      | exact buf
      | decide
  apply reach.imp
  intro u post
  have saved := coin_caller_kept (engine := false) buf post
  refine ⟨post.1,post.2.1,?_,(caller_headPart r _).trans (caller_coin buf post)⟩
  intro i hi
  rw [saved i hi,headCoinRam,head_caller_kept (bgY r) (bgRam r) P i hi]
  apply BonusFoot.bgRam_keep <;> revert hi <;> simp only [callerByte] <;> bv_decide

theorem head_copy (image : PrgEq P BonusHead.rom) (h : HeadRoom r) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    CallerCopy r (BonusHead.run r a x y p cyc 760 P).ram := by
  have pushed : HeadRoom (pushB r) := by
    obtain ⟨m,t⟩ := projections_agree (pushB_agree r)
    exact ⟨h.enabled,h.engine,h.dry,h.small,h.crouch,h.page,h.ypage,h.low,h.high,h.vram,h.player,by rw [m,t]; exact h.coin⟩
  exact caller_return image (head_body image pushed) a x y p cyc irq

/-! ## The call -/

/-- **`PlayerBGCollision` in the bonus room**, called from `$B15A`. -/
theorem call (code : Cartridge P) (h : Site r) {down : Bool}
    (fire : (collideF (bufMapOf r) down (tR r)).evt ≠ 1) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    Returned r down (BonusHead.run r a x y p cyc 2000 P) := by
  have image := code.image
  have go : bgcGo r = true := by simp [bgcGo,bgcEnter,h.ready.enabled,h.ready.engine,h.ready.ypage,h.ready.high]
  rcases h.ready.contact h.speed h.clear with ⟨start,speed⟩ | head
  · obtain ⟨pc,bad,sp,eff⟩ := RoomContact.returned_supported image start h.spring speed (room_supported h.room _) fire a x y p cyc irq
    refine ⟨pc,bad,sp,eff.collision start h.room,Bound.RoomPaths.coinSub_effect eff,?_⟩
    rcases classify start h.room fire with quiet | ⟨v,pick⟩
    · have pipe := no_pipe h.room h.ready.page h.ready.small h.spring fire go
      exact plain_copy code h.ready.small (quiet_narrow start h.spring h.room quiet pipe) a x y p cyc irq
    · exact pickup_copy image start h.spring speed pick a x y p cyc irq
  · obtain ⟨pc,sp,bad,cells⟩ := BonusHead.cartridge_image image r head a x y p cyc irq
    have e : BonusHead.run r a x y p cyc 2000 P = BonusHead.run r a x y p cyc 760 P :=
      more 0xB15D 760 1240 ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩ pc
    rw [e]
    refine ⟨pc,bad,sp,?_,Bound.RoomPaths.coinSub_head head cells,head_copy image head a x y p cyc irq⟩
    obtain ⟨motion,mono,gone⟩ := Bound.BonusRoomLink.head_successor noFns (show AgreeM r r from fun _ _ => rfl) head down
    have model := (BonusHead.faithful noFns r head).1
    have map : bufMapOf (BonusHead.run r a x y p cyc 760 P).ram = bufMapOf ((BonusHead.withHead noFns).full.bgc r) := by
      apply BonusCoinLink.bufMapOf_congr
      intro i lo hi
      have buf : Smb.Routine.BonusHandleCoin.inBuf i = true := by unfold Smb.Routine.BonusHandleCoin.inBuf; rw [decide_eq_true lo,decide_eq_true hi]; rfl
      rw [cells.2 i buf,model.2 i buf]
    exact ⟨(cells.1.trans model.1.symm).trans motion,map ▸ mono,map ▸ gone⟩

#print axioms call
end Smb.Level.Room
