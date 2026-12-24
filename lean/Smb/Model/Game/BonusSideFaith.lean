import Smb.Model.Game.BonusSideCoins
import Smb.Routine.RunThrough
import Smb.Bound.BonusFaithDPBounds

namespace Smb.Model.Game.BonusFoot
open Smb Smb.Sim Smb.Sim.Bgc Smb.Model.Play Smb.Movement Smb.Model.Game.BonusCoinLink Smb.Model.Game.BonusHead
open Smb.Routine (headCoin headHit)

/-- A first visit already reached by the plain interpreter is stable under extra fuel.
Adapted from old Routine/FrameSteps.runTo_more. -/
private theorem more (B : UInt16) : ∀ (n k : Nat) (s : Plain), ((CPU.runTo B n).run s).2.regs.pc = B →
    ((CPU.runTo B (n+k)).run s).2 = ((CPU.runTo B n).run s).2 := by
  intro n
  induction n with
  | zero => intro k s h; exact Slice.runTo_at B _ _ h
  | succ n ih =>
    intro k s h
    by_cases hs : s.regs.pc = B
    · rw [Slice.runTo_at B _ s hs,Slice.runTo_at B _ s hs]
    · rw [Abs.runTo_succ B n s hs] at h
      rw [show n+1+k = (n+k)+1 by omega, Abs.runTo_succ B (n+k) s hs, Abs.runTo_succ B n s hs]
      exact ih k _ h

private theorem buffer_keep {i : UInt16} (lo : 0x500 ≤ i) (hi : i ≤ 0x69F) : bgcW.contains i = false := by
  revert lo hi; simp only [bgcW,List.contains_cons,List.contains_nil]; bv_decide

private def Kept (r : Ram) (i : UInt16) (v : Plain) : Prop := v.ram i = r i

private theorem covered_same (r : Ram) (small : r 0x754 = 1) (ok : Exec.Play.bgcOk r = true)
    (extra : Nat) (i : UInt16) (lo : 0x500 ≤ i) (hi : i ≤ 0x69F) : Kept r i (run r 0 0 0 0x24 0 (1210+extra)) := by
  let s : Plain := ⟨⟨0xB15A,0,0,0,0xF7,0x24⟩,r,BonusHead.rom,0,false⟩
  have image : Abs.Code Slice.rom s := by
    intro addr _
    change BonusHead.rom (addr &&& 0x7FFF) = Slice.rom addr
    rw [show BonusHead.rom = cart from Exec.Play.cart_eq]
    unfold cart Slice.rom Abs.romOf
    rw [show (addr &&& 0x7FFF) &&& 0x7FFF = addr &&& 0x7FFF by bv_decide]
  rw [Exec.Play.bgcOk_eq] at ok
  obtain ⟨a,x,y,p,c,R,eq,_,frame⟩ := bgc_plain s image rfl rfl (by change ((0x24 : UInt8) &&& 4 == 0) = false; decide) ok
    (show r 0x754 ≤ 1 by rw [small]; decide)
  have stable := more 0xB15D 1210 extra s (by rw [eq])
  change ((CPU.runTo 0xB15D (1210+extra)).run s).2.ram i = _
  rw [stable,eq]
  exact (frame i (mcell_out (mcell_bb lo hi))).trans (bgcApply_keep r (buffer_keep lo hi))

private theorem incompatible {r : Ram} {m c v} (coin : coinT (r c) = true)
    (frame : Kept r c v) (ret : CallResult r m c v) : False := by
  have cleared := ret.2.2.2.2.1
  rw [← frame,cleared] at coin; contradiction

private theorem off {r v} (h : Start r) (spring : r 0x70E = 0)
    (speed : (t3 (bufMapOf r) (tR r)).s.v ≠ 128) (pick : predictAt r = some v) :
    Exec.Play.bgcOk r = false := by
  cases ok : Exec.Play.bgcOk r with
  | false => rfl
  | true =>
    obtain ⟨coin,lo,hi⟩ := selected_coin (selected pick)
    have out := cartridge r h spring speed pick 0 0 0 0x24 0 (by decide)
    have frame := covered_same r h.small ok 790 v.cell lo hi
    rw [show 1210 + 790 = 2000 by decide] at frame
    exact (incompatible coin frame out).elim

private theorem tests {r v} (h : Start r) (spring : r 0x70E = 0) (speed : r 0x57 ≠ 128)
    (pk : predictAt r = some v) : pickupTest r = true := by
  have hc := h.noHeadCoin
  have hit := h.noBrickHit
  rw [Bgc.bgRam_eq] at hc hit
  change Exec.Routine.headCoin Exec.Play.cart (Exec.Play.bgcPre r) 2 = false at hc
  change Exec.Routine.headHit Exec.Play.cart (Exec.Play.bgcPre r) 2 = false at hit
  simp [pickupTest,h.enabled,h.engine,h.dry,h.small,h.crouch,h.page,h.ypage,h.high,h.area,h.player,spring,speed,hc,hit,pk]

theorem t3_speed (B : Map) (t : T) : (t3 B t).s.v = t.s.v := by
  unfold t3 headCheck; dsimp only
  repeat' split
  all_goals unfold cColl c1; split <;> rfl

private theorem apply_result (r : Ram) (v : Pickup) (fuel : Nat)
    (h : CallResult r v.motion v.cell (run r 0 0 0 0x24 0 fuel)) :
    Result r v.motion v.cell (applyHead r fuel) := h.2.2.2

def ModelOutcome (r : Ram) (v : Pickup) (out : Ram) : Prop :=
  tR out = v.motion ∧ out v.cell = 0 ∧
    (∀ i, 0x500 ≤ i → i ≤ 0x69F → i ≠ v.cell → out i = r i) ∧
    CoinMono (bufMapOf out) (bufMapOf r) ∧ CoinGone (bufMapOf r) (tR r) (bufMapOf out)

private theorem transport {b r out v} (br : AgreeM b r) (H : Start b)
    (pk' : predictAt b = some v) (result : Result b v.motion v.cell out) : ModelOutcome r v out := by
  obtain ⟨mapEq,posEq⟩ := projections_agree br
  have cp := coin_posts H pk' result
  unfold ModelOutcome; rw [←mapEq,←posEq]
  exact ⟨result.1,result.2.1,fun i lo hi ne => (result.2.2 _ lo hi ne).trans (br i (mcell_bb lo hi)),cp⟩

private theorem choose (G : Fns0) (r : Ram) (skip : Exec.Play.bgcOk r = false) (test : pickupTest (modelInput r) = true) :
    (withPickups G).full.bgc r = applyHead (modelInput r) 2000 := by
  simp only [Fns0.full,skip,Bool.false_eq_true,ite_false,withPickups,test,ite_true]

private theorem dispatch (G : Fns0) {a r v} (agree : AgreeM a r) (h : Start a)
    (spring : a 0x70E = 0) (speed : a 0x57 ≠ 128) (pk : predictAt a = some v) :
    (withPickups G).full.bgc r = applyHead (modelInput r) 2000 := by
  let b := modelInput r
  have br := input_agree r
  have ba : AgreeM b a := fun i hi => (br i hi).trans (agree i hi).symm
  have H : Start b := start_agree ba h (by change (0 : UInt8) ≤ 0xE0; decide)
  have sp : b 0x70E = 0 := (ba _ (by decide)).trans spring
  have sv : b 0x57 ≠ 128 := by rw [ba _ (by decide)]; exact speed
  have pk' : predictAt b = some v := (predict_agree ba).trans pk
  have hv : (t3 (bufMapOf b) (tR b)).s.v ≠ 128 := by rw [t3_speed]; exact sv
  have hvA : (t3 (bufMapOf a) (tR a)).s.v ≠ 128 := by rw [t3_speed]; exact speed
  have transOk : Exec.Play.bgcOk r = Exec.Play.bgcOk a := by
    rw [Exec.Play.bgcOk_eq]; exact (bgcOk_agree agree (by rw [h.small]; decide)).symm
  have skip := transOk.trans (off h spring hvA pk)
  have test := tests H sp sv pk'
  exact choose G r skip test

private theorem at_fuel {b r v} (agree : AgreeM b r) (h : Start b) (pk : predictAt b = some v) (n : Nat)
    (ret : CallResult b v.motion v.cell (run b 0 0 0 0x24 0 n)) :
    ModelOutcome r v (applyHead b n) :=
  transport agree h pk (apply_result b v n ret)

theorem model_outcome (G : Fns0) {a r v} (agree : AgreeM a r) (h : Start a)
    (spring : a 0x70E = 0) (speed : a 0x57 ≠ 128) (pk : predictAt a = some v) :
    ModelOutcome r v ((withPickups G).full.bgc r) := by
  rw [dispatch G agree h spring speed pk]
  let b := modelInput r
  have br := input_agree r
  have ba : AgreeM b a := fun i hi => (br i hi).trans (agree i hi).symm
  have H : Start b := start_agree ba h (by change (0 : UInt8) ≤ 0xE0; decide)
  have sp : b 0x70E = 0 := (ba _ (by decide)).trans spring
  have hv : (t3 (bufMapOf b) (tR b)).s.v ≠ 128 := by
    rw [t3_speed]; change b 0x57 ≠ 128; rw [ba _ (by decide)]; exact speed
  have pk' : predictAt b = some v := (predict_agree ba).trans pk
  exact at_fuel br H pk' 2000 (cartridge b H sp hv pk' 0 0 0 0x24 0 (by decide))

end Smb.Model.Game.BonusFoot
