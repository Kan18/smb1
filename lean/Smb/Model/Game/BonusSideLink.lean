import Smb.Model.Game.BonusSideCall
import Smb.Model.Game.BonusHeadFaith

namespace Smb.Model.Game.BonusFoot
open Smb Smb.Sim Smb.Sim.Bgc Smb.Model.Play Smb.Movement Smb.Model.Game.BonusCoinLink
open Smb.Model.Game.BonusHead Smb.Routine.BonusGiveCoin Smb.Routine.FlagTally

/-- A pickup description computed before collision. The state is the motion
after the head for a foot coin, after landing or passing the feet for a side coin. -/
structure Pickup where
  motion : T
  cell : UInt16
  deriving DecidableEq, Inhabited

def predict (B : Map) (t : T) : Option Pickup :=
  if footTakes B t then some ⟨t,footCell t B⟩
  else
    let l := leftFoot B t
    let r := rightFoot B t
    let support := bif l == 0 then r else l
    if support = 0xC5 ∨ support = 0x67 ∨ support = 0x68 ∨ (l = 0x10 ∧ r = 0x11) then none
    else match feet B t with
      | none => none
      | some u =>
        if u.pos >>> 16 ≠ 0 ∨ u.s.y ≥ 207 then none
        else match side B u with
          | none => none
          | some (c,_) => if coinT c then some ⟨u,sideCell u B⟩ else none

def predictAt (r : Ram) := predict (bufMapOf r) (t3 (bufMapOf r) (tR r))

private theorem prediction_tail {P : Ram} (image : PrgEq P BonusHead.rom) {r : Ram} (h : Start r) {t : T} {v : Pickup}
    (high : t.s.y < 207) (speed : t.s.v ≠ 128) (spring : r 0x70E = 0)
    (pick : predict (bufMapOf r) t = some v) : Tail P r t v.motion v.cell 1810 := by
  unfold predict at pick
  split at pick
  · next yes =>
      cases pick
      intro u hu a b
      exact fun m => reach_mono (by decide : 770 ≤ 1810) (foot_tail image h t yes high u hu a b) m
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
                          have tail := side_tail image h fs spring speed high feetEq pg hh scan coin
                          intro a ha vr ram m
                          exact reach_mono (by decide) (tail a ha vr ram) m
                      · contradiction

private theorem size_after {r : Ram} (small : r 0x754 = 1) : bgcY (bgcPre r) = 2 := by
  unfold bgcY; rw [bgcPre_other r (i := 0x754) (by decide) (by decide),small]
  simp only [show ((1 : UInt8) != 0) = true by decide, Bool.or_true, Bool.cond_true]

theorem start_agree {a b : Ram} (e : AgreeM a b) (h : Start b) (vr : a 0x300 ≤ 0xE0) : Start a := by
  have size : a 0x754 = 1 := (e _ (by decide)).trans h.small
  have high : a 0xCE < 207 := by rw [e _ (by decide)]; exact h.high
  have pa := bgcPre_agree e
  have ce : bgcPre a 0xCE < 207 := by rw [bgcPre_other _ (by decide) (by decide)]; exact high
  have sz : bgcPre a 0x754 ≤ 1 := by rw [bgcPre_other _ (by decide) (by decide),size]; decide
  have h1 := headCoin_agree pa ce sz
  have h2 := headHit_agree pa ce sz
  rw [size_after size,size_after h.small] at h1 h2
  refine ⟨(e _ (by decide)).trans h.enabled,(e _ (by decide)).trans h.engine,(e _ (by decide)).trans h.dry,
    size,(e _ (by decide)).trans h.crouch,(e _ (by decide)).trans h.page,(e _ (by decide)).trans h.ypage,
    high,by rw [e _ (by decide)]; exact h.area,(e _ (by decide)).trans h.player,vr,?_,?_⟩
  · have miss := h.noHeadCoin
    rw [Bgc.bgRam_eq, show BonusHead.rom = cart from Exec.Play.cart_eq] at miss ⊢
    exact h1.trans miss
  · have miss := h.noBrickHit
    rw [Bgc.bgRam_eq, show BonusHead.rom = cart from Exec.Play.cart_eq] at miss ⊢
    exact h2.trans miss

theorem predict_agree {a b : Ram} (e : AgreeM a b) : predictAt a = predictAt b := by
  obtain ⟨m,t⟩ := projections_agree e
  simp only [predictAt,m,t]

theorem cartridge_image {P : Ram} (image : PrgEq P BonusHead.rom) (r : Ram) (h : Start r) (spring : r 0x70E = 0)
    (speed : (t3 (bufMapOf r) (tR r)).s.v ≠ 128)
    {v : Pickup} (pick : predictAt r = some v) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    CallResult r v.motion v.cell (run r a x y p cyc 2000 P) := by
  let R := pushB r
  have agree : AgreeM R r := pushB_agree r
  have H : Start R := start_agree agree h h.vram
  have pk : predictAt R = some v := (predict_agree agree).trans pick
  have sp : R 0x70E = 0 := spring
  have vel : (t3 (bufMapOf R) (tR R)).s.v ≠ 128 := by
    rw [(projections_agree agree).1,(projections_agree agree).2]; exact speed
  have hi : (t3 (bufMapOf R) (tR R)).s.y < 207 := by rw [(t3_height _ _).1]; exact H.high
  exact call image r H (prediction_tail image H hi vel sp pk) a x y p cyc irq

theorem cartridge (r : Ram) (h : Start r) (spring : r 0x70E = 0)
    (speed : (t3 (bufMapOf r) (tR r)).s.v ≠ 128)
    {v : Pickup} (pick : predictAt r = some v) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    CallResult r v.motion v.cell (run r a x y p cyc 2000) :=
  cartridge_image (fun _ => rfl) r h spring speed pick a x y p cyc irq

/-- The open-field implementation first recognizes a small-room pickup. It
keeps the supplied head handler and other fallback cases. -/
def pickupTest (r : Ram) : Bool :=
  let q := Exec.Play.bgcPre r
  r 0x716 == 0 && r 0x0E == 8 && r 0x704 == 0 && r 0x754 == 1 && r 0x714 == 0 &&
    r 0x6D == 0 && r 0xB5 == 1 && r 0xCE < 207 && r 0x74E != 0 && r 0x753 == 0 &&
    r 0x70E == 0 && r 0x57 != 128 && !Exec.Routine.headCoin Exec.Play.cart q 2 &&
    !Exec.Routine.headHit Exec.Play.cart q 2 && (predictAt r).isSome

def withPickups (G : Fns0) : Fns0 :=
  { G with bgc := fun r =>
      if pickupTest (modelInput r) then applyHead (modelInput r) 2000 else G.bgc r }

theorem open_respects {G : Fns0} (fallback : ∀ a b, AgreeM a b → AgreeM (G.bgc a) (G.bgc b))
    {a b : Ram} (h : AgreeM a b) : AgreeM ((withPickups G).bgc a) ((withPickups G).bgc b) := by
  simp only [withPickups,input_eq h]
  split
  · exact fun _ _ => rfl
  · exact fallback _ _ h

end Smb.Model.Game.BonusFoot
