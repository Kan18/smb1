import Smb.Model.Game.BonusHead
import Smb.Sim.ExecEq

namespace Smb.Model.Game.BonusHead
open Smb Smb.Model.Play Smb.Movement Smb.Model.Game.BonusCoinLink Smb.Sim
open Smb.Routine.BonusHandleCoin

theorem room_agree {a r : Ram} (agree : AgreeM a r) (h : HeadRoom r)
    (vram : a 0x300 ≤ 0xE0) : HeadRoom a := by
  obtain ⟨m,t⟩ := projections_agree agree
  exact ⟨(agree _ (by decide)).trans h.enabled,(agree _ (by decide)).trans h.engine,
    (agree _ (by decide)).trans h.dry,(agree _ (by decide)).trans h.small,
    (agree _ (by decide)).trans h.crouch,(agree _ (by decide)).trans h.page,
    (agree _ (by decide)).trans h.ypage,by rw [agree _ (by decide)]; exact h.low,
    by rw [agree _ (by decide)]; exact h.high,vram,(agree _ (by decide)).trans h.player,
    by rw [m,t]; exact h.coin⟩

/-- Supply a canonical representative of the tracked RAM to the cartridge call.
In particular the model does not read an untracked VRAM offset or score digit. -/
def modelInput (r : Ram) : Ram := fun i => if Mcell i then r i else 0

theorem input_agree (r : Ram) : AgreeM (modelInput r) r := by
  intro i hi; simp [modelInput, hi]

theorem input_eq {a b : Ram} (h : AgreeM a b) : modelInput a = modelInput b := by
  funext i; unfold modelInput
  split
  · next hi => exact h i hi
  · rfl

/-- Install the verified cartridge call for the small head-coin case in the
current open collision field. The test reads the current model's probe. -/
def headTest (r : Ram) : Bool :=
  r 0x0E == 8 && r 0x704 == 0 && r 0x754 == 1 && r 0x714 == 0 && r 0x6D == 0 &&
    r 0x753 == 0 && Exec.Play.bgcGo r &&
    Exec.Routine.headCoin Exec.Play.cart (Exec.Play.bgcPre r) (Exec.Play.bgcY (Exec.Play.bgcPre r))

def withHead (G : Fns0) : Fns0 :=
  { G with bgc := fun r => if headTest (modelInput r) then applyHead (modelInput r) else G.bgc r }

private theorem tests {r : Ram} (h : HeadRoom r) :
    headTest r = true ∧ Exec.Play.bgcOk r = false := by
  have go' : Exec.Play.bgcGo r = true := by
    simp [Exec.Play.bgcGo, Exec.Play.bgcEnter, h.enabled, h.engine, h.ypage, h.high]
  have hc := hit r h
  rw [Bgc.bgRam_eq, Bgc.bgY_eq] at hc
  change Exec.Routine.headCoin Exec.Play.cart (Exec.Play.bgcPre r) (Exec.Play.bgcY (Exec.Play.bgcPre r)) = true at hc
  simp [Exec.Play.bgcOk, go', hc, headTest, h.small,h.engine,h.dry,h.crouch,h.page,h.player]

private theorem input_room {r : Ram} (h : HeadRoom r) : HeadRoom (modelInput r) :=
  room_agree (input_agree r) h (by change (0 : UInt8) ≤ 0xE0; decide)

private theorem chosen {r : Ram} (h : HeadRoom r) (G : Fns0) :
    (withHead G).full.bgc r = applyHead (modelInput r) := by
  simp only [Fns0.full,(tests h).2, Bool.false_eq_true, ite_false, withHead,
    (tests (input_room h)).1, ite_true]

theorem open_respects {G : Fns0} (fallback : ∀ a b, AgreeM a b → AgreeM (G.bgc a) (G.bgc b))
    {a b : Ram} (h : AgreeM a b) : AgreeM ((withHead G).bgc a) ((withHead G).bgc b) := by
  simp only [withHead,input_eq h]
  split
  · exact fun _ _ => rfl
  · exact fallback _ _ h

private theorem outside (r : Ram) (c : Nat) (hc : 32 ≤ c) : (bufMapOf r).tile c 7 = 0 := by
  unfold Map.tile
  simp only [bufMapOf,Nat.not_lt_zero,ite_false,Nat.sub_zero]
  apply getElem!_neg
  simp
  omega

private theorem taken {r : Ram} (h : HeadRoom r) :
    takeCell (bufMapOf r) (tR r) =
      some ((((r 0x86).toNat + 8) / 16), rowN (r 0xCE) 18 / 16) := by
  have yp : (tR r).yh = 1 := h.ypage
  have low : 16 ≤ (tR r).s.y := h.low
  have hi : ¬ 207 ≤ (tR r).s.y := by
    change ¬ 207 ≤ r 0xCE; exact UInt8.not_le.mpr h.high
  have skip : ((tR r).yh != 1 || (tR r).s.y ≥ 207) = false := by simp [yp,hi]
  have head : ((tR r).s.y ≥ 16 && coinT (tileAt (bufMapOf r) (tR r) 8 18)) = true := by simp [low,h.coin]
  simp only [takeCell, skip, head, Bool.false_eq_true, ite_false, ite_true, tR_pixel r h.page]
  rfl

private theorem coin_posts {r out : Ram} (h : HeadRoom r) (cells : Cells r out) :
    CoinMono (bufMapOf out) (bufMapOf r) ∧ CoinGone (bufMapOf r) (tR r) (bufMapOf out) := by
  have buf := cells.2
  constructor
  · intro c
    by_cases range : c < 32
    · rw [tile_bufMap _ _ _ range (by decide), tile_bufMap _ _ _ range (by decide)]
      have b := cellAddr_in c 7 (by decide)
      rw [buf _ (by unfold inBuf; rw [decide_eq_true b.1, decide_eq_true b.2]; rfl)]
      split <;> simp [coinT]
    · rw [outside _ _ (by omega), outside _ _ (by omega)]; exact id
  · intro c eq
    rw [taken h] at eq
    obtain ⟨col,row⟩ := Prod.mk.inj (Option.some.inj eq)
    have range : c < 32 := by have := UInt8.toNat_lt (r 0x86); omega
    rw [tile_bufMap _ _ _ range (by decide), buf _ (by have b := cellAddr_in c 7 (by decide); unfold inBuf; rw [decide_eq_true b.1, decide_eq_true b.2]; rfl)]
    simp [headCell,col,row,coinT]

def FaithResult (r out : Ram) : Prop :=
  Cells r out ∧ CoinMono (bufMapOf out) (bufMapOf r) ∧ CoinGone (bufMapOf r) (tR r) (bufMapOf out)

private theorem result_of_return {r : Ram} (h : HeadRoom r) {v : Plain} (hv : Returned r v) :
    FaithResult r v.ram := ⟨hv.2.2.2,coin_posts h hv.2.2.2⟩

private theorem result_apply {r : Ram} (h : HeadRoom r) (fuel : Nat)
    (v : Returned r (run r 0 0 0 0x24 0 fuel)) : FaithResult r (applyHead r fuel) :=
  result_of_return h v

private theorem cells_of_input {a r out : Ram} (agree : AgreeM a r) (h : Cells a out) : Cells r out := by
  have eq : headCell a = headCell r := by
    simp only [headCell, agree 0x86 (by decide), agree 0xCE (by decide)]
  refine ⟨h.1.trans (by rw [(projections_agree agree).2]),fun i buf => ?_⟩
  have tracked : Mcell i = true := by
    have bounds := buf
    simp only [inBuf, Bool.and_eq_true, decide_eq_true_eq] at bounds
    have b : (0x500 ≤ i && i ≤ 0x6A0) = true := by
      simp; exact ⟨bounds.1,UInt16.le_trans bounds.2 (by decide)⟩
    simp [Mcell,b]
  rw [h.2 i buf,eq, agree i tracked]

theorem faithful (G : Fns0) (r : Ram) (h : HeadRoom r) :
    FaithResult r ((withHead G).full.bgc r) := by
  rw [chosen h G]
  have mh := input_room h
  have ret := result_apply mh 760 (cartridge _ mh 0 0 0 0x24 0 (by decide))
  have cells := cells_of_input (input_agree r) ret.1
  exact ⟨cells,coin_posts h cells⟩

/-- Only the physical RAM needs the handler resource bound. A game image
agreeing on the stage cells can have any value at its untracked VRAM offset. -/
theorem faithful_of_agree (G : Fns0) {a r : Ram} (agree : AgreeM a r) (h : HeadRoom a) :
    FaithResult r ((withHead G).full.bgc r) := by
  have old := faithful G a h
  have size : a 0x754 ≤ 1 := by rw [h.small]; decide
  have transfer : Exec.Play.bgcOk r = Exec.Play.bgcOk a := by
    rw [Exec.Play.bgcOk_eq]; exact (Bgc.bgcOk_agree agree size).symm
  have off := transfer.trans (tests h).2
  have same : (withHead G).full.bgc r = (withHead G).full.bgc a := by
    rw [chosen h G]
    simp only [Fns0.full,off,Bool.false_eq_true,ite_false,withHead,← input_eq agree,
      (tests (input_room h)).1,ite_true]
  rw [same]
  have cells := cells_of_input agree old.1
  exact ⟨cells,by rw [← (projections_agree agree).1]; exact old.2.1,
    by rw [← (projections_agree agree).1, ← (projections_agree agree).2]; exact old.2.2⟩

#print axioms faithful
end Smb.Model.Game.BonusHead
