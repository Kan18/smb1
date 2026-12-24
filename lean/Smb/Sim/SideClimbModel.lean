import Smb.Sim.SideClimbSnap
import Smb.Sim.Bgc.Plain
import Smb.Sim.ExecEq

/-! Shared player mechanics at the nested collision call. No fixed pole
column or area. The prologue and feet are the ordinary Bgc model. -/
namespace Smb.Sim.SideClimb
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc
set_option maxRecDepth 20000

def sideInput (r : Ram) := bgcSideRam (bgcPre r) (bgcY (bgcPre r))

def window (r : Ram) : Bool := 6 ≤ (r 0x86 &&& 15) && (r 0x86 &&& 15) < 10

def column (prg r : Ram) (k : UInt8) := bbLo prg r 0 (r 0xEB + k)

def sideApply (prg r : Ram) (k : UInt8) : Ram :=
  bif window r then snap (column prg r k) r else r

def applyPole (r : Ram) (k : UInt8) : Ram :=
  let s := sideInput r
  fun i => bif i == 0xEB then r i else sideApply cart s k i

/-- All conditions are evaluated on the model input or the post-foot state.
The branch index k names the lower probe, 4 for left or 6 for right. -/
structure Guard (r : Ram) (k : UInt8) : Prop where
  go : bgcGo r = true
  hc : headCoin cart (bgcPre r) (bgcY (bgcPre r)) = false
  hh : headHit cart (bgcPre r) (bgcY (bgcPre r)) = false
  fc : footCoin cart (bgcPre r) (bgcY (bgcPre r)) = false
  fa : footAxeAt cart (bgcPre r) (bgcY (bgcPre r)) = false
  pe : pipeEntryAt cart (bgcPre r) (bgcY (bgcPre r)) = false
  sl : springLand cart (bgcPre r) (bgcY (bgcPre r)) = false
  imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false
  engine : sideInput r 14 = 5
  face : sideInput r 0x33 = 1 ∨ sideInput r 0x33 = 2
  branch : Branch (sideInput r) cart k

theorem branch_agree {s f prg : Ram} {k y : UInt8} (b : Branch s cart k)
    (ha : AgM s f) (he : s 0xEB = f 0xEB) (hy : y < 3) (hoff : s 0xEB = bbOffset romB y)
    (hp : PrgEq prg romB) : Branch f prg k := by
  have same (i : UInt8) (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) :
      sideTile prg f i = sideTile cart s i := by
    rw [show sideTile prg f i = sideTile cart f i by
      unfold sideTile; rw [bbTile_prg hp,romB_cart]]
    apply (sideTile_agree ha he hy hoff b.height.2 i _).symm
    rcases hi with rfl|rfl|rfl|rfl
    · exact .inl ⟨.inl rfl,b.height.1⟩
    · exact .inr ⟨.inl rfl,h8_of b.height.1⟩
    · exact .inl ⟨.inr rfl,b.height.1⟩
    · exact .inr ⟨.inr rfl,h8_of b.height.1⟩
  have hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
    rcases b.which with e|⟨e,_⟩ <;> simp [e]
  refine ⟨by rw [←ha _ mCE]; exact b.height,?_,?_,?_⟩
  · rw [same 3 (by decide)]; exact b.first
  · rw [same 4 (by decide),same 5 (by decide)]; exact b.which
  · rw [same k hk]; exact b.pole

theorem sideEB (r : Ram) : sideInput r 0xEB = bbOffset romB (bgcY (bgcPre r)) := by
  rw [romB_cart]; exact sideRam_EB _ _

theorem Guard.agree {r u : Ram} {k : UInt8} (h : Guard r k) (ha : AgM r u) (sz : r 0x754 ≤ 1) :
    Guard u k := by
  have a := bgcPre_agree ha
  have c := preCE ha sz h.go
  have s := pre754 ha sz
  have m : AgM (sideInput r) (sideInput u) := sideRam_agree a c s
  have e : sideInput r 0xEB = sideInput u 0xEB := by rw [sideEB,sideEB,bgcY_agree a]
  refine ⟨(bgcGo_agree ha).symm.trans h.go,(headCoin_agree a c s).symm.trans h.hc,
    (headHit_agree a c s).symm.trans h.hh,(footCoin_agree a c s).symm.trans h.fc,
    (footAxeAt_agree a c s).symm.trans h.fa,(pipeEntryAt_agree a c s).symm.trans h.pe,
    (springLand_agree a c s).symm.trans h.sl,(impeded_agree a c s).symm.trans h.imp,
    (m _ (by decide)).symm.trans h.engine,by rw [←m _ m33]; exact h.face,
    branch_agree h.branch m e (bgcY_lt _) (sideEB r) ?_⟩
  rw [romB_cart]; exact fun _ => rfl

theorem col_agree {s f prg : Ram} (ha : AgM s f) (he : s 0xEB = f 0xEB)
    (hp : PrgEq prg romB) (k : UInt8) : column prg f k = column cart s k := by
  have hx : bbXPos s 0 = bbXPos f 0 := ha 0x86 m86
  have pg : bbPage s 0 = bbPage f 0 := ha 0x6D m6D
  simp only [column,bbLo,bbColumn,bbXSum,hx,pg,he,bbXAdd_prg hp,romB_cart]

theorem snap_agree {s f : Ram} (ha : AgM s f) {i : UInt16} (h : s i = f i) (col : UInt8) :
    snap col s i = snap col f i := by
  simp only [snap,h,ha _ m86,ha _ m33,ha 0x71B (by decide),ha 0x71C (by decide)]

theorem side_agrees {s f prg : Ram} (ha : AgM s f) (he : s 0xEB = f 0xEB)
    (hp : PrgEq prg romB) (k : UInt8) {i : UInt16} (h : s i = f i) :
    sideApply cart s k i = sideApply prg f k i := by
  have w : window s = window f := by unfold window; rw [ha _ m86]
  unfold sideApply
  rw [w,col_agree ha he hp]
  cases window f
  · exact h
  · exact snap_agree ha h _

theorem apply_agree {r u : Ram} {k : UInt8} (h : Guard r k) (ha : AgM r u) (sz : r 0x754 ≤ 1) :
    AgM (applyPole r k) (applyPole u k) := by
  have a := bgcPre_agree ha
  have m : AgM (sideInput r) (sideInput u) := sideRam_agree a (preCE ha sz h.go) (pre754 ha sz)
  have e : sideInput r 0xEB = sideInput u 0xEB := by rw [sideEB,sideEB,bgcY_agree a]
  intro i hi
  unfold applyPole
  cases i == 0xEB
  · exact side_agrees m e (by rw [romB_cart]; exact fun _ => rfl) k (m i hi)
  · exact ha i hi

#print axioms apply_agree
#print axioms Guard.agree
end Smb.Sim.SideClimb
