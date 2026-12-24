import Smb.Sim.Leaf.Handler
import Smb.Sim.Leaf.Spike
import Smb.Sim.Leaf.InitScroll
import Smb.Sim.Leaf.Player
import Smb.Sim.Leaf.Engine
import Smb.Sim.Leaf.Regions
import Smb.Sim.Leaf.StageForm

/-!
# The plumbing leaf contracts, as named statements

One `Prop` per leaf or segment of the normal-play spike, in `Smb.Sim.Leaf`'s forms (`LeafOk`, or `SegOk` in the
shape `Run.then` takes), each with its proof. The `P`, `F`, `Q`, `Dom` of a leaf are those of its
`spec_*` (`Smb.Sim.Leaf.Table`: `P` = the entry cells in their sets, `F` = not protected and not in the stack
area, `Q` = `P` on the new RAM).
-/
namespace Smb.Sim.Leaf
open Smb.Abs Smb.Sim

def LeafOf (L : Spec) : Prop := LeafOk L.site L.s L.depth L.Dom L.P L.F L.Q

/-- A segment in `Run.then` shape: from `At site s` (with the entry registers and `P`) to `At stop s`, RAM
unchanged on `Mcell`, `Q` on the new RAM. -/
def SegOf (L : Spec) : Prop :=
  SegOk (fun c => At L.site L.s c ∧ L.R c.p.regs ∧ L.P c.p.ram) L.Dom L.stop (fun c c' => At L.stop L.sOut c' ∧
    (∀ a, a < 0x800 → Mcell a = true → c'.p.ram a = c.p.ram a) ∧ L.Q c.p.ram c'.p.ram)

/-- L1, **spike restriction**: the selected VRAM buffer is empty (not closed under a handler run). -/
def L1_spikeEmpty : Prop := LeafOf spec_updateScreen_spikeEmpty
/-- L3 `ReadJoypads`. -/
def L3_joypads : Prop := LeafOf spec_joypads
/-- L4 `UpdateTopScore`. -/
def L4_topScore : Prop := LeafOf spec_topScore
/-- L5 `MoveSpritesOffscreen`. -/
def L5_spr0prep : Prop := LeafOf spec_spr0prep
/-- L6 `SpriteShuffler`. -/
def L6_shuffler : Prop := LeafOf spec_shuffler
/-- `InitScroll` at `$80AB`. -/
def S_initScroll : Prop := LeafOf spec_initScroll
/-- L8 `ProcFireball_Bubble`. -/
def L8_fireball : Prop := LeafOf spec_fireball
/-- L11 `BlockObjMT_Updater` (spike: no metatile update pending). -/
def L11_blockMT : Prop := LeafOf spec_blockMT
/-- L13 `MiscObjectsCore` (spike: no misc objects). -/
def L13_miscCore : Prop := LeafOf spec_miscCore
/-- L16 `FlagpoleRoutine` (spike: no flagpole in slot 5). -/
def L16_flagpole : Prop := LeafOf spec_flagpole
/-- L14 `ProcessCannons`. -/
def L14_cannons : Prop := LeafOf spec_cannons
/-- L15 `ProcessWhirlpools`. -/
def L15_whirl : Prop := LeafOf spec_whirl
/-- L17 `ColorRotation`, with `P` = `Q` = True. -/
def L17_colorRot : Prop := LeafOk spec_colorRot.site spec_colorRot.s spec_colorRot.depth spec_colorRot.Dom
  (fun _ => True) spec_colorRot.F (fun _ _ => True)
/-- L9, the player's bounding box, as the segment `$B155` → `$B15A`. -/
def L9_bbox : Prop := SegOf spec_bbox
/-- L12, block objects, `$AF1C` → `$AF29` (spike: none). -/
def L12_blockObjs : Prop := SegOf spec_blockObjs
/-- L18, star music and player palette, `$AF3B` → `$AF67` (spike: no star). -/
def L18_starPal : Prop := SegOf spec_starPal

theorem l1_spikeEmpty : L1_spikeEmpty := leaf_updateScreen_spikeEmpty
theorem l3_joypads : L3_joypads := leaf_joypads
theorem l4_topScore : L4_topScore := leaf_topScore
theorem l5_spr0prep : L5_spr0prep := leaf_spr0prep
theorem l6_shuffler : L6_shuffler := leaf_shuffler
theorem s_initScroll : S_initScroll := leaf_initScroll
theorem l8_fireball : L8_fireball := leaf_fireball
theorem l11_blockMT : L11_blockMT := leaf_blockMT
theorem l13_miscCore : L13_miscCore := leaf_miscCore
theorem l16_flagpole : L16_flagpole := leaf_flagpole
theorem l14_cannons : L14_cannons := leaf_cannons
theorem l15_whirl : L15_whirl := leaf_whirl
theorem l9_bbox : L9_bbox := seg_bbox
theorem l12_blockObjs : L12_blockObjs := seg_blockObjs
theorem l18_starPal : L18_starPal := seg_starPal

/-- No footprint or stack area meets `Mcell` (`ReadJoypads`' `$6FC/$6FD` are the allowed exception and are left out). -/
theorem footprints_avoid_M : [spec_updateScreen_spikeEmpty, spec_topScore, spec_spr0prep, spec_shuffler,
    spec_initScroll, spec_bbox, spec_fireball, spec_blockMT, spec_miscCore, spec_cannons, spec_whirl, spec_flagpole,
    spec_colorRot, spec_blockObjs, spec_starPal].all Spec.mcellOk = true := by native_decide

/-- `ColorRotation`'s two entry cases cover every value of `$0300`. -/
theorem colorRot_cover : (List.range 256).all (fun n => spec_colorRot.alts.any fun cs =>
    cs.all fun c => c.1 == 0x300 && c.2.mem n.toUInt8) = true := by native_decide

theorem colorRot_P (ram : UInt16 → UInt8) : spec_colorRot.P ram := by
  have e := List.all_eq_true.mp colorRot_cover (ram 0x300).toNat (List.mem_range.mpr (UInt8.toNat_lt _))
  have ex : (ram 0x300).toNat.toUInt8 = ram 0x300 := UInt8.ofNat_toNat
  rw [ex] at e
  obtain ⟨cs, hcs, hall⟩ := List.any_eq_true.mp e
  refine ⟨cs, hcs, fun c hc => ?_⟩
  have hc' : c ∈ cs := by simpa [spec_colorRot] using hc
  have := List.all_eq_true.mp hall c hc'
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1]; exact this.2

theorem l17_colorRot : L17_colorRot := by
  intro δ _ t ⟨hat, hd, _⟩ k hk
  obtain ⟨b, g, q⟩ := leaf_colorRot δ t ⟨hat, hd, colorRot_P _⟩ k hk
  exact ⟨b, g, fun hs => let r := q hs; ⟨r.1, trivial, r.2.2⟩⟩

end Smb.Sim.Leaf
