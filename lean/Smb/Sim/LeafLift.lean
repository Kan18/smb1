import Smb.Sim.Leaf.Spec
import Smb.Sim.Stage

/-!
# The leaf specs as staged segments

`stage_of_spec`: a passing `Spec.check` (`Smb.Sim.Leaf.Table.segOk_of_check`) whose footprint and stack area
avoid the model cells (`mcellOk`) and the caller frame (`frameOut`), whose domain touches no other boundary
(`domOut`), and whose entry registers are unconstrained, is a staged segment that leaves the model RAM alone,
given two facts about the run invariant `Inv`, both about RAM only:

* `LeafPre Inv L`: `Inv` implies the leaf's entry condition `L.P`;
* `LeafKeeps Inv L`: `Inv` survives the leaf (from `Inv` before, `L.Q` after, and RAM unchanged outside the
  footprint and stack area).

The segment obligations become these RAM predicates; they are settled when `Inv` is fixed.
-/
namespace Smb.Sim
open Smb.Sim.Leaf Smb.Plan Smb.Model.Play

def LeafPre (Inv : Ram → Prop) (L : Spec) : Prop := ∀ x, Inv x → L.P x

/-- The leaf takes `I` before to `I'` after. -/
def LeafKeeps2 (I I' : Ram → Prop) (L : Spec) : Prop :=
  ∀ x y, I x → L.Q x y →
    (∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a) → I' y

def LeafKeeps (Inv : Ram → Prop) (L : Spec) : Prop := LeafKeeps2 Inv Inv L

/-- The caller frame is outside the footprint. -/
def _root_.Smb.Sim.Leaf.Spec.frameOut (L : Spec) : Bool := (frameS L.s).all fun e => !L.F e.1

/-- Every PC of the domain is off the boundaries, or the leaf's own entry or stop. -/
def _root_.Smb.Sim.Leaf.Spec.domOut (L : Spec) : Bool := L.dom.all fun a => dV [L.site, L.stop] a

def _root_.Smb.Sim.Leaf.Spec.regsTop (L : Spec) : Bool :=
  (List.range 256).all fun n => L.a.mem n.toUInt8 && L.x.mem n.toUInt8 && L.y.mem n.toUInt8

theorem _root_.Smb.Sim.Leaf.Spec.R_of_top (L : Spec) (h : L.regsTop = true) : ∀ r, L.R r := by
  intro r
  have hall := List.all_eq_true.mp h
  have g : ∀ v : UInt8, L.a.mem v = true ∧ L.x.mem v = true ∧ L.y.mem v = true := by
    intro v
    have e := hall v.toNat (List.mem_range.mpr (UInt8.toNat_lt v))
    have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
    rw [ex] at e
    simp only [Bool.and_eq_true] at e
    exact ⟨e.1.1, e.1.2, e.2⟩
  exact ⟨(g r.a).1, (g r.x).2.1, (g r.y).2.2⟩

/-- **A checked leaf spec as a staged segment.** -/
theorem stage_of_spec2 {Inv Inv' : Ram → Prop} (L : Spec) (h : L.check = true) (hm : L.mcellOk = true)
    (hf : L.frameOut = true) (hd : L.domOut = true) (hr : L.regsTop = true)
    (hP : LeafPre Inv L) (hK : LeafKeeps2 Inv Inv' L) (r : Ram) (hso : L.sOut = L.s := by rfl) :
    StSeg2 Inv Inv' r L.site L.s r L.stop L.s := by
  have hseg := segOk_of_check L h
  unfold StSeg2 Run
  have hD : ∀ a, L.Dom a = true → dV [L.site, L.stop] a = true := by
    intro a ha
    exact List.all_eq_true.mp hd a (by simpa [Spec.Dom] using ha)
  refine seg_mono (P := Stage Inv r L.site L.s) ?_ hD (fun _ _ _ h => h)
  intro δ _ t hp k hk
  obtain ⟨hb, hg, hq⟩ := hseg δ t ⟨hp.here, L.R_of_top hr _, hP _ hp.inv⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hQ, hfr⟩ := hq e
  rw [hso] at hat
  refine ⟨hat, fun i hi => ?_, hK _ _ hp.inv hQ hfr, fun e he => ?_⟩
  · obtain ⟨o1, o2⟩ := L.mcell_out hm (Mcell_lt hi) hi
    rw [hfr i (Mcell_lt hi) o1 o2]
    exact hp.agree i hi
  · obtain ⟨-, a2, a3⟩ := frameS_above L.s e he
    have hns : ¬ stackArea L.s (L.depth + 2) e.1 := by
      intro ⟨_, h⟩
      omega
    have hlt : e.1 < 0x800 := by
      have : e.1.toNat < 0x200 := a2
      exact UInt16.lt_iff_toNat_lt.mpr (by simp; omega)
    have hF : L.F e.1 = false := by
      have := List.all_eq_true.mp hf e he
      simpa using this
    rw [hfr e.1 hlt hF hns]
    exact hp.frm e he

theorem stage_of_spec {Inv : Ram → Prop} (L : Spec) (h : L.check = true) (hm : L.mcellOk = true)
    (hf : L.frameOut = true) (hd : L.domOut = true) (hr : L.regsTop = true)
    (hP : LeafPre Inv L) (hK : LeafKeeps Inv L) (r : Ram) (hso : L.sOut = L.s := by rfl) :
    StSeg Inv r L.site L.s r L.stop L.s :=
  stage_of_spec2 L h hm hf hd hr hP hK r hso

end Smb.Sim
