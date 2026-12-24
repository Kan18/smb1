import Smb.Sim.RunC
import Smb.Sim.LeafLift

/-! Exact leaf domains exclude idle. Therefore on a *returning* run every
applicable segment must have passed its stop. This also works for segments
that need not terminate on an arbitrary device. -/
namespace Smb.Sim.RealHandler
open Smb.Plan Smb.Hardware Smb.Sim.Leaf

def Pass (P Q : Plan.Core → Prop) : Prop :=
  ∀ δ [Device δ] (t : Mach δ), P t.core → ∀ k, t.Done k → ∃ m ≤ k, Q (Mach.run m t).core

theorem done_suffix {δ} [Device δ] {t : Mach δ} {m k : Nat} (d : t.Done k) (h : m ≤ k) :
    (Mach.run m t).Done (k-m) := by
  refine ⟨fun j hj => ?_,?_⟩
  · rw [← Smb.Mach.mach_run_add]; exact d.1 _ (by omega)
  · rw [← Smb.Mach.mach_run_add,show m+(k-m)=k by omega]; exact d.2

theorem Pass.then {P Q R : Plan.Core → Prop} (h : Pass P Q) (g : Pass Q R) : Pass P R := by
  intro δ _ t hp k hk
  obtain ⟨m,hm,hq⟩ := h δ t hp k hk
  obtain ⟨n,hn,hr⟩ := g δ (Mach.run m t) hq (k-m) (done_suffix hk hm)
  exact ⟨m+n,by omega,by rw [Smb.Mach.mach_run_add]; exact hr⟩

theorem Pass.post {P Q R : Plan.Core → Prop} (h : Pass P Q) (g : ∀ c, Q c → R c) : Pass P R := by
  intro δ _ t hp k hk
  obtain ⟨m,hm,hq⟩ := h δ t hp k hk
  exact ⟨m,hm,g _ hq⟩

theorem passRaw {P B Q : Plan.Core → Prop} {D : UInt16 → Bool} {b : UInt16} {V : List UInt16}
    {Z : Plan.Core → Plan.Core → Prop} (raw : SegOk B D b Z) (dom : D idlePC = false)
    (pre : ∀ c, P c → B c) (staged : Run P V b Q) : Pass P Q := by
  intro δ _ t p k dk
  classical
  have ex : ∃ m ≤ k, pcAt t m = b := by
    apply Classical.byContradiction
    intro none
    have h := raw δ t (pre _ p) (k+1) (fun j hj eq => none ⟨j,by omega,eq⟩)
    have endD := (h.2.1 k (by omega)).2
    rw [show pcAt t k = idlePC from dk.2, dom] at endD
    contradiction
  obtain ⟨m,hm,hit,first⟩ := Slice.first_hit k ex
  exact ⟨m,hm,(staged δ t p m first).2.2 hit⟩

theorem passLeaf (L : Spec) (checked : L.check = true) {I : Model.Play.Ram → Prop} {r V Q}
    (pre : LeafPre I L) (staged : Run (Stage I r L.site L.s) V L.stop Q)
    (regs : L.regsTop = true) (dom : L.Dom idlePC = false) : Pass (Stage I r L.site L.s) Q :=
  passRaw (segOk_of_check L checked) dom (fun _ h => ⟨h.here,L.R_of_top regs _,pre _ h.inv⟩) staged

theorem passSplit {I J K : Model.Play.Ram → Prop} {r pc s} {Q : Plan.Core → Prop}
    (test : ∀ x, I x → J x ∨ K x)
    (a : Pass (Stage (fun x => I x ∧ J x) r pc s) Q)
    (b : Pass (Stage (fun x => I x ∧ K x) r pc s) Q) : Pass (Stage I r pc s) Q := by
  intro δ _ t st
  rcases test _ st.inv with h|h
  · exact a δ t ⟨st.here,st.agree,⟨st.inv,h⟩,st.frm⟩
  · exact b δ t ⟨st.here,st.agree,⟨st.inv,h⟩,st.frm⟩

end Smb.Sim.RealHandler
