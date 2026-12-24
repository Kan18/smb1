import Smb.Sim.LevelPrefixRows
import Smb.Sim.RealHandlerPass

namespace Smb.Sim.RealHandler
open Smb.Plan Smb.Hardware Smb.Sim.LevelPrefix Smb.Sim.Leaf Smb.Model.Play

/-- For an arbitrary instruction count, the level cells still agree, or the
run has reached the next stage with those cells intact. The second alternative
allows the argument to resume at that stage with the original remaining count. -/
def Cover (P Q : Plan.Core → Prop) : Prop :=
  ∀ δ [Device δ] (t : Mach δ), P t.core → ∀ k,
    Same t.p.ram (Mach.run k t).p.ram ∨
      ∃ m ≤ k, Same t.p.ram (Mach.run m t).p.ram ∧ Q (Mach.run m t).core

structure LevelPass (P Q : Plan.Core → Prop) : Prop where
  pass : Pass P Q
  cover : Cover P Q

theorem LevelPass.then {P Q R : Plan.Core → Prop} (u : LevelPass P Q) (v : LevelPass Q R) :
    LevelPass P R := by
  refine ⟨u.pass.then v.pass,?_⟩
  intro δ _ t hp k
  rcases u.cover δ t hp k with same | ⟨j,hj,same,q⟩
  · exact Or.inl same
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rcases v.cover δ _ q d with last | ⟨i,hi,seg,last⟩
  · rw [Smb.Mach.mach_run_add]; exact Or.inl (same.trans last)
  · exact Or.inr ⟨j+i,by omega,by rw [Smb.Mach.mach_run_add]; exact same.trans seg,
      by rw [Smb.Mach.mach_run_add]; exact last⟩

theorem LevelPass.post {P Q R : Plan.Core → Prop} (u : LevelPass P Q) (f : ∀ c, Q c → R c) :
    LevelPass P R := by
  refine ⟨u.pass.post f,?_⟩
  intro δ _ t p n
  exact (u.cover δ t p n).imp_right (fun ⟨m,hm,s,q⟩ => ⟨m,hm,s,f _ q⟩)

theorem LevelPass.choose {α β : Type} {P : α → β → Plan.Core → Prop} {Q : Plan.Core → Prop}
    (h : ∀ x y, LevelPass (P x y) Q) : LevelPass (fun c => ∃ x y, P x y c) Q := by
  constructor
  · rintro δ _ t ⟨x,y,p⟩; exact (h x y).pass δ t p
  · rintro δ _ t ⟨x,y,p⟩; exact (h x y).cover δ t p

theorem levelRaw {P B Q : Plan.Core → Prop} {D : UInt16 → Bool} {b : UInt16} {V : List UInt16}
    {Z : Plan.Core → Plan.Core → Prop} (raw : SegOk B D b Z) (dom : D idlePC = false)
    (pre : ∀ c, P c → B c) (staged : Run P V b Q) (level : Until B b) : LevelPass P Q := by
  refine ⟨passRaw raw dom pre staged,?_⟩
  intro δ _ t p k
  by_cases ex : ∃ j ≤ k, pcAt t j = b
  · obtain ⟨j,hj,hit,first⟩ := Slice.first_hit k ex
    exact Or.inr ⟨j,hj,level δ t (pre _ p) j first,(staged δ t p j first).2.2 hit⟩
  · exact Or.inl (level δ t (pre _ p) k (fun j hj e => ex ⟨j,Nat.le_of_lt hj,e⟩))

theorem levelLeaf (L : Spec) (checked : L.check = true) {I : Ram → Prop} {r V Q}
    (pre : LeafPre I L) (staged : Run (Stage I r L.site L.s) V L.stop Q)
    (regs : L.regsTop = true) (dom : L.Dom idlePC = false)
    (safe : cells.all L.cfg.protFn = true) : LevelPass (Stage I r L.site L.s) Q :=
  levelRaw (segOk_of_check L checked) dom (fun _ h => ⟨h.here,L.R_of_top regs _,pre _ h.inv⟩)
    staged (of_spec L checked safe)

theorem levelSplit {I J K : Ram → Prop} {r pc s} {Q : Plan.Core → Prop}
    (test : ∀ x, I x → J x ∨ K x)
    (a : LevelPass (Stage (fun x => I x ∧ J x) r pc s) Q)
    (b : LevelPass (Stage (fun x => I x ∧ K x) r pc s) Q) : LevelPass (Stage I r pc s) Q := by
  refine ⟨passSplit test a.pass b.pass,?_⟩
  intro δ _ t st
  rcases test _ st.inv with h|h
  · exact a.cover δ t ⟨st.here,st.agree,⟨st.inv,h⟩,st.frm⟩
  · exact b.cover δ t ⟨st.here,st.agree,⟨st.inv,h⟩,st.frm⟩

end Smb.Sim.RealHandler
