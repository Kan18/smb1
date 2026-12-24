import Smb.Sim.RoutOneTwoCtrl
import Smb.Sim.Leaf.Player

/-! Recheck RomLeaves.spec_offs1 and Leaf.Player.spec_bbox at the
nested call depths. Adapt LeafLift.stage_of_spec2 to the caller's
actual live stack instead of frameS. -/
namespace Smb.Sim.Shifted
open Smb.Plan Smb.Model.Play Smb.Sim.Leaf

def moved (L : Spec) (s : UInt8) : Spec :=
  let txt := if s = 0xF3 then
      (((L.text.replace " F7" " F3").replace "1f8 " "1f4 ").replace " 1ee" " 1ea").replace " 1f0" " 1ec"
    else
      (((L.text.replace " F7" " F5").replace "1f8 " "1f6 ").replace " 1ee" " 1ec").replace " 1f0" " 1ee"
  { L with s, sOut := s, text := txt }

def leafOK (L : Spec) : Bool :=
  L.check && L.mcellOk && L.domOut && L.regsTop &&
    (List.range 512).all (fun n => n ≤ 256 + L.s.toNat || !L.F n.toUInt16)

theorem leaves_ok : leafOK (moved spec_offs1 0xF3) = true ∧ leafOK (moved spec_offs1 0xF5) = true ∧
    leafOK (moved spec_bbox 0xF3) = true ∧ leafOK (moved spec_bbox 0xF5) = true := by native_decide

theorem leaf {I stk : Ram → Prop} (L : Spec) (ok : leafOK L = true) (out : L.sOut = L.s)
    (st : ShiftStable L.s stk) (hp : LeafPre I L) (hk : LeafKeeps I L) :
    ShiftStep I L.s stk L.site L.stop id := by
  simp only [leafOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨chk,mcok⟩,dom⟩,regs⟩,above⟩ := ok
  intro r
  have hD : ∀ a, L.Dom a = true → dV [L.site, L.stop] a = true := by
    intro a ha
    exact List.all_eq_true.mp dom a (by simpa [Spec.Dom] using ha)
  unfold Run
  refine seg_mono (P := ShiftStage I r L.site L.s stk) ?_ hD (fun _ _ _ h => h)
  intro δ _ t h k hn
  obtain ⟨hb,hg,hq⟩ := segOk_of_check L chk δ t ⟨h.here,L.R_of_top regs _,hp _ h.inv⟩ k hn
  refine ⟨hb,hg,fun e => ?_⟩
  obtain ⟨hat,q,fr⟩ := hq e
  rw [out] at hat
  refine ⟨hat,fun i hi => ?_,hk _ _ h.inv q fr,st _ _ h.frm ?_⟩
  · obtain ⟨o1,o2⟩ := L.mcell_out mcok (Mcell_lt hi) hi
    exact (fr _ (Mcell_lt hi) o1 o2).trans (h.agree _ hi)
  · intro i hl hu
    have up : i.toNat < 512 := hu
    have lo : 256 + L.s.toNat < i.toNat := by
      have aux : ∀ s : UInt8, (0x100 : UInt16) + s.toUInt16 < i → 256 + s.toNat < i.toNat := by
        intro s hlt
        have hnat := UInt16.lt_iff_toNat_lt.mp hlt
        simp only [UInt16.toNat_add,UInt8.toNat_toUInt16] at hnat
        have := UInt8.toNat_lt s
        change (256 + s.toNat) % 65536 < i.toNat at hnat
        omega
      exact aux L.s hl
    have hov := List.all_eq_true.mp above i.toNat (List.mem_range.mpr up)
    have hnot : ¬ i.toNat ≤ 256 + L.s.toNat := by omega
    have eq : i.toNat.toUInt16 = i := UInt16.ofNat_toNat
    simp [eq,hnot] at hov
    exact fr i (UInt16.lt_iff_toNat_lt.mpr (show i.toNat < 2048 by omega)) hov
      (fun h => (Nat.not_le_of_lt lo) h.2)

theorem offs {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : LeafKeeps I (moved spec_offs1 s)) : ShiftStep I s stk 0xB14F 0xB152 id := by
  have ok : leafOK (moved spec_offs1 s) = true := by
    rcases hs with rfl | rfl
    · exact leaves_ok.1
    · exact leaves_ok.2.1
  exact leaf _ ok rfl st (pre_of_empty rfl rfl) hk

theorem bbox {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : LeafKeeps I (moved spec_bbox s)) : ShiftStep I s stk 0xB155 0xB15A id := by
  have ok : leafOK (moved spec_bbox s) = true := by
    rcases hs with rfl | rfl
    · exact leaves_ok.2.2.1
    · exact leaves_ok.2.2.2
  exact leaf _ ok rfl st (pre_of_empty rfl rfl) hk

end Smb.Sim.Shifted
