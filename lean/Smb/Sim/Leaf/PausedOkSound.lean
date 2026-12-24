import Smb.Sim.Leaf.PausedOk
import Smb.Sim.OkInv

namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Sim.OkInv

private def soundByteRequirements : List (UInt16 × Abs.VS) :=
  [(0xF4,pw), (0xFB,pw), (0xFC,pw), (0x7B1,pw), (0x7C5,pw), (0xF6,sF6)]

/-- All three certified sound exits enforce the queue-byte and pointer-high sets. -/
theorem soundBytes_of_post {x y : Ram} (hq : spec_sound.Q x y) : c_soundBytes y = true := by
  obtain ⟨cs, hc, hv⟩ := hq
  have check : spec_sound.qalts.all (fun q => implB (spec_sound.pre ++ q) soundByteRequirements) = true := by native_decide
  have ok (p : UInt16 × Abs.VS) (hp : p ∈ soundByteRequirements) : p.2.mem (y p.1) = true := by
    have test := List.all_eq_true.mp check cs hc
    obtain ⟨v, iv, hmatch⟩ := List.any_eq_true.mp (List.all_eq_true.mp test p hp)
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rw [← hmatch.1]
    exact VS.sub_mem' hmatch.2 (hv v iv)
  have byte (v : UInt8) : pw.mem v = true →
      ([(0 : Int),1,2,4,8,16,32,64,128].contains (v.toNat : Int)) = true :=
    Smb.Sim.OkInv.u8_all (P := fun v => pw.mem v = true →
      ([(0 : Int),1,2,4,8,16,32,64,128].contains (v.toNat : Int)) = true) (by native_decide) v
  have ptr (v : UInt8) : sF6.mem v = true →
      (((v.toNat : Int) == 0) || (decide ((v.toNat : Int) ≥ 249) && decide ((v.toNat : Int) ≤ 254))) = true :=
    Smb.Sim.OkInv.u8_all (P := fun v => sF6.mem v = true →
      (((v.toNat : Int) == 0) || (decide ((v.toNat : Int) ≥ 249) && decide ((v.toNat : Int) ≤ 254))) = true)
      (by native_decide) v
  simp only [c_soundBytes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨byte _ (ok (0xF4,pw) ?_), byte _ (ok (0xFB,pw) ?_), byte _ (ok (0xFC,pw) ?_),
    byte _ (ok (0x7B1,pw) ?_), byte _ (ok (0x7C5,pw) ?_)⟩, ptr _ (ok (0xF6,sF6) ?_)⟩
  all_goals simp [soundByteRequirements]

/-- At the actual sound return the one remaining full-Ok obligation is the
relational music/flame invariant. This applies in play for any input pad and device. -/
theorem sound_ok_iff {dp : DemoP} {x y : Ram} (hx : OkRam dp x) (play : d_play x = true)
    (hq : spec_sound.Q x y) (fr : LFrame spec_sound x y) : OkRam dp y ↔ c_sound y = true := by
  have h := okRam_iff_soundFrame.mp hx
  have eq := paused_clauses_congr (cs := soundFrameClauses) (good := outL spec_sound)
    (by native_decide) (fun _ ha => frame_of_outL fr ha)
  have mode : d_mo y = 1 := by
    change ((y 0x770).toNat : Int) = 1
    rw [frame_of_outL fr (by native_decide : outL spec_sound 0x770 = true)]
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp play).1
  have hu : c_uploadMode x = true := by
    simp only [OkRam, okRamB, Bool.and_eq_true] at hx; simp only [hx]
  have nt : d_titleCopy y = false := by
    have same : d_titleCopy y = d_titleCopy x := by
      change (((y 0x773).toNat : Int) == 5) = _
      rw [frame_of_outL fr (by native_decide : outL spec_sound 0x773 = true)]; rfl
    rw [same]
    by_cases e : rd x 1907 = 5
    · simp [c_uploadMode, play, e] at hu
    · simp [d_titleCopy, e]
  rw [okRam_iff_soundFrame]
  simp [eq.trans h.1, soundBytes_of_post hq, c_titleWalk, nt, c_demoT, mode]

theorem sound_seg_ok_iff {dp : DemoP} :
    SegOk (fun c => At 0x80E4 0xFC c ∧ d_play c.p.ram = true ∧ OkRam dp c.p.ram)
      spec_sound.Dom 0x80E7 (fun _ e => At 0x80E7 0xFC e ∧ (OkRam dp e.p.ram ↔ c_sound e.p.ram = true)) := by
  intro δ _ t ht k hk
  obtain ⟨hb,hg,hq⟩ := segOk_of_check spec_sound check_sound δ t
    ⟨ht.1, ⟨rfl,rfl,rfl⟩, ok_sound ht.2.2⟩ k hk
  exact ⟨hb,hg,fun hit => ⟨(hq hit).1, sound_ok_iff ht.2.2 ht.2.1 (hq hit).2.1 (hq hit).2.2⟩⟩

#print axioms sound_seg_ok_iff
end Smb.Sim.Leaf.Ok
