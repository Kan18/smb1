import Smb.Sim.Leaf.PausedOkAudio

/-! SoundEngine's pause dispatch. $F2E6 tests the audio latch before the
$FA == 1 request test. With either condition true, $F2F1 tests the active
tone; only a newly loaded tone clears the buffered noise effect at $F306. -/
namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Plan

private def nz : Abs.VS := .set (((List.range 255).map fun i => (i+1).toUInt8))

/-- request=true selects the $FA=1 entry. Otherwise the latch is nonzero.
fresh=true selects an empty tone buffer and a nonzero request. -/
def toneSpec (request fresh : Bool) : Spec where
  site := 0x80E4
  s := 0xFC
  depth := 6
  pre := []
  cases := [[(0x770, .set [1]), (0x7B2, if fresh then .set [0] else nz)] ++
    (if request then [(0xFA,.set [1]), (0x7C6,.set [0])] else [(0x7C6,nz)] ++ (if fresh then [(0xFA,nz)] else []))]
  post := some [if fresh then [(0xF3,.set [0])] else []]
  text := "entry 80E4 FC\nnes\nexit 80E7\ntrack 1e0 1ff\ntrack f3\ntrack fa\ntrack 7c6\ntrack 7b2\ntrack 770\ncell 770 1\ncell 7b2 " ++
    (if fresh then "0\n" else "1-ff\n") ++
    (if request then "cell fa 1\ncell 7c6 0\n" else "cell 7c6 1-ff\n" ++ (if fresh then "cell fa 1-ff\n" else "")) ++
    (if fresh then "" else "prot f3 f3\n") ++
    "prot f4 f6\nprot fb fc\nprot 7bf 7bf\nprot 7c1 7c1\nprot 7c5 7c5\nprot 7c7 7c7\nprot 7b1 7b1\n" ++
    "\n".intercalate ((spec_sound.text.splitOn "\n").filter (·.startsWith "p "))
  dom := spec_sound.dom

private theorem toneChecks : [false,true].all (fun r => [false,true].all fun f =>
    (toneSpec r f).check && ((if f then cells_sound.erase 0xF3 else cells_sound).all (outL (toneSpec r f)))) = true :=
  by native_decide

private theorem nz_mem (v : UInt8) : nz.mem v = true ↔ v ≠ 0 :=
  OkInv.u8_all (P := fun v => nz.mem v = true ↔ v ≠ 0) (by native_decide) v

private theorem resetSound {r y : Ram} (before : c_sound r = true) (f3 : y 0xF3 = 0)
    (h : ∀ a ∈ cells_sound.erase 0xF3, y a = r a) : c_sound y = true := by
  have z : rd y 0xF3 = 0 := by change ((y 0xF3).toNat : Int) = 0; rw [f3]; rfl
  simp only [c_sound, b_sound_ok, Bool.and_eq_true] at before
  simp (disch := decide) only [c_sound,b_sound_ok,rd_congr h,z,
    show (band 0 3 != 2) = true by decide, Bool.true_or, Bool.true_and, Bool.and_eq_true]
  exact ⟨before.1.2, before.2⟩

/-- Every return down the pause audio dispatch preserves the relational sound clause,
including pending music requests, all tone countdowns and arbitrary input devices. -/
theorem tone_sound_seg :
    SegOk (fun c => At 0x80E4 0xFC c ∧ c.p.ram 0x770 = 1 ∧
      (c.p.ram 0x7C6 ≠ 0 ∨ c.p.ram 0xFA = 1) ∧ c_sound c.p.ram = true)
      spec_sound.Dom 0x80E7 (fun _ e => At 0x80E7 0xFC e ∧ c_sound e.p.ram = true) := by
  intro δ _ t ht k hk
  by_cases drained : PausedAudio t.p.ram
  · obtain ⟨hb,hg,q⟩ := drained_sound_seg δ t ⟨ht.1,drained⟩ k hk
    exact ⟨hb,hg,fun hit => ⟨(q hit).1,(q hit).2.1.trans ht.2.2.2⟩⟩
  let req := decide (t.p.ram 0x7C6 = 0)
  let fresh := decide (t.p.ram 0x7B2 = 0)
  have mode : t.p.ram 0x770 = 1 := ht.2.1
  have pre : (toneSpec req fresh).P t.p.ram := by
    by_cases l : t.p.ram 0x7C6 = 0
    · have fa : t.p.ram 0xFA = 1 := ht.2.2.1.resolve_left (fun ne => ne l)
      by_cases b : t.p.ram 0x7B2 = 0 <;>
        (simp [Spec.P,Spec.alts,toneSpec,req,fresh,l,b]; rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp_all [mem_set1,nz_mem])
    · by_cases b : t.p.ram 0x7B2 = 0
      · have fa : t.p.ram 0xFA ≠ 0 := fun z => drained ⟨l,b,z⟩
        (simp [Spec.P,Spec.alts,toneSpec,req,fresh,l,b]; rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp_all [mem_set1,nz_mem])
      · (simp [Spec.P,Spec.alts,toneSpec,req,fresh,l,b]; rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp_all [mem_set1,nz_mem])
  have all (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  obtain ⟨chk,keep⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp toneChecks req (all req)) fresh (all fresh))
  obtain ⟨hb,hg,q⟩ := segOk_of_check (toneSpec req fresh) chk δ t ⟨ht.1, ⟨rfl,rfl,rfl⟩, pre⟩ k hk
  refine ⟨hb,hg,fun hit => ?_⟩
  obtain ⟨atEnd,post,fr⟩ := q hit
  refine ⟨atEnd, ?_⟩
  by_cases b : fresh = true
  · have z : (Mach.run k t).p.ram 0xF3 = 0 := q_val post (by simp [Spec.qalts,toneSpec,b])
    apply resetSound ht.2.2.2 z
    intro a ha
    apply frame_of_outL fr
    apply List.all_eq_true.mp keep
    simpa [b] using ha
  · have eq := keep_of_congr (fun _ _ h => c_sound_congr h) (by simpa [b] using keep) fr
    exact eq.trans ht.2.2.2

#print axioms tone_sound_seg
end Smb.Sim.Leaf.Ok
