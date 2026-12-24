import Smb.Sim.Leaf.PausedOkSound

namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Model.Play Smb.Plan

/-- The pause sound latch is on and both its effect and queue bytes have drained. -/
def PausedAudio (r : Ram) : Prop := r 0x7C6 ≠ 0 ∧ r 0x7B2 = 0 ∧ r 0xFA = 0

private def nonzero : Abs.VS := .set ((List.range 255).map fun i => (i+1).toUInt8)

/-- The early exit of SoundEngine branches from $F2F5 to $F35D. $FA is cleared
again, and neither the music nor flame subsystem runs. -/
def drainedSound : Spec where
  site := 0x80E4
  s := 0xFC
  depth := 0
  pre := [(0x7B2, .set [0]), (0xFA, .set [0])]
  cases := [[(0x7C6, nonzero)]]
  post := some [[]]
  text := "entry 80E4 FC\nnes\nexit 80E7\ntrack 7c6\ntrack 7b2\ntrack 1fb 1fc\ntrack fa\ncell 7c6 1-ff\ncell 7b2 0\ncell fa 0\n" ++
    "prot 0 f9\nprot fb fc\nprot 100 1fa\nprot 1fd 7bf\nprot 7c1 7ff\n" ++
    "\n".intercalate ((spec_sound.text.splitOn "\n").filter (·.startsWith "p "))
  dom := spec_sound.dom

theorem drainedSound_checked : drainedSound.check = true := by native_decide

private theorem nz_iff (v : UInt8) : nonzero.mem v = true ↔ v ≠ 0 :=
  OkInv.u8_all (P := fun v => nonzero.mem v = true ↔ v ≠ 0) (by native_decide) v

private theorem drained_pre {r : Ram} : drainedSound.P r ↔ PausedAudio r := by
  simp [Spec.P, Spec.alts, drainedSound, PausedAudio, nz_iff, mem_set1, and_assoc, and_left_comm, and_comm]

/-- Machine-level preservation from $80E4 to $80E7, including every prefix's safety
and restoration of the audio guard needed to take this branch on a subsequent frame. -/
theorem drained_sound_seg :
    SegOk (fun c => At 0x80E4 0xFC c ∧ PausedAudio c.p.ram) spec_sound.Dom 0x80E7
      (fun c e => At 0x80E7 0xFC e ∧ c_sound e.p.ram = c_sound c.p.ram ∧ PausedAudio e.p.ram) := by
  intro δ _ t ht k hk
  obtain ⟨bad,good,post⟩ := segOk_of_check drainedSound drainedSound_checked δ t
    ⟨ht.1, ⟨rfl,rfl,rfl⟩, drained_pre.mpr ht.2⟩ k hk
  refine ⟨bad,good,fun hit => ?_⟩
  obtain ⟨hat,hq,hfr⟩ := post hit
  have latch := frame_of_outL hfr (by native_decide : outL drainedSound 0x7C6 = true)
  have drain : (Plan.Mach.run k t).core.p.ram 0x7B2 = 0 ∧ (Plan.Mach.run k t).core.p.ram 0xFA = 0 := by
    simpa [Spec.Q, Spec.qalts, drainedSound, mem_set1] using hq
  exact ⟨hat,keep_of_congr (fun _ _ hh => c_sound_congr hh)
    (by native_decide : cells_sound.all (outL drainedSound) = true) hfr, latch ▸ ht.2.1, drain⟩

theorem drained_sound_ok_seg {dp : DemoP} :
    SegOk (fun c => At 0x80E4 0xFC c ∧ d_play c.p.ram = true ∧ OkRam dp c.p.ram ∧ PausedAudio c.p.ram)
      spec_sound.Dom 0x80E7 (fun _ e => At 0x80E7 0xFC e ∧ OkRam dp e.p.ram ∧ PausedAudio e.p.ram) := by
  intro δ _ t ht k hk
  obtain ⟨hb,hg,hq⟩ := drained_sound_seg δ t ⟨ht.1,ht.2.2.2⟩ k hk
  have full := (sound_seg_ok_iff δ t ⟨ht.1,ht.2.1,ht.2.2.1⟩ k hk).2.2
  exact ⟨hb,hg,fun hit => ⟨(hq hit).1, (full hit).2.mpr
    ((hq hit).2.1.trans (okRam_iff_soundFrame.mp ht.2.2.1).2.1), (hq hit).2.2⟩⟩

#print axioms drained_sound_ok_seg
end Smb.Sim.Leaf.Ok
