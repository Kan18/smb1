import Smb.Sim.Leaf.PausedOkStart
import Smb.Sim.Leaf.PausedOkRequestRun

namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Plan

/-- The audio states for which the actual call has a closed sound postcondition.
Only entry bytes from SoundEngine are involved in choosing the branch. -/
def SoundRows (r : Ram) : Prop :=
  (r 0x7C6 ≠ 0 ∨ r 0xFA = 1) ∨ ContinuingMusic r ∨ (∃ s, SongAt s r) ∨ FreshMusic r

def soundRowCells : List UInt16 :=
  [0x770,0x7C6,0xFA,0xFB,0xFC,0xFD,0xF3,0xF4,0xF5,0xF6,0x7B1,0x7B4,0x7C1,0x7C5,0x7C7]

theorem soundRows_congr {r y : Ram} (h : ∀ a ∈ soundRowCells, y a = r a) :
    SoundRows y ↔ SoundRows r := by
  have each : ∀ s : PlaySong, (songInput s ++ [(0x770,1),(0x7C6,0),(0xFA,0),(0xFD,0)]).all
      (fun p => soundRowCells.contains p.1) = true := by intro s; cases s <;> native_decide
  have song (s : PlaySong) : SongAt s y ↔ SongAt s r := by
    unfold SongAt
    apply forall_congr'
    intro p
    apply forall_congr'
    intro mem
    rw [h _ (List.contains_iff_mem.mp (List.all_eq_true.mp (each s) p mem))]
  simp (disch := decide) only [SoundRows,ContinuingMusic,FreshMusic,h,song]

/-- The sound-only interface used after the upload has changed the physical buffers. -/
theorem soundRows_return :
    SegOk (fun c => At 0x80E4 0xFC c ∧ c.p.ram 0x770 = 1 ∧ c_sound c.p.ram = true ∧ spec_sound.P c.p.ram ∧ SoundRows c.p.ram)
      spec_sound.Dom 0x80E7 (fun _ e => At 0x80E7 0xFC e ∧ c_sound e.p.ram = true) := by
  intro δ _ t ht k hk
  obtain ⟨atStart,mode,sound,pre,tone | sustained | ⟨s,hs⟩ | fresh⟩ := ht
  · exact tone_sound_seg δ t ⟨atStart,mode,tone,sound⟩ k hk
  · obtain ⟨hb,hg,q⟩ := continuing_sound_seg δ t ⟨atStart,sustained⟩ k hk
    exact ⟨hb,hg,fun hit => ⟨(q hit).1,(q hit).2.trans sound⟩⟩
  · exact song_sound_seg s δ t ⟨atStart,hs⟩ k hk
  · exact fresh_sound_seg δ t ⟨atStart,fresh,pre⟩ k hk

/-- All checked audio branches on the real call from the complete play certificate. -/
theorem soundRows_seg {dp : DemoP} :
    SegOk (fun c => At 0x80E4 0xFC c ∧ d_play c.p.ram = true ∧ OkRam dp c.p.ram ∧ SoundRows c.p.ram)
      spec_sound.Dom 0x80E7 (fun _ e => At 0x80E7 0xFC e ∧ OkRam dp e.p.ram) := by
  intro δ _ t ht k hk
  obtain ⟨atStart,play,ok,rows⟩ := ht
  have sound := (okRam_iff_soundFrame.mp ok).2.1
  have m := beq_iff_eq.mp (Bool.and_eq_true_iff.mp play).1
  change ((t.core.p.ram 0x770).toNat : Int) = 1 at m
  have mode : t.core.p.ram 0x770 = 1 := UInt8.toNat_inj.mp (by change _ = 1; omega)
  obtain ⟨hb,hg,q⟩ := sound_seg_ok_iff δ t ⟨atStart,play,ok⟩ k hk
  have ret := (soundRows_return δ t ⟨atStart,mode,sound,OkInv.ok_sound ok,rows⟩ k hk).2.2
  exact ⟨hb,hg,fun hit => ⟨(q hit).1,(q hit).2.mpr (ret hit).2⟩⟩

#print axioms soundRows_congr
#print axioms soundRows_seg
end Smb.Sim.Leaf.Ok
