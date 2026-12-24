import Smb.Sim.Leaf.PausedOkSongs
import Smb.Sim.Leaf.PausedOkMusicRun
import Smb.Model.Game.RelStep

namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Model.Play Smb.Plan

private def asCells (row : List (UInt16 × UInt8)) : List (UInt16 × Abs.VS) :=
  row.map fun p => (p.1,.set [p.2])

private theorem asCells_iff (r : Ram) (row : List (UInt16 × UInt8)) :
    (∀ q ∈ asCells row, q.2.mem (r q.1) = true) ↔ (∀ p ∈ row, r p.1 = p.2) := by
  simp only [asCells, List.forall_mem_map,mem_set1]

private def rowRam (row : List (UInt16 × UInt8)) (v : UInt8) (a : UInt16) : UInt8 :=
  if a = 0x7BF then v else ((row.find? (fun p => p.1 == a)).map Prod.snd).getD 0

private def validRow (row : List (UInt16 × UInt8)) : Bool :=
  (cells_sound.all fun a => a == 0x7BF || row.any fun p => p.1 == a && rowRam row 0 a == p.2) &&
  ((List.range 256).all fun n => c_sound (rowRam row n.toUInt8))

private theorem row_sound {row : List (UInt16 × UInt8)} (h : validRow row = true)
    {r : Ram} (vals : ∀ p ∈ row, r p.1 = p.2) : c_sound r = true := by
  obtain ⟨cover,good⟩ := Bool.and_eq_true_iff.mp h
  let v := r 0x7BF
  have eq : ∀ a ∈ cells_sound, r a = rowRam row v a := by
    intro a ha
    have hc := List.all_eq_true.mp cover a ha
    by_cases isFlame : a = 0x7BF
    · subst a; simp [rowRam,v]
    · simp only [beq_eq_false_iff_ne.mpr isFlame, Bool.false_or, List.any_eq_true] at hc
      obtain ⟨⟨i,val⟩,mem,ok⟩ := hc
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,same⟩ := ok
      rw [vals _ mem, ← same]
      simp [rowRam,isFlame]
  rw [c_sound_congr eq]
  simpa using List.all_eq_true.mp good v.toNat (List.mem_range.mpr v.toNat_lt)

private theorem valid_songs : songs.all (fun s => validRow (songInput s) && validRow (songNext s)) = true := by
  native_decide

/-- All input values outside the listed sound fields are arbitrary, including the
square-channel queues, all four countdowns, and the melody cursor. -/
theorem song_sound_seg (s : PlaySong) :
    SegOk (fun c => At 0x80E4 0xFC c ∧ SongAt s c.p.ram) spec_sound.Dom 0x80E7
      (fun _ e => At 0x80E7 0xFC e ∧ c_sound e.p.ram = true) := by
  intro δ _ t ht k hk
  have mem : s ∈ songs := by cases s <;> decide
  have pre : (songSpec s).P t.p.ram := by
    refine ⟨_, List.mem_cons_self, ?_⟩
    exact (asCells_iff _ _).mpr ht.2
  obtain ⟨hb,hg,post⟩ := segOk_of_check (songSpec s) (List.all_eq_true.mp songChecks s mem) δ t
    ⟨ht.1,⟨rfl,rfl,rfl⟩,pre⟩ k hk
  refine ⟨hb,hg,fun hit => ?_⟩
  obtain ⟨atEnd,⟨cs,hcs,hv⟩,_⟩ := post hit
  change cs ∈ [asCells (songInput s), asCells (songNext s)] at hcs
  change ∀ q ∈ cs, q.2.mem ((Mach.run k t).p.ram q.1) = true at hv
  have valid := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid_songs s mem)
  simp only [List.mem_cons, List.not_mem_nil,or_false] at hcs
  rcases hcs with rfl | rfl
  · exact ⟨atEnd,row_sound valid.1 ((asCells_iff _ _).mp hv)⟩
  · exact ⟨atEnd,row_sound valid.2 ((asCells_iff _ _).mp hv)⟩

/-- The second pad can take any value. A fresh Start from normal play installs
the pause audio request for the following call to SoundEngine. -/
theorem firstStart_audio {r : Ram} (j k : UInt8) (mode : r 0x770 = 1) (task : r 0x772 = 3)
    (status : r 0x776 = 0) (timer : r 0x777 = 0) (press : j &&& 0x10 ≠ 0) :
    let p := Smb.Model.Game.afterPause r j k
    p 0xFA = 1 ∧ p 0x776 = 0x81 ∧ p 0x777 = 0x2B := by
  simp [Smb.Model.Game.afterPause, pauseSt,pauseApply,pauseOn,Ram.set,mode,task,status,timer,press]

#print axioms song_sound_seg
#print axioms firstStart_audio
end Smb.Sim.Leaf.Ok
