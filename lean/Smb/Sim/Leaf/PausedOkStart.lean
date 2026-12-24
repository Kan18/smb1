import Smb.Sim.Leaf.PausedOkSongRun

namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Model.Play Smb.Plan

set_option maxRecDepth 8192

private def keepCell (a : UInt16) : Bool :=
  !(a < 8 || (0x180 ≤ a && a ≤ 0x1FC) || a == 0xFA || a == 0x776 || a == 0x777)

private theorem otherByte {x y : Ram} (post : Agree Junk y (pauseSt x)) {a : UInt16}
    (h : keepCell a = true) : y a = x a := by
  have facts : ¬ Junk a ∧ (a == 0x1FB) = false ∧ (a == 0x1FC) = false ∧
      a ≠ 0x776 ∧ a ≠ 0x777 ∧ a ≠ 0xFA := by
    simp only [keepCell,Junk] at *
    bv_decide
  rw [post a facts.1]
  simp only [pauseSt,facts.2.1,facts.2.2.1,Bool.cond_false]
  obtain ⟨h1,h2,h3⟩ := facts.2.2.2
  exact pauseApply_out h1 h2 h3 x

private theorem statusBits (x : Ram) :
    (pauseSt x 0x776) &&& 0x7E = x 0x776 &&& 0x7E := by
  simp only [pauseSt, pauseApply]
  bv_decide

private theorem statusBand (v : UInt8) : band (v.toNat : Int) 126 = ((v &&& 0x7E).toNat : Int) :=
  OkInv.u8_all (P := fun v => band (v.toNat : Int) 126 = ((v &&& 0x7E).toNat : Int)) (by native_decide) v

/-- All controller outcomes of PauseRoutine in normal play. A fresh Start changes
the status and queue, yet the only affected static Ok clause reads bits 1–6. -/
theorem play_pause_ok {dp : DemoP} {x y : Ram} (hx : OkRam dp x) (play : d_play x = true)
    (post : Agree Junk y (pauseSt x)) : OkRam dp y := by
  have fixed := @otherByte x y post
  have m : d_mo x = 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp play).1
  have m' : d_mo y = 1 := by
    change ((y 0x770).toNat : Int) = 1; rw [fixed (by decide)]; exact m
  obtain ⟨stable,touched,_,_⟩ := okRam_iff_pausedClauses.mp hx
  have old : c_titleIdle x = true ∧ c_uploadMode x = true := by
    simp only [OkRam,okRamB,Bool.and_eq_true] at hx; simp only [hx,and_self]
  have keepTitle : c_titleIdle y = true := by
    have v := old.1
    simp [c_titleIdle,m] at v
    simp [c_titleIdle,m']
    change band ((y 0x776).toNat : Int) 126 = 0
    rw [statusBand,post _ (by unfold Junk; decide),statusBits,← statusBand]
    exact v
  have noCopy : d_titleCopy y = false := by
    change (((y 0x773).toNat : Int) == 5) = false
    rw [fixed (by decide)]
    by_cases e : rd x 1907 = 5
    · have u := old.2; simp [c_uploadMode, play,e] at u
    · exact beq_eq_false_iff_ne.mpr e
  let failed := stablePaused.filter fun c => !(c.cells.all keepCell)
  have onlyTitle : failed.map PausedClause.test = [c_titleIdle] := by rfl
  have same : clausesHold stablePaused y = true := by
    apply List.all_eq_true.mpr
    intro row hr
    by_cases check : row.cells.all keepCell = true
    · rw [row.congr (x := y) (y := x) (fun a ha => fixed (List.all_eq_true.mp check a ha))]
      exact List.all_eq_true.mp stable row hr
    · have mem : row ∈ failed := List.mem_filter.mpr ⟨hr,by simpa using check⟩
      have h := List.mem_map_of_mem (f := PausedClause.test) mem
      rw [onlyTitle, List.mem_singleton] at h
      rw [h]; exact keepTitle
  exact okRam_iff_pausedClauses.mpr ⟨same,
    (paused_clauses_congr (cs := touchedPaused) (good := keepCell) (by native_decide) (fun _ => fixed)).trans touched,
    by simp [c_titleWalk,noCopy], by simp [c_demoT,m']⟩

/-- On a fresh Start, the actual $80ED RAM carries the pause request and the
complete RAM invariant. No restriction on the other bits of the pad. -/
theorem firstStart_seg {dp : DemoP} :
    SegOk (fun c => At 0x80EA 0xFC c ∧ OkRam dp c.p.ram ∧ d_play c.p.ram = true ∧
      c.p.ram 0x776 = 0 ∧ c.p.ram 0x777 = 0 ∧ c.p.ram 0x6FC &&& 0x10 ≠ 0)
      (fun a => !(tabPS.at a).isEmpty) 0x80ED (fun _ e => At 0x80ED 0xFC e ∧
        OkRam dp e.p.ram ∧ e.p.ram 0xFA = 1 ∧ e.p.ram 0x776 = 0x81 ∧ e.p.ram 0x777 = 0x2B) := by
  intro δ _ t ht k hk
  obtain ⟨atStart,ok,play,status,timer,press⟩ := ht
  obtain ⟨hb,hg,q⟩ := pause_seg δ t ⟨atStart,trivial⟩ k hk
  refine ⟨hb,hg,fun hit => ?_⟩
  obtain ⟨atEnd,fr,_⟩ := q hit
  have on : pauseOn t.core.p.ram = true := by
    obtain ⟨m,task⟩ := Bool.and_eq_true_iff.mp play
    change (((t.p.ram 0x770).toNat : Int) == 1) = true at m
    change (((t.p.ram 0x772).toNat : Int) == 3) = true at task
    simp only [beq_iff_eq] at m task
    have hm : t.p.ram 0x770 = 1 := UInt8.toNat_inj.mp (by change _ = 1; omega)
    have ht : t.p.ram 0x772 = 3 := UInt8.toNat_inj.mp (by change _ = 3; omega)
    change pauseOn t.p.ram = true
    simp [pauseOn,hm,ht]
  exact ⟨atEnd,play_pause_ok ok play fr,by rw [fr _ (by unfold Junk; decide)]; simp [pauseSt,pauseApply,on,status,timer,press],
    by rw [fr _ (by unfold Junk; decide)]; simp [pauseSt,pauseApply,on,status,timer,press],
    by rw [fr _ (by unfold Junk; decide)]; simp [pauseSt,pauseApply,on,status,timer,press]⟩

#print axioms firstStart_seg
end Smb.Sim.Leaf.Ok
