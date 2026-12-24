import Smb.Sim.Leaf.PausedOkDefs
import Smb.Sim.Leaf.OkMid
import Smb.Sim.Leaf.OkKeep
import Smb.Sim.HandlerRun
import Smb.Sim.EntryPrologueSuffix
import Smb.Sim.PauseSeg
import Smb.Sim.TimersSeg

namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Model.Play Smb.Sim.Leaf Smb.Plan

/-- Read equality sufficient to restore the entire entry-only part in play. -/
theorem paused_okRam_of_mid {dp : DemoP} {x y : Ram} (hx : OkRam dp x) (hp : d_play x = true)
    (hm : OkPlayMid y) (h : ∀ a ∈ cells_page, y a = x a) : OkRam dp y := by
  have hy : d_play y = true := by
    change (rd y 1904 == 1 && rd y 1906 == 3) = true
    rw [rd_congr h (by decide : cells_page.contains _ = true),
        rd_congr h (by decide : cells_page.contains _ = true)]
    exact hp
  have pg : c_page x = true := by
    simp only [OkRam, okRamB, Bool.and_eq_true] at hx
    simp only [hx]
  have parts := (page_iff_parts y).mp ((c_page_congr h).trans pg)
  exact (okRam_iff_playMid hy).2 ⟨hm, parts.2.2.2⟩

theorem paused_clauses_congr {cs : List PausedClause} {x y : Ram} {good : UInt16 → Bool}
    (check : cs.all (fun c => c.cells.all good) = true) (h : ∀ a, good a = true → y a = x a) :
    clausesHold cs y = clausesHold cs x := by
  apply Bool.eq_iff_iff.mpr
  simp only [clausesHold, List.all_eq_true]
  have eq (c : PausedClause) (hc : c ∈ cs) : c.test y = c.test x :=
    c.congr fun a ha => h a (List.all_eq_true.mp (List.all_eq_true.mp check c hc) a ha)
  exact ⟨fun H c hc => (eq c hc) ▸ H c hc, fun H c hc => (eq c hc).symm ▸ H c hc⟩

def pausedLeaves : List Spec := [spec_sh1, EntryPrologue.suffixSpec, spec_initScroll, spec_sh2a, spec_sh2b, spec_sh3a,
  spec_sh3b, spec_sound, spec_joypads, spec_topScore, spec_spr1, spec_sprT1]

/-- The static clauses shared by the paused shell leaves, including the entire page clause. -/
theorem paused_leaf_stable {L : Spec} (hl : L ∈ pausedLeaves) :
    LeafKeeps (fun r => clausesHold stablePaused r = true) L := by
  intro x y hx _ fr
  have check : pausedLeaves.all (fun s => stablePaused.all (fun c => c.cells.all (outL s))) = true := by
    native_decide
  exact (paused_clauses_congr (List.all_eq_true.mp check L hl) (fun _ ha => frame_of_outL fr ha)).trans hx

/-- The committed-buffer reader's actual RAM footprint. -/
theorem paused_reader_stable {x y : Ram} (fr : ∀ a, a < 0x800 → Reader.usF a = false →
    ¬ stackArea 0xFC 5 a → y a = x a) :
    clausesHold stablePaused y = clausesHold stablePaused x := by
  let good := fun (a : UInt16) => decide (a < 0x800) && !Reader.usF a && !stackB 0xFC 5 a
  apply paused_clauses_congr (good := good) (by native_decide)
  intro a ha
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha
  exact fr a ha.1.1 ha.1.2 (fun hs => by have := (stackB_iff _ _ _).2 hs; simp_all)

private def debounceCell (a : UInt16) : Bool :=
  decide (a < 0x800) && !(a < 8 || (0x180 ≤ a && a ≤ 0x1FC) || a == 0x777 || (0x7A7 ≤ a && a ≤ 0x7AD))

private theorem debounce_ok {dp : DemoP} {x y : Ram} (hx : OkRam dp x) (hp : d_play x = true)
    (h : ∀ a, debounceCell a = true → y a = x a) : OkRam dp y := by
  have eq1 := paused_clauses_congr (cs := stablePaused) (good := debounceCell) (by native_decide) h
  have eq2 := paused_clauses_congr (cs := touchedPaused) (good := debounceCell) (by native_decide) h
  obtain ⟨s,t,w,_⟩ := okRam_iff_pausedClauses.mp hx
  have mode : d_mo y = 1 := by
    have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp).1
    change ((y 0x770).toNat : Int) = 1
    rw [h _ (by decide)]
    exact e
  have sel : d_titleCopy y = d_titleCopy x := by
    change (((y 0x773).toNat : Int) == 5) = _
    rw [h _ (by decide)]; rfl
  have hu : c_uploadMode x = true := by
    simp only [OkRam, okRamB, Bool.and_eq_true] at hx
    simp only [hx]
  have nt : d_titleCopy x = false := by
    by_cases e : rd x 1907 = 5
    · simp [c_uploadMode, hp, e] at hu
    · simp [d_titleCopy, e]
  exact okRam_iff_pausedClauses.mpr ⟨eq1.trans s, eq2.trans t,
    by simp [c_titleWalk, sel, nt], by simp [c_demoT, mode]⟩

private theorem debounce_facts {a : UInt16} (h : debounceCell a = true) :
    ¬ Junk a ∧ (a == 0x1FB) = false ∧ (a == 0x1FC) = false ∧ (a == 0x777) = false ∧
    (a == 0) = false ∧ (a == 0x7A7) = false ∧ (a == 0x7A8) = false ∧
    (a == 0x7A9) = false ∧ (a == 0x7AA) = false ∧ (a == 0x7AB) = false ∧
    (a == 0x7AC) = false ∧ (a == 0x7AD) = false := by
  simp only [debounceCell, Junk] at *
  bv_decide

theorem debounce_pause_ok {dp : DemoP} {x y : Ram} (hx : OkRam dp x) (hp : d_play x = true)
    (timer : x 0x777 ≠ 0) (post : Agree Junk y (pauseSt x)) : OkRam dp y := by
  apply debounce_ok hx hp
  intro a ha
  obtain ⟨nj,fb,fc,tm,_⟩ := debounce_facts ha
  rw [post a nj]
  simp [pauseSt, pauseApply, fb, fc, tm, timer]

theorem paused_timers_ok {dp : DemoP} {x y : Ram} (hx : OkRam dp x) (hp : d_play x = true)
    (pause : paused x = true) (post : Agree Junk y (timersApply x)) : OkRam dp y := by
  apply debounce_ok hx hp
  intro a ha
  obtain ⟨nj,_,_,_,z,h7,h8,h9,hA,hB,hC,hD⟩ := debounce_facts ha
  rw [post a nj]
  simp only [paused] at pause
  simp only [timersApply, pause, Bool.cond_true, rotApply, z,h7,h8,h9,hA,hB,hC,hD,Bool.cond_false]

theorem play_okRam_of_low {dp : DemoP} {x y : Ram} (hx : OkRam dp x) (hp : d_play x = true)
    (h : ∀ a : UInt16, a < 0x800 → y a = x a) : OkRam dp y :=
  debounce_ok hx hp fun a ha => h a (of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1)

theorem debounce_pause_seg {dp : DemoP} :
    SegOk (fun c => At 0x80EA 0xFC c ∧ OkRam dp c.p.ram ∧ d_play c.p.ram = true ∧ c.p.ram 0x777 ≠ 0)
      (fun a => !(tabPS.at a).isEmpty) 0x80ED (fun _ e => At 0x80ED 0xFC e ∧ OkRam dp e.p.ram) := by
  intro δ _ t ht k hk
  obtain ⟨hb,hg,hq⟩ := pause_seg δ t ⟨ht.1,trivial⟩ k hk
  exact ⟨hb,hg,fun hit => ⟨(hq hit).1, debounce_pause_ok ht.2.1 ht.2.2.1 ht.2.2.2 (hq hit).2.1⟩⟩

theorem paused_timers_seg {dp : DemoP} :
    SegOk (fun c => At 0x80F0 0xFC c ∧ OkRam dp c.p.ram ∧ d_play c.p.ram = true ∧ paused c.p.ram = true)
      (fun a => !(tabTM.at a).isEmpty) 0x8138 (fun _ e => At 0x8138 0xFC e ∧ OkRam dp e.p.ram) := by
  intro δ _ t ht k hk
  obtain ⟨hb,hg,hq⟩ := timers_seg δ t ⟨ht.1,trivial⟩ k hk
  exact ⟨hb,hg,fun hit => ⟨(hq hit).1, paused_timers_ok ht.2.1 ht.2.2.1 ht.2.2.2 (hq hit).2.1⟩⟩

#print axioms paused_okRam_of_mid
#print axioms paused_leaf_stable
#print axioms paused_reader_stable
#print axioms debounce_pause_seg
#print axioms paused_timers_seg
end Smb.Sim.Leaf.Ok
