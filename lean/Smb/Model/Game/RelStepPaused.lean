import Smb.Model.Game.RelStep
import Smb.Sim.ChainCase

/-! # Paused wide-handler outcomes from arbitrary concrete RAM and both controllers -/
namespace Smb.Model.Game
open Smb.Plan Smb.Model.Play Smb.Sim

private theorem padRep_start (r : Ram) (j k : UInt8) :
    (padRep r j k).1 &&& 0x10 = j &&& 0x10 := by
  by_cases h : r 0x753 = 0 <;> simp [padRep,h, UInt8.and_assoc]

private theorem pause_control (r : Ram) (j k : UInt8) (a : UInt16)
    (ha : a = 0x770 ∨ a = 0x772 ∨ a = 0x1B) : afterPause r j k a = r a := by
  rcases ha with rfl | rfl | rfl <;> simp [afterPause, pauseSt,pauseApply,Ram.set]

private theorem track_pause (r : Ram) (j k : UInt8) (a : UInt16) :
    track (afterPause r j k) a = track r a := by
  simp only [track, pause_control r j k _ (Or.inl rfl),
    pause_control r j k _ (Or.inr (Or.inl rfl)), pause_control r j k _ (Or.inr (Or.inr rfl))]

private theorem pause_byte {r : Ram} {g : Game} (hg : g.ram = canon r) (j k : UInt8)
    {a : UInt16} (ha : track r a = true) :
    afterPause (toRam g) (padRep (toRam g) j k).1 (padRep (toRam g) j k).2 a =
    afterPause r j k a := by
  have n1 : a ≠ 0x6FC := by rintro rfl; simp [track,joyCell] at ha
  have n2 : a ≠ 0x6FD := by rintro rfl; simp [track,joyCell] at ha
  have eq (b : UInt16) (hb : b ∈ ([0x770,0x772,0x753,0x776,0x777,0x75F,0x75C] : List UInt16)) :=
    toRam_eq_of_canon hg (track_common _ b hb)
  simp [afterPause, pauseSt, pauseApply, pauseOn, Ram.set, n1, n2, padRep_start,
    eq 0x770 (by decide), eq 0x772 (by decide), eq 0x776 (by decide), eq 0x777 (by decide),
    toRam_eq_of_canon hg ha]

/-- The real entry exit guard transfers to the chosen model input, including
a prefix of length zero or Start from the inactive controller. -/
theorem exit_of_entry_guard {w : WideRows} {c : Plan.Core} {g : Game} (hg : Abs c g)
    (j k : UInt8) (hx : exitReady c.p.ram (afterPause c.p.ram j k) = true) :
    Outcome.exit ∈ relStep w g (activeByte (toRam g) j k) := by
  apply exit_mem_iff.mpr
  refine ⟨_, padRep_mem _ _ _, ?_⟩
  have eq (a : UInt16) (h : a ∈ ([0x770,0x772,0x753,0x776,0x777,0x75F,0x75C] : List UInt16)) :=
    hg.toRam_eq (track_common _ a h)
  have status := pause_byte hg.1 j k (track_common _ 0x776 (by decide))
  simp only [exitReady,leftRam,paused,status,eq 0x770 (by decide),eq 0x772 (by decide),
    eq 0x75F (by decide),eq 0x75C (by decide)] at hx ⊢
  by_cases m : c.p.ram 0x770 = 1 <;> by_cases t : c.p.ram 0x772 = 3
  all_goals try solve | simp [m,t] at hx ⊢ <;> exact hx
  have routine := hg.toRam_eq (a := 0x0E) (by simp [track,m,t]; decide)
  have flagTask := hg.toRam_eq (a := 0x746) (by simp [track,m,t]; decide)
  simpa only [routine,flagTask] using hx

private theorem rot_model (r : Ram) {a : UInt16} (h : Mcell a = true) : rotApply r a = r a := by
  have ne (b : UInt16) (hb : Mcell b = false) : (a == b) = false := by
    apply beq_eq_false_iff_ne.mpr
    rintro rfl
    simp [hb] at h
  simp only [rotApply, ne 0 (by decide), ne 0x7A7 (by decide), ne 0x7A8 (by decide),
    ne 0x7A9 (by decide), ne 0x7AA (by decide), ne 0x7AB (by decide), ne 0x7AC (by decide),
    ne 0x7AD (by decide), Bool.cond_false]

private theorem timers_paused {p : Ram} (h : paused p = true) : AgreeM (timersApply p) p := by
  intro a ha
  simp only [paused] at h
  simp only [timersApply,h,Bool.cond_true,rot_model p ha]

private theorem tick_paused {p : Ram} (h : paused p = true) (e : Ext) : timersE e p = e := by
  have h₀ : p 0x776 &&& 1 ≠ 0 := by simpa [paused] using h
  cases e with
  | mk f u sf blocks =>
    cases sf with
    | none => rfl
    | some v => rcases v with ⟨s,y,t⟩; simp [timersE,timersRuns,h₀,tickE,tdec]

/-- The output of the real wide handler on a paused run gives a successor of
the relational model on canonical input. The two raw pad bytes are arbitrary. -/
theorem paused_wide_next {w : WideRows} {g : Game} {r : Ram} (hg : g.ram = canon r)
    (j k : UInt8) (hp : paused (afterPause r j k) = true) {o : Ram × Ext}
    (ho : o ∈ playStepW w.handler.full j k g.ext r) :
    canonicalOutcome (cost (toRam g)) o ∈ relStep w g (activeByte (toRam g) j k) := by
  let t := toRam g
  let d := padRep t j k
  let p := afterPause r j k
  let q := afterPause t d.1 d.2
  have hp' : paused q = true := by
    unfold paused
    rw [show q 0x776 = p 0x776 from pause_byte hg j k (track_common _ _ (by decide))]
    exact hp
  have post (v : Ram) (hv : paused v = true) : paused (timersApply v) = true := by
    simpa only [paused, timers_paused hv 0x776 (by decide)] using hv
  have hr : o = (timersApply p,g.ext) := by
    change o ∈ tailOutW _ g.ext (timersApply p) at ho
    simpa [tailOutW,post p hp] using ho
  have hc : canon (timersApply q) = canon (timersApply p) := by
    rw [canon_of_agreeM (timers_paused hp'), canon_of_agreeM (timers_paused hp)]
    apply Eq.symm
    apply canon_congr
    intro a ha
    exact (pause_byte hg j k ((track_pause r j k a) ▸ ha)).symm
  subst o
  have hm := wide_next_mem (w := w) (g := g) (padRep_mem t j k) false false
    (o := (timersApply q,g.ext)) (by
      change (_,_) ∈ tailOutW _ (timersE g.ext q) (timersApply q)
      simp [tailOutW,post q hp',tick_paused hp'])
  simpa only [canonicalOutcome,hc] using hm

/-- The handler endpoint at $8178 gives an actual next-entry description five
instructions later. Charge the cost of the concrete input, for either controller. -/
theorem paused_stage_next {δ : Type} [Device δ] (t : Mach δ) {c : Plan.Core} {g : Game}
    {w : WideRows} (hg : Abs c g) {j k : UInt8} (hp : paused (afterPause c.p.ram j k) = true)
    {o : Ram × Ext} (ho : o ∈ playStepW w.handler.full j k g.ext c.p.ram)
    {I : Ext → Ram → Prop} (st : Stage (I o.2) o.1 0x8178 0xFB t.core)
    (he : I o.2 t.p.ram → ExtRel t.p.ram o.2) (saved : ChainCase.SavedFrame t.p.ram) :
    Mach.Done t 5 ∧ ∃ g' b, Abs (enterCore (Mach.run 5 t).core) g' ∧
      Outcome.next g' (cost c.p.ram) ∈ relStep w g b := by
  obtain ⟨done_,_,_,_,_,_,ram,_,_,_⟩ := ChainCase.tail_next t st saved
  refine ⟨done_, ⟨canon o.1,o.2⟩,activeByte (toRam g) j k,?_,?_⟩
  · unfold Abs
    rw [ram]
    exact ⟨(canon_of_agreeM st.agree).symm, he st.inv⟩
  · rw [← hg.cost_eq]
    exact paused_wide_next hg.1 j k hp ho

#print axioms exit_of_entry_guard
#print axioms paused_stage_next
#print axioms paused_wide_next
end Smb.Model.Game
