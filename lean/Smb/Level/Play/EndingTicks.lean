import Smb.Level.Play.EndingPhaseWalk
import Smb.Level.Play.EndingPhaseHalt
import Smb.Level.Play.EndingPhaseEnd
import Smb.Level.Play.EndingPhasePay0
import Smb.Level.Play.EndingPhasePay1
import Smb.Level.Play.EndingPhasePay2
import Smb.Level.Play.EndingPhasePay3
import Smb.Level.Play.EndingPhasePay4
import Smb.Level.Play.EndingPhasePay5
import Smb.Level.Play.EndingPhasePayGone
import Smb.Level.Play.EndingPace
import Smb.Level.Play.Ending
import Smb.Level.Play.ClockPhased

/-!
# A frame of the ending is paused, or it moves `$77F`

From a state of `passing` with `$747` = 0. **`going_ticks`**: `$0E` is not 5 or 6, `$746` is 0 and the timer at 100 or more. **`arrived_ticks`**: `$0E` is 5 or 6 and
`$746` at most 4. A paused frame leaves the cells `ruhe` alone, the timer, `$746`, the slots and the waits `$796+k` among them. Behind a frame that is not paused `$747`
is still 0, or on his way it has just been set to `$FF`, and `$0E` is 9 to `$C` (`Struck0`). **`halted_ticks`**: what happens then, while `$747` is `$F5` or more.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- The frame is paused: `ruhe` stays. -/
def Rested (r r' : Ram) : Prop := ∀ a ∈ ruhe, r' a = r a
/-- The frame moves `$77F` and counts. -/
def Clicked (r r' : Ram) : Prop := r' 0x77F = phaseDown (r 0x77F) ∧ r' 0x09 = r 0x09 + 1

theorem rested_or {w : Follow} {es : List ((Ram → Ram → Prop) × Follow)} {r r' : Ram} (small : r 0x77F ≤ 0x14)
    (t : Trail resting ((fun r r' => r' = r, resting) :: (fun r r' => r' = r, resting) :: (loopJoint.eff, w) :: es) r r') :
    Rested r r' ∨ ∃ b, Clicked r b ∧ b 0x747 = r 0x747 ∧ b 0x0E = r 0x0E ∧ Trail w es b r' := by
  rcases t with t | ⟨a, b, s, e, t⟩
  · exact .inl t.1
  · have e : b = a := e
    subst e
    rcases t with t | ⟨a, b', s', e, t⟩
    · exact .inl fun i hi => (t.1 i hi).trans (s.1 i hi)
    have e : b' = a := e
    subst e
    replace s : ∀ i ∈ ruhe, b' i = r i := fun i hi => (s'.1 i hi).trans (s.1 i hi)
    rcases t with t | ⟨x, y, s2, ⟨z, e1, e2⟩, t⟩
    · exact .inl fun i hi => (t.1 i hi).trans (s i hi)
    · have e1 : Phasing x z := e1
      have e2 : Counted z y := e2
      have k {i : UInt16} (hi : i ∈ ruhe) : x i = r i := (s2.1 i hi).trans (s i hi)
      refine .inr ⟨y, ⟨?_, ?_⟩, ?_, ?_, t⟩
      · rw [e2.2 _ (by decide), e1.phase, k (by decide), phaseTick_eq small]
      · rw [e2.1, e1.same _ (by decide) (by decide), k (by decide)]
      · rw [e2.2 _ (by decide), e1.same _ (by decide) (by decide), k (by decide)]
      · rw [e2.2 _ (by decide), e1.same _ (by decide) (by decide), k (by decide)]

/-- What `$747` and `$0E` are behind a frame that starts with `$747` = 0: untouched, or just set by `SetPRout`. -/
def Struck0 (r : Ram) : Prop := r 0x747 = 0 ∨ r 0x747 = 0xFF ∧ r 0x0E ∈ hits

theorem hit_rest : ∀ j ∈ hitRest, (∀ a b, j.1.eff a b → (∀ i ∈ hitWatch.held, b i = a i) ∨ Struck hits a b) ∧ j.2 = hitWatch := by
  have same {a b : Ram} (h : b = a) : ∀ i ∈ hitWatch.held, b i = a i := fun _ _ => h ▸ rfl
  intro e he
  simp only [hitRest, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ e => .inl (same e), rfl⟩
  · exact ⟨fun _ _ e => .inl (same e), rfl⟩
  · exact ⟨fun _ _ e => .inr e, rfl⟩
  · refine ⟨fun a b e => .inl fun i hi => ?_, rfl⟩
    have e : TimeUp a b := e
    exact e.2 i (by revert i; decide) (by revert i; decide)
  · refine ⟨?_, rfl⟩
    rintro a b ⟨m, e, k⟩
    exact .inl fun i hi => (k.same _ (by revert i; decide) (by revert i; decide)).trans (e.2.2 _ (by revert i; decide) (by revert i; decide))
  · exact ⟨fun _ _ e => .inl (same e), rfl⟩

/-- What a cut behind the loop does to these cells. -/
theorem struck_step {a b : Ram} (h : (∀ i ∈ hitWatch.held, b i = a i) ∨ Struck hits a b) :
    b 0x77F = a 0x77F ∧ b 0x09 = a 0x09 ∧ (Struck0 a → Struck0 b) := by
  rcases h with h | h
  · exact ⟨h _ (by decide), h _ (by decide), by unfold Struck0; rw [h 0x747 (by decide), h 0x0E (by decide)]; exact id⟩
  · have o := h.2.2.2.2.1
    exact ⟨o _ (by decide) (by decide) (by decide) (by decide), o _ (by decide) (by decide) (by decide) (by decide), fun _ => .inr ⟨h.2.1, h.1⟩⟩

/-- Behind a cut at `SetPRout`, or another one after it. -/
theorem hit_keeps : ∀ (js : List (Joint passing × Follow)), (∀ j ∈ js, (∀ a b, j.1.eff a b → (∀ i ∈ hitWatch.held, b i = a i) ∨ Struck hits a b) ∧ j.2 = hitWatch) →
    ∀ {r r' : Ram}, Trail hitWatch (effsOf js) r r' → r' 0x77F = r 0x77F ∧ r' 0x09 = r 0x09 ∧ (Struck0 r → Struck0 r')
  | [], _, _, _, t => struck_step (.inl t.1)
  | j :: js, h, r, r', t => by
    have h' := fun e he => h e (List.mem_cons_of_mem _ he)
    rcases t with t | ⟨a, b, s, e, t⟩
    · exact hit_keeps js h' t
    · obtain ⟨h1, h2⟩ := h j List.mem_cons_self
      have t : Trail j.2 (effsOf js) b r' := t
      rw [h2] at t
      have x := struck_step (.inl s.1)
      have y := struck_step (h1 a b e)
      have z := hit_keeps js h' t
      exact ⟨z.1.trans (y.1.trans x.1), z.2.1.trans (y.2.1.trans x.2.1), fun k => z.2.2 (y.2.2 (x.2.2 k))⟩

theorem go_keeps : ∀ (js : List (Joint passing × Follow)), (∀ j ∈ js, (∀ a b, j.1.eff a b → (∀ i ∈ hitWatch.held, b i = a i) ∨ Struck hits a b) ∧ j.2 = hitWatch) →
    ∀ {r r' : Ram}, r 0x747 = 0 → Trail goWatch (effsOf js) r r' → r' 0x77F = r 0x77F ∧ r' 0x09 = r 0x09 ∧ Struck0 r'
  | [], _, _, _, h7, t => ⟨t.1 _ (by decide), t.1 _ (by decide), .inl ((t.1 _ (by decide)).trans h7)⟩
  | j :: js, h, r, r', h7, t => by
    have h' := fun e he => h e (List.mem_cons_of_mem _ he)
    rcases t with t | ⟨a, b, s, e, t⟩
    · exact go_keeps js h' h7 t
    · obtain ⟨h1, h2⟩ := h j List.mem_cons_self
      have t : Trail j.2 (effsOf js) b r' := t
      rw [h2] at t
      have y := struck_step (h1 a b e)
      have z := hit_keeps js h' t
      exact ⟨z.1.trans (y.1.trans (s.1 _ (by decide))), z.2.1.trans (y.2.1.trans (s.1 _ (by decide))), z.2.2 (y.2.2 (.inl ((s.1 _ (by decide)).trans h7)))⟩

theorem struck_trail {r r' : Ram} (h7 : r 0x747 = 0) (t : Trail goWatch (effsOf ((hitHere, hitWatch) :: hitRest)) r r') :
    r' 0x77F = r 0x77F ∧ r' 0x09 = r 0x09 ∧ Struck0 r' :=
  go_keeps _ (fun j hj => (List.mem_cons.1 hj).elim (fun e => by subst e; exact ⟨fun _ _ e => .inr e, rfl⟩) (hit_rest j)) h7 t

/-- The same behind the first cut of a frame that starts with `$747` set. -/
theorem halt_keeps (w : Nat) : ∀ (js : List (Joint passing × Follow)), (∀ j ∈ js, ∀ a b, j.1.eff a b → (∀ i ∈ hitWatch.held, b i = a i) ∨ Struck hits a b) →
    ∀ {r r' : Ram}, r 0x0E ∈ hits → w ≤ (r 0x747).toNat → Trail haltWatch (effsOf (js.map fun j => (j.1, haltWatch))) r r' → r' 0x0E ∈ hits ∧ w ≤ (r' 0x747).toNat
  | [], _, _, _, hE, hw, t => ⟨by rw [t.1 0x0E (by decide)]; exact hE, by rw [t.1 0x747 (by decide)]; exact hw⟩
  | j :: js, h, r, r', hE, hw, t => by
    have h' := fun e he => h e (List.mem_cons_of_mem _ he)
    rcases t with t | ⟨a, b, s, e, t⟩
    · exact halt_keeps w js h' hE hw t
    · have sE := s.1 0x0E (by decide)
      have s7 := s.1 0x747 (by decide)
      rcases h j List.mem_cons_self a b e with k | k
      · exact halt_keeps w js h' (by rw [k 0x0E (by decide), sE]; exact hE) (by rw [k 0x747 (by decide), s7]; exact hw) t
      · refine halt_keeps w js h' k.1 ?_ t
        rw [k.2.1]
        have := (r 0x747).toNat_lt
        rw [show (0xFF : UInt8).toNat = 255 from rfl]; omega

theorem hundred {r : Ram} (d : Decimal r) (h : 100 ≤ count r) : (VS.set [1, 2, 3, 4, 5, 6, 7, 8, 9]).mem (r 0x7F8) = true := by
  have h1 := d.hundreds
  have h0 : r 0x7F8 ≠ 0 := by
    intro z
    have h2 := UInt8.le_iff_toNat_le.1 d.tens
    have h3 := UInt8.le_iff_toNat_le.1 d.ones
    simp only [count, z, show (0 : UInt8).toNat = 0 from rfl, show (9 : UInt8).toNat = 9 from rfl] at h h2 h3
    omega
  have k : (allBytes.all fun u => !decide (u ≤ 9) || u == 0 || (VS.set [1, 2, 3, 4, 5, 6, 7, 8, 9]).mem u) = true := by native_decide
  simpa [h1, h0] using List.all_eq_true.1 k _ (mem_allBytes (r 0x7F8))

theorem free_joints : ∀ j ∈ hitRest, ∀ r, j.1.need r := by
  intro j hj r
  simp only [hitRest, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- **On his way**, with 100 or more on the timer. -/
theorem going_ticks {c : Plan.Core} (he : Entry passing.Between c) (hb : ¬ Busy c.p.ram) (h0 : c.p.ram 0x746 = 0) (h7 : c.p.ram 0x747 = 0)
    (small : c.p.ram 0x77F ≤ 0x14) (d : Decimal c.p.ram) (h100 : 100 ≤ count c.p.ram) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ (Entry passing.Between c' ∧ (Rested c.p.ram c'.p.ram ∨ Clicked c.p.ram c'.p.ram ∧ Struck0 c'.p.ram) ∨ Entry passing.Off c') := by
  have x := run_frame_of (js := goingJoints) going_start going_frame he
    (.cons (walks_mem he.ram.mem hb) (.cons (by simp [VS.mem, h0]) (.cons (by simp [VS.mem, h7]) (.cons (hundred d h100) .nil))))
    (Needs.trivial (fun j hj r => by
      simp only [goingJoints, List.mem_cons] at hj
      rcases hj with rfl | rfl | rfl | rfl | hj
      iterate 4 trivial
      exact free_joints j hj r) _)
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
  · refine ⟨n1, .inl ⟨e', ?_⟩⟩
    rcases rested_or small t with p | ⟨b, m, z, _, t⟩
    · exact .inl p
    · obtain ⟨g1, g2, g3⟩ := struck_trail (z.trans h7) t
      exact .inr ⟨⟨g1.trans m.1, g2.trans m.2⟩, g3⟩
  · exact ⟨n1, .inr o⟩

/-- **He has just been stopped**, and stays so; `$747` goes down by 1 at most. -/
theorem halted_ticks {c : Plan.Core} (he : Entry passing.Between c) (hE : c.p.ram 0x0E ∈ hits) (h0 : c.p.ram 0x746 = 0) (h7 : 0xF5 ≤ c.p.ram 0x747)
    (d : Decimal c.p.ram) (h100 : 100 ≤ count c.p.ram) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ (Entry passing.Between c' ∧ c'.p.ram 0x0E ∈ hits ∧ (c.p.ram 0x747).toNat ≤ (c'.p.ram 0x747).toNat + 1 ∨ Entry passing.Off c') := by
  have x := run_frame_of (js := haltedJoints) halted_start halted_frame he
    (.cons (by simpa [VS.mem] using hE) (.cons (by simp [VS.mem, h0]) (.cons (by
      have k : (allBytes.all fun u => !decide (0xF5 ≤ u) || (VS.set [0xF5, 0xF6, 0xF7, 0xF8, 0xF9, 0xFA, 0xFB, 0xFC, 0xFD, 0xFE, 0xFF]).mem u) = true := by native_decide
      simpa [h7] using List.all_eq_true.1 k _ (mem_allBytes (c.p.ram 0x747))) (.cons (hundred d h100) .nil))))
    (Needs.trivial (fun j hj r => by
      simp only [haltedJoints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hj
      rcases hj with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
      iterate 3 trivial
      exact free_joints i hi r) _)
  have stay {a : Ram} (s : ∀ i ∈ ruhe, a i = c.p.ram i) : a 0x0E ∈ hits ∧ (c.p.ram 0x747).toNat ≤ (a 0x747).toNat + 1 :=
    ⟨by rw [s 0x0E (by decide)]; exact hE, by rw [s 0x747 (by decide)]; omega⟩
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
  · refine ⟨n1, .inl ⟨e', ?_⟩⟩
    rcases t with t | ⟨a, b, s, e, t⟩
    · exact stay t.1
    have e : b = a := e
    subst e
    rcases t with t | ⟨a, b', s1, e, t⟩
    · exact stay fun i hi => (t.1 i hi).trans (s.1 i hi)
    have e : b' = a := e
    subst e
    rcases t with t | ⟨x, y, s2, e, t⟩
    · exact stay fun i hi => (t.1 i hi).trans ((s1.1 i hi).trans (s.1 i hi))
    have e : Tocked x y := e
    have z {i : UInt16} (hi : i ∈ ruhe) : x i = c.p.ram i := (s2.1 i hi).trans ((s1.1 i hi).trans (s.1 i hi))
    have z7 := z (i := 0x747) (by decide)
    have k := halt_keeps ((c.p.ram 0x747).toNat - 1) hitRest (fun j hj => (hit_rest j hj).1)
      (by rw [e.2.2.2 _ (by decide) (by decide), z (by decide)]; exact hE) (by
        have two := UInt8.le_iff_toNat_le.1 e.1
        have := (x 0x747).toNat_lt
        rw [e.2.1, ← z7, UInt8.toNat_sub]
        simp only [show (1 : UInt8).toNat = 1 from rfl, show (2 : UInt8).toNat = 2 from rfl] at *
        omega) t
    exact ⟨k.1, by omega⟩
  · exact ⟨n1, .inr o⟩

/-- Behind the loop, once he has arrived. -/
theorem arrived_or {es : List (Joint passing × Follow)} {r r' : Ram} (h7 : r 0x747 = 0) (hb : Busy r) (small : r 0x77F ≤ 0x14)
    (h : ∀ e ∈ effsOf es, (∀ a b, e.1 a b → ∀ i ∈ [0x77F, 0x09, 0x747, 0x0E], b i = a i) ∧ e.2 = endWatch)
    (t : Trail resting (effsOf ((sortJoint, resting) :: (pauseJoint passing passing_limits, resting) :: (loopJoint, endWatch) :: es)) r r') :
    r' 0x747 = 0 ∧ Busy r' ∧ (Rested r r' ∨ Clicked r r') := by
  rcases rested_or small t with p | ⟨b, m, z, z', t⟩
  · exact ⟨(p _ (by decide)).trans h7, by unfold Busy at hb ⊢; rw [p 0x0E (by decide)]; exact hb, .inl p⟩
  · have go : ∀ (es : List ((Ram → Ram → Prop) × Follow)), (∀ e ∈ es, (∀ a b, e.1 a b → ∀ i ∈ [0x77F, 0x09, 0x747, 0x0E], b i = a i) ∧ e.2 = endWatch) →
        ∀ {x y : Ram}, Trail endWatch es x y → endWatch.Still x y := by
      intro es
      induction es with
      | nil => exact fun _ _ _ t => t
      | cons e es ih =>
        intro h x y t
        have h' := fun e he => h e (List.mem_cons_of_mem _ he)
        rcases t with t | ⟨u, v, s, k, t⟩
        · exact ih h' t
        · obtain ⟨h1, h2⟩ := h e List.mem_cons_self
          rw [h2] at t
          exact (s.trans (.of_same fun a ha => h1 u v k a (by revert a; decide))).trans (ih h' t)
    have k := go _ h t
    refine ⟨(k.1 _ (by decide)).trans (z.trans h7), ?_, .inr ⟨(k.1 _ (by decide)).trans m.1, (k.1 _ (by decide)).trans m.2⟩⟩
    rcases k.2 ends (by simp [endWatch]) with e | e
    · unfold Busy at hb ⊢; rw [show r' 0x0E = b 0x0E from e, z']; exact hb
    · exact ends_mem.1 e

theorem pays_frame (k : Slot) : passing.frameOk arrivedHints (paysSt k) resting (cutsOf (paysJoints k)) = true := by
  match k with
  | 0 => exact pays_frame0
  | 1 => exact pays_frame1
  | 2 => exact pays_frame2
  | 3 => exact pays_frame3
  | 4 => exact pays_frame4
  | 5 => exact pays_frame5

/-- A cut that writes none of the cells that are followed. -/
def SaysNothing (j : Joint passing) : Prop := (∀ r, j.need r) ∧ ∀ a b, j.eff a b → ∀ i ∈ [0x77F, 0x09, 0x747, 0x0E], b i = a i

theorem did_quiet {fam : List Family} (h : (fam.all fun F => [0x77F, 0x09, 0x747, 0x0E].all fun a => !inRanges F.writes a) = true) {a b : Ram} (e : Did fam a b) :
    ∀ i ∈ [0x77F, 0x09, 0x747, 0x0E], b i = a i := fun i hi => by
  obtain ⟨F, hF, _, _, _, _, same⟩ := e
  refine same i (by revert i; decide) ?_
  simpa using List.all_eq_true.1 (List.all_eq_true.1 h F hF) i hi

theorem float_quiet (k : Slot) : ((floatFam k).all fun F => [0x77F, 0x09, 0x747, 0x0E].all fun a => !inRanges F.writes a) = true := by revert k; decide

theorem turns_quiet {a b : Nat} : ∀ j ∈ turnsOf a b, SaysNothing j := fun j hj => by
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hj
  exact ⟨fun _ => trivial, fun a b e => did_quiet (fam := floatFam k) (float_quiet k) e⟩

/-- None of the cuts of a frame of the points does. -/
theorem pays_still (k : Slot) : ∀ j ∈ paysCuts k, SaysNothing j := by
  have know {j : Joint passing} {d : UInt16 × VS} (h : SaysNothing j) : SaysNothing (j.knowing d) := ⟨h.1, fun a b e => h.2 a b e.2⟩
  intro j hj
  simp only [paysCuts, List.mem_append, List.mem_singleton] at hj
  rcases hj with (((hj | hj) | hj) | hj) | rfl
  · simp only [EndKind.lead, List.mem_append] at hj
    rcases hj with hj | hj
    · split at hj
      · obtain rfl := List.mem_singleton.1 hj
        exact ⟨fun r => alive_need 0xF5 (by decide) r, fun a b e => did_quiet (fam := aliveFam) (by decide) (alive_eff .points e)⟩
      · cases hj
    · exact turns_quiet j hj
  · simp only [EndKind.task, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨fun _ => trivial, fun a b e i _ => by have e : b = a := e; rw [e]⟩
    · exact ⟨fun _ => trivial, fun a b e => did_quiet (fam := emptyFam) (by decide) e⟩
    · exact ⟨fun _ => trivial, fun a b e i hi => (pay_eff e).2 i (by revert i; decide) (by revert i; decide)⟩
  · exact turns_quiet j hj
  · simp only [EndKind.taken] at hj
    split at hj
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨fun _ => trivial, fun a b e => did_quiet (fam := powerFam) (by decide) (power_eff .points e)⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
        rcases List.mem_cons.1 hi with rfl | hi
        · exact know ⟨fun _ => trivial, fun a b e i _ => by have e : b = a := e; rw [e]⟩
        · exact know (turns_quiet i hi)
    · cases hj
  · exact ⟨fun _ => trivial, fun a b e => did_quiet (fam := lateFam) (by native_decide) e⟩

/-- **He has arrived**, and stays so; `$747` stays 0. -/
theorem arrived_ticks {c : Plan.Core} (he : Entry passing.Between c) (hb : Busy c.p.ram) (h4 : c.p.ram 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8)) (h7 : c.p.ram 0x747 = 0)
    (small : c.p.ram 0x77F ≤ 0x14) (slots : c.p.ram 0x746 = 2 → Fit (allTame ++ castle) c.p.ram ∨ ∃ k, Fit (starred k) c.p.ram) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ (Entry passing.Between c' ∧ c'.p.ram 0x747 = 0 ∧ Busy c'.p.ram ∧ (Rested c.p.ram c'.p.ram ∨ Clicked c.p.ram c'.p.ram) ∨ Entry passing.Off c') := by
  have fit {S : List UInt8} (h : c.p.ram 0x746 ∈ S) : Fit (endSt S) c.p.ram :=
    .cons (ends_mem.2 hb) ((lows_fit he.ram.mem).append (.cons (by simpa [VS.mem] using h) (.cons (by simp [VS.mem, h7]) .nil)))
  by_cases two : c.p.ram 0x746 = 2
  · rcases slots two with g | ⟨k, fk⟩
    · have x := run_frame_of (js := arrivedJoints) gone_start gone_frame he ((fit (by simp [two])).append g) (Needs.trivial (fun j hj r => by
        simp only [arrivedJoints, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> trivial) _)
      refine ⟨x.1, fun n c' t => ?_⟩
      obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
      · exact ⟨n1, .inl ⟨e', arrived_or (es := []) h7 hb small (fun e he => absurd he List.not_mem_nil) t⟩⟩
      · exact ⟨n1, .inr o⟩
    have x := run_frame_of (js := paysJoints k) (List.all_eq_true.1 pays_start k (List.mem_finRange k)) (pays_frame k) he ((fit (by simp [two])).append fk)
      (Needs.trivial (fun j hj r => by
        simp only [paysJoints, List.mem_cons, paysRest, List.mem_map] at hj
        rcases hj with rfl | rfl | rfl | ⟨i, hi, rfl⟩
        iterate 3 trivial
        exact (pays_still k i hi).1 r) _)
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
    · refine ⟨n1, .inl ⟨e', arrived_or (es := paysRest k) h7 hb small (fun e he => ?_) t⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      exact ⟨(pays_still k i hi).2, rfl⟩
    · exact ⟨n1, .inr o⟩
  · have x := run_frame_of (js := arrivedJoints) arrived_start arrived_frame he (fit (by simpa [two] using h4)) (Needs.trivial (fun j hj r => by
      simp only [arrivedJoints, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> trivial) _)
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
    · exact ⟨n1, .inl ⟨e', arrived_or (es := []) h7 hb small (fun e he => absurd he List.not_mem_nil) t⟩⟩
    · exact ⟨n1, .inr o⟩

/-! ## The ending in moves of `$77F` -/

theorem Meter.task {M n : Nat} {r : Ram} (s : Meter M n r) : r 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) := by
  have one {k : Slot} {d : EndKind} {S : List UInt8} (h : Fit (before k d S) r) (hS : ∀ u ∈ S, u ∈ ([0, 1, 2, 3, 4] : List UInt8)) : r 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) :=
    hS _ (tail_of_before h).2.2.2.2.1
  have two {C B : Cells} {S : List UInt8} (h : Fit (C ++ [(0x746, .set S)] ++ B) r) (hS : ∀ u ∈ S, u ∈ ([0, 1, 2, 3, 4] : List UInt8)) : r 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) :=
    hS _ (by simpa [VS.mem] using h.left.right _ (List.mem_singleton.2 rfl))
  rcases s with h | h | h | ⟨k, h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, _, _⟩ | ⟨k, h, _, _, _⟩ | ⟨k, h, _, _⟩
  · exact two h (by decide)
  · exact two h (by decide)
  · exact two h (by decide)
  · exact one h (by decide)
  · exact one h (by decide)
  · exact one h (by decide)
  · exact one h (by decide)
  · exact one h (by decide)

/-- While the timer is turned into points, the star flag's slot is known, or there is none. -/
theorem Meter.slots {M n : Nat} {r : Ram} (s : Meter M n r) (two : r 0x746 = 2) : Fit (allTame ++ castle) r ∨ ∃ k, Fit (starred k) r := by
  have one {k : Slot} {d : EndKind} {S : List UInt8} (h : Fit (before k d S) r) : ∃ k, Fit (starred k) r := by
    have t := tail_of_before h
    exact ⟨k, (t.1.append t.2.1).append (.cons (by simp [VS.mem, t.2.2.1]) (.cons (by simp [VS.mem, t.2.2.2.1]) .nil))⟩
  have no {C B : Cells} {S : List UInt8} (h : Fit (C ++ [(0x746, .set S)] ++ B) r) (hS : (2 : UInt8) ∉ S) : False :=
    hS (by simpa [VS.mem, two] using h.left.right _ (List.mem_singleton.2 rfl))
  rcases s with h | h | h | ⟨k, h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, _, _⟩ | ⟨k, h, _, _, _⟩ | ⟨k, h, _, _⟩
  · exact (no h (by decide)).elim
  · exact (no h (by decide)).elim
  · exact .inl h.left.left
  all_goals exact .inr (one h)

theorem Meter.away {M n : Nat} {r : Ram} (s : Meter M n r) (b : ¬ Busy r) : r 0x746 = 0 := by
  have one {k : Slot} {S : List UInt8} (h : Fit (before k .digit S) r) : r 0x746 = 0 := absurd (busy_of (d := .digit) (by decide) h) b
  have two {C : Cells} (h : Fit (C ++ EndKind.digit.busy) r) : r 0x746 = 0 := absurd (busy_of (d := .digit) (by decide) h) b
  rcases s with h | h | h | ⟨k, h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, _, _⟩ | ⟨k, h, _, _, _⟩ | ⟨k, h, _, _⟩
  · simpa [VS.mem] using h.left.right _ (List.mem_singleton.2 rfl)
  · exact two h
  · exact two h
  · simpa using (tail_of_before h).2.2.2.2.1
  · exact one h
  · exact one h
  · exact one h
  · exact one h

theorem Untouched.meter {M n : Nat} {r : Ram} (u : Untouched r) : Meter M n r := by
  rcases u.stage 0 with h | h | h | ⟨k, h, top⟩ | ⟨k, h, top⟩ | ⟨k, h, _, _⟩ | ⟨k, h, _, _, _⟩ | ⟨k, h, _, _⟩
  · exact .early h
  · exact .idle h
  · exact .after h
  · exact .walk k h top
  · exact .digit k h top
  all_goals exact absurd ((tail_of_before h).2.2.2.2.1) (by rw [u.task]; decide)

#print axioms going_ticks
#print axioms halted_ticks
#print axioms arrived_ticks
end Smb.Level.Play
