import Smb.Level.Play.EndingTail
import Smb.Level.Play.Clock

/-!
# What each kind of frame does to the numbers of the ending

`digit_read`, `points_read`, `top_read`, `raise_read`, `wait_read` say how `$746`, the timer's digits, the flag's height and the wait
change; `early_read` and `idle_read` are the frames before the star flag is made. In all of them either the flag stays in its slot
(`Has (before …)`), or a power-up takes the sixth slot (`Has (behind …)`).
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

theorem Trail.first_same {m m' : Follow} {es : Effs} {r r' : Ram} (hs : m.solo = false) (t : Trail m ((fun a b => b = a, m') :: es) r r')
    (e : m' = m) : Trail m es r r' := by
  subst e
  rcases t with t | ⟨a, b, s, rfl, t⟩
  · rw [hs] at t; exact t
  · exact t.after s

theorem joints_eq (k : Slot) (d : EndKind) : effsOf (d.joints k) = ((fun a b => b = a, d.mode k) :: (effsOf ((d.ticks k).map (·, d.mode k)) ++
    (effsOf ((d.lead k).map (·, d.mode k)) ++ (effsOf ((d.task k).map (·, d.modeB k)) ++
      (effsOf ((turnsOf k.val 6).map (·, d.modeB k)) ++ (effsOf ((d.taken k).map (·, d.gone)) ++ [(lateJoint.eff, d.modeB k)])))))) := by
  simp only [EndKind.joints, effsOf, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.append_assoc]
  rfl

theorem has_count {C : Cells} {H : List UInt16} {b r : Ram} (h : Has C H b r) (hH : digitCells.all H.contains = true) : count r = count b := by
  have k {a : UInt16} (ha : a ∈ digitCells) : r a = b a := h.2 a (by simpa using List.all_eq_true.1 hH a ha)
  exact count_eq ⟨k (by decide), k (by decide), k (by decide)⟩

/-- A new base. -/
theorem Has.rebase {C : Cells} {H H' : List UInt16} {b r : Ram} (h : Has C H b r) : Has C H' r r := ⟨h.1, fun _ _ => rfl⟩

theorem before_wider {k : Slot} {d : EndKind} {S S' : List UInt8} {H : List UInt16} {b r : Ram} (h : Has (before k d S) H b r)
    (hS : ∀ u ∈ S, u ∈ S') : Has (before k d S') H b r := by
  refine ⟨fun x hx => ?_, h.2⟩
  simp only [before, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((hx | hx) | rfl | rfl | rfl) | hx
  · exact h.1 x (by simp only [before, List.mem_append]; exact .inl (.inl (.inl hx)))
  · exact h.1 x (by simp only [before, List.mem_append]; exact .inl (.inl (.inr hx)))
  · exact h.1 (idOf k, .set [0x31]) (by simp [before])
  · exact h.1 (onOf k, .set [1]) (by simp [before])
  · have := h.1 (0x746, .set S) (by simp [before])
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at this ⊢
    exact hS _ this
  · exact h.1 x (by simp only [before, List.mem_append]; exact .inr hx)

theorem behind_wider {d : EndKind} {S S' : List UInt8} {r : Ram} (h : ∀ x ∈ behind d S, x.2.mem (r x.1) = true) (hS : ∀ u ∈ S, u ∈ S') :
    ∀ x ∈ behind d S', x.2.mem (r x.1) = true := by
  intro x hx
  simp only [behind, List.mem_append, List.mem_singleton] at hx
  rcases hx with ((hx | hx) | rfl) | hx
  · exact h x (by simp only [behind, List.mem_append]; exact .inl (.inl (.inl hx)))
  · exact h x (by simp only [behind, List.mem_append]; exact .inl (.inl (.inr hx)))
  · have := h (0x746, .set S) (by simp [behind])
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at this ⊢
    exact hS _ this
  · exact h x (by simp only [behind, List.mem_append]; exact .inr hx)

section
variable {k : Slot} {r r' : Ram}

theorem at_slot {p : Slot → Bool} (h : allSlots.all p = true) (k : Slot) : p k = true := List.all_eq_true.1 h k (List.mem_finRange k)

/-- The last digit is looked at. -/
theorem digit_read (q : ∀ d ∈ before k .digit [0, 1, 2], d.2.mem (r d.1) = true) (t : Trail (EndKind.digit.mode k) (effsOf (EndKind.digit.joints k)) r r') :
    Has (before k .digit [0, 1, 2]) (topOf k :: digitCells) r r' ∨ Has (behind .digit [0, 1, 2]) digitCells r r' := by
  rw [joints_eq] at t
  have t := Trail.first_same rfl t rfl
  obtain ⟨x, q, t⟩ := lead_read (at_slot digit_lead k) (.rfl' q) t
  exact tail_read (at_slot digit_tail k) q t

theorem early_star (q : ∀ d ∈ before k .early [0], d.2.mem (r d.1) = true) (t : Trail (EndKind.early.mode k) (effsOf (EndKind.early.joints k)) r r') :
    Has (before k .early [0]) [topOf k] r r' ∨ Has (behind .early [0]) [] r r' := by
  rw [joints_eq] at t
  have t := Trail.first_same rfl t rfl
  obtain ⟨x, q, t⟩ := lead_read (at_slot early_lead k) (.rfl' q) t
  exact tail_read (at_slot early_tail k) q t

/-- One task may be passed. -/
theorem Trail.task {m : Follow} {j : Joint passing} {es : Effs} (hs : m.solo = false) (t : Trail m (effsOf [(j, m)] ++ es) r r') :
    Trail m es r r' ∨ ∃ a b, m.Still r a ∧ j.eff a b ∧ Trail m es b r' := by
  rcases t with t | t
  · rw [hs] at t; exact .inl t
  · exact .inr t

theorem mem_746 {k : Slot} {d : EndKind} {S : List UInt8} {H : List UInt16} {b r : Ram} (h : Has (before k d S) H b r) : r 0x746 ∈ S := by
  have := h.1 (0x746, .set S) (by simp [before])
  simpa [VS.mem] using this

/-- What the timer's task does: `$746` stays 2 and at most one is taken off, or nothing is left and it becomes 3. -/
def Paid (r r' : Ram) : Prop := r' 0x746 = 2 ∧ count r ≤ count r' + 1 ∨ r' 0x746 = 3 ∧ count r = 0

theorem off_746 (i : UInt16) (h : i ≠ 0x746) : inRanges [(0x746, 0x746)] i = false := by
  simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false]; bv_decide

/-- The points' cut takes at most one off, and writes nothing that is followed. -/
theorem pay_eff {x y : Ram} (h : payJoint.eff x y) :
    count x ≤ count y + 1 ∧ ∀ a, a < 0x800 → inRanges (digitWrites 0xF7) a = false → y a = x a := by
  have h : Less 0xF7 x y ∨ Did zeroFam x y := h
  rcases h with h | ⟨F, hF, p, hp, pre, _, same⟩
  · exact ⟨by rw [h.one]; exact Nat.le_refl _, h.same⟩
  · simp only [zeroFam, List.mem_singleton] at hF
    subst hF
    simp only [List.mem_singleton] at hp
    subst hp
    have z {i : UInt16} (hi : (i, VS.set [0]) ∈ digitSets (.set [0]) (.set [0]) (.set [0])) : x i = 0 := by
      simpa [VS.mem] using pre _ (List.mem_append_right _ hi)
    refine ⟨?_, same⟩
    have : count x = 0 := by unfold count; rw [z (by simp [digitSets]), z (by simp [digitSets]), z (by simp [digitSets])]; rfl
    omega

theorem points_read (q : ∀ d ∈ before k .points [2], d.2.mem (r d.1) = true) (t : Trail (EndKind.points.mode k) (effsOf (EndKind.points.joints k)) r r') :
    Paid r r' ∧ ((∀ d ∈ before k .points [2, 3], d.2.mem (r' d.1) = true) ∧ r' (topOf k) = r (topOf k) ∨
      ∀ d ∈ behind .points [2, 3], d.2.mem (r' d.1) = true) := by
  rw [joints_eq] at t
  have t := Trail.first_same rfl t rfl
  have lead := at_slot points_lead k
  obtain ⟨x, q, t⟩ := lead_read lead (.rfl' q) t
  have c : (EndKind.points.mode k).carries (before k .points [2]) (0x746 :: topOf k :: digitCells) = true := by
    simp only [leadOk, Bool.and_eq_true] at lead; exact lead.1.1
  have c2 : (EndKind.points.mode k).carries (before k .points [2, 3]) (0x746 :: topOf k :: digitCells) = true := by
    have h := at_slot points_tail k
    simp only [tailOk, Bool.and_eq_true] at h; exact h.1.1.1.1
  let es : Effs := effsOf ((turnsOf k.val 6).map (·, EndKind.points.modeB k)) ++ (effsOf ((EndKind.points.taken k).map (·, EndKind.points.gone)) ++ [(lateJoint.eff, EndKind.points.modeB k)])
  let G : Prop := Paid r r' ∧ ((∀ d ∈ before k .points [2, 3], d.2.mem (r' d.1) = true) ∧ r' (topOf k) = r (topOf k) ∨
        ∀ d ∈ behind .points [2, 3], d.2.mem (r' d.1) = true)
  -- behind the task, from a state `b`
  have rest {b : Ram} (h2 : ∀ d ∈ before k .points [2, 3], d.2.mem (b d.1) = true) (ht : b (topOf k) = r (topOf k)) (pd : Paid r b)
      (t : Trail (EndKind.points.mode k) es b r') : G := by
    have paid (e : r' 0x746 = b 0x746) (e' : count r' = count b) : Paid r r' := by unfold Paid at pd ⊢; rw [e, e']; exact pd
    rcases tail_read (at_slot points_tail k) (.rfl' h2) t with h | h
    · exact ⟨paid (h.2 _ (by simp)) (has_count h (by simp [digitCells])), .inl ⟨h.1, (h.2 _ (by simp)).trans ht⟩⟩
    · exact ⟨paid (h.2 _ (by decide)) (has_count h (by decide)), .inr h.1⟩
  -- one off the timer, from a state `y`
  have unit {y : Ram} (h2 : ∀ d ∈ before k .points [2, 3], d.2.mem (y d.1) = true) (ht : y (topOf k) = r (topOf k))
      (pd : ∀ v : Ram, v 0x746 = y 0x746 → count y ≤ count v + 1 → Paid r v)
      (t : Trail (EndKind.points.mode k) (effsOf [(payJoint, EndKind.points.mode k)] ++ es) y r') : G := by
    rcases Trail.task rfl t with t | ⟨a, b, s, e, t⟩
    · exact rest h2 ht (pd _ rfl (by omega)) t
    · have q := carry c2 s (.rfl' h2)
      obtain ⟨e1, e2⟩ := pay_eff e
      have away : (allSlots.all fun k => (before k .points [2, 3]).all (fun d => decide (d.1 < 0x800) && !inRanges (digitWrites 0xF7) d.1) &&
        (decide (topOf k < 0x800) && !inRanges (digitWrites 0xF7) (topOf k))) = true := by native_decide
      have away := at_slot away k
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at away
      refine rest (fun d hd => by rw [e2 _ (away.1 d hd).1 (away.1 d hd).2]; exact q.1 d hd)
        ((e2 _ away.2.1 away.2.2).trans ((q.2 _ (by simp)).trans ht))
        (pd _ ((e2 _ (by decide) (by decide)).trans (q.2 _ (by simp))) ?_) t
      rw [← has_count q (by simp [digitCells])]; exact e1
  have t : Trail (EndKind.points.mode k) (effsOf [(zerosJoint, EndKind.points.mode k)] ++ (effsOf [(emptyJoint k, EndKind.points.mode k)] ++
    (effsOf [(payJoint, EndKind.points.mode k)] ++ es))) x r' := t
  have t := Trail.first_same (m' := EndKind.points.mode k) rfl t rfl
  have cx : count x = count r := has_count q (by simp [digitCells])
  have x2 : x 0x746 = 2 := by simpa using mem_746 q
  rcases Trail.task rfl t with t | ⟨a, b, s, e, t⟩
  · exact unit (before_wider q (by simp)).1 (q.2 _ (by simp)) (fun v e h => .inl ⟨e.trans x2, by omega⟩) t
  · have q := carry c s q
    obtain ⟨F, hF, p, hp, pre, ⟨l, hl, post⟩, same⟩ := (show Did emptyFam a b from e)
    simp only [emptyFam, List.mem_singleton] at hF
    subst hF
    simp only [List.mem_singleton] at hp
    subst hp
    simp only [List.mem_singleton] at hl
    subst hl
    have b3 : b 0x746 = 3 := by simpa [VS.mem] using post (0x746, .set [3]) (by simp)
    have z {i : UInt16} (hi : (i, VS.set [0]) ∈ digitSets (.set [0]) (.set [0]) (.set [0])) : a i = 0 := by
      simpa [VS.mem] using pre _ (List.mem_cons_of_mem _ hi)
    have a0 : count a = 0 := by unfold count; rw [z (by simp [digitSets]), z (by simp [digitSets]), z (by simp [digitSets])]; rfl
    have ne (i : UInt16) (hi : i < 0x800) (h : i ≠ 0x746) : b i = a i := same i hi (off_746 i h)
    have h2 : ∀ d ∈ before k .points [2, 3], d.2.mem (b d.1) = true := by
      have away : (allSlots.all fun k => (before k .points [2, 3]).all fun d => decide (d.1 < 0x800) && (d.1 != 0x746 || d.2 == VS.set [2, 3])) = true := by native_decide
      intro d hd
      have w := List.all_eq_true.1 (at_slot away k) d hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at w
      by_cases i : d.1 = 0x746
      · rw [vs_eq _ _ (w.2.resolve_left (fun n => n i)), i, b3]; rfl
      · rw [ne _ w.1 i]; exact (before_wider q (by simp)).1 d hd
    have top : b (topOf k) = r (topOf k) := by
      have : (allSlots.all fun k => decide (topOf k < 0x800) && topOf k != 0x746) = true := by native_decide
      have := at_slot this k
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at this
      exact (ne _ this.1 this.2).trans (q.2 _ (by simp))
    have r0 : count r = 0 := (has_count q (by simp [digitCells])).symm.trans a0
    exact unit h2 top (fun v e _ => .inr ⟨e.trans b3, r0⟩) t

/-- Behind a frame of a kind whose task holds the digits: the numbers are those of `b`, the state behind the task. -/
theorem top_read (q : ∀ d ∈ before k .top [3], d.2.mem (r d.1) = true) (t : Trail (EndKind.top.mode k) (effsOf (EndKind.top.joints k)) r r') :
    count r' = count r ∧ ((∀ d ∈ before k .top [3], d.2.mem (r' d.1) = true) ∧ r' (topOf k) = r (topOf k) ∨
      (∀ d ∈ before k .top [4], d.2.mem (r' d.1) = true) ∧ r' (waitOf k) = 6 ∨ ∀ d ∈ behind .top [3, 4], d.2.mem (r' d.1) = true) := by
  rw [joints_eq] at t
  have t := Trail.first_same rfl t rfl
  have lead := at_slot top_lead k
  obtain ⟨x, q, t⟩ := lead_read lead (.rfl' q) t
  have c : (EndKind.top.mode k).carries (before k .top [3]) (0x746 :: topOf k :: digitCells) = true := by
    simp only [leadOk, Bool.and_eq_true] at lead; exact lead.1.1
  have wide {S : List UInt8} (hS : ∀ u ∈ S, u ∈ ([3, 4] : List UInt8)) {y : Ram} (h : ∀ d ∈ behind .top S, d.2.mem (y d.1) = true) :
      ∀ d ∈ behind .top [3, 4], d.2.mem (y d.1) = true := behind_wider h hS
  rcases t with t | ⟨a, b, s, e, t⟩
  · have t : Trail (EndKind.top.mode k) _ x r' := t
    rcases tail_read (at_slot top_skip k) q t with h | h
    · exact ⟨has_count h (by simp [digitCells]), .inl ⟨h.1, h.2 _ (by simp)⟩⟩
    · exact ⟨has_count h (by decide), .inr (.inr (wide (by simp) h.1))⟩
  · have q := carry c s q
    have ok : (allSlots.all fun k => carriesFam (waitFam k) (before k .top [3]) (before k .top [4]) digitCells &&
        carriesFam (waitFam k) (before k .top [3]) [(waitOf k, .set [6])] []) = true := by native_decide
    have ok := at_slot ok k
    rw [Bool.and_eq_true] at ok
    have e : Did (waitFam k) a b := e
    have q' : Has (before k .top [3]) digitCells r a := ⟨q.1, fun i hi => q.2 i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))⟩
    have q1 := carry_fam ok.1 e q'
    have t6 : b (waitOf k) = 6 := by
      have := (carry_fam ok.2 e (.rfl' q.1)).1 _ (List.mem_singleton.2 rfl)
      simpa [VS.mem] using this
    have cb : count b = count r := has_count q1 (by decide)
    rcases tail_read (at_slot top_tail k) (.rfl' q1.1) t with h | h
    · exact ⟨(has_count h (by simp [digitCells])).trans cb, .inr (.inl ⟨h.1, (h.2 _ (by simp)).trans t6⟩)⟩
    · exact ⟨(has_count h (by decide)).trans cb, .inr (.inr (wide (by simp) h.1))⟩

/-- The flag goes up by at most one. -/
theorem raise_read (q : ∀ d ∈ before k .raise [3], d.2.mem (r d.1) = true) (t : Trail (EndKind.raise.mode k) (effsOf (EndKind.raise.joints k)) r r') :
    count r' = count r ∧ ((∀ d ∈ before k .raise [3], d.2.mem (r' d.1) = true) ∧ (r' (topOf k) = r (topOf k) ∨ r' (topOf k) = r (topOf k) - 1) ∨
      ∀ d ∈ behind .raise [3], d.2.mem (r' d.1) = true) := by
  rw [joints_eq] at t
  have t := Trail.first_same rfl t rfl
  have lead := at_slot raise_lead k
  obtain ⟨x, q, t⟩ := lead_read lead (.rfl' q) t
  have c : (EndKind.raise.mode k).carries (before k .raise [3]) (0x746 :: topOf k :: digitCells) = true := by
    simp only [leadOk, Bool.and_eq_true] at lead; exact lead.1.1
  rcases t with t | ⟨a, b, s, e, t⟩
  · have t : Trail (EndKind.raise.mode k) _ x r' := t
    rcases tail_read (at_slot raise_tail k) q t with h | h
    · exact ⟨has_count h (by simp [digitCells]), .inl ⟨h.1, .inl (h.2 _ (by simp))⟩⟩
    · exact ⟨has_count h (by decide), .inr h.1⟩
  · have q := carry c s q
    have ok : (allSlots.all fun k => carriesFam (raiseFam k) (before k .raise [3]) (before k .raise [3]) digitCells) = true := by native_decide
    have e : Did (raiseFam k) a b := e
    have q' : Has (before k .raise [3]) digitCells r a := ⟨q.1, fun i hi => q.2 i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))⟩
    have q1 := carry_fam (at_slot ok k) e q'
    have cb : count b = count r := has_count q1 (by decide)
    have down : b (topOf k) = r (topOf k) - 1 := by
      obtain ⟨F, hF, p, hp, pre, ⟨l, hl, post⟩, _⟩ := e
      rw [List.mem_singleton.1 hF] at hp
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hp
      rw [List.mem_singleton.1 hl] at post
      have h1 : a (topOf k) = v := by simpa [VS.mem] using pre (topOf k, .set [v]) (by simp [raiseCase])
      have h2 : b (topOf k) = v - 1 := by simpa [VS.mem] using post (topOf k, .set [v - 1]) (by simp)
      rw [h2, ← h1, q.2 _ (by simp)]
    rcases tail_read (at_slot raise_tail k) (.rfl' q1.1) t with h | h
    · exact ⟨(has_count h (by simp [digitCells])).trans cb, .inl ⟨h.1, .inr ((h.2 _ (by simp)).trans down)⟩⟩
    · exact ⟨(has_count h (by decide)).trans cb, .inr h.1⟩

/-- The wait: nothing happens to it, or the timers of `$780` to `$794` go down, or all timers. -/
def Waited (k : Slot) (r r' : Ram) : Prop :=
  r' (waitOf k) = r (waitOf k) ∧ r' 0x77F = r 0x77F ∨ r' (waitOf k) = r (waitOf k) ∧ r 0x77F ∈ bytesFrom 1 128 ∧ r' 0x77F = r 0x77F - 1 ∨
    r 0x77F ∈ turns ∧ r (waitOf k) ∈ bytesFrom 2 5 ∧ r' (waitOf k) = r (waitOf k) - 1 ∧ r' 0x77F = 0x14

theorem wait_read (q : ∀ d ∈ before k .wait [4], d.2.mem (r d.1) = true) (t : Trail (EndKind.wait.mode k) (effsOf (EndKind.wait.joints k)) r r') :
    count r' = count r ∧ ((∀ d ∈ before k .wait [4], d.2.mem (r' d.1) = true) ∧ Waited k r r' ∨
      ∀ d ∈ behind .wait [4], d.2.mem (r' d.1) = true) := by
  rw [joints_eq] at t
  have t := Trail.first_same rfl t rfl
  have lead := at_slot wait_lead k
  have c : (EndKind.wait.mode k).carries (before k .wait [4]) (0x746 :: 0x77F :: waitOf k :: digitCells) = true := by
    simp only [leadOk, Bool.and_eq_true] at lead; exact lead.1.1
  have rest {b : Ram} (h2 : ∀ d ∈ before k .wait [4], d.2.mem (b d.1) = true) (cb : count b = count r) (w : Waited k r b)
      (t : Trail (EndKind.wait.mode k) (effsOf ((EndKind.wait.lead k).map (·, EndKind.wait.mode k)) ++ (effsOf ((turnsOf k.val 6).map (·, EndKind.wait.modeB k)) ++ (effsOf ((EndKind.wait.taken k).map (·, EndKind.wait.gone)) ++ [(lateJoint.eff, EndKind.wait.modeB k)]))) b r') :
      count r' = count r ∧ ((∀ d ∈ before k .wait [4], d.2.mem (r' d.1) = true) ∧ Waited k r r' ∨ ∀ d ∈ behind .wait [4], d.2.mem (r' d.1) = true) := by
    obtain ⟨x, q, t⟩ := lead_read lead (.rfl' h2) t
    rcases tail_read (at_slot wait_tail k) q t with h | h
    · refine ⟨(has_count h (by simp [digitCells])).trans cb, .inl ⟨h.1, ?_⟩⟩
      unfold Waited at w ⊢
      rw [h.2 (waitOf k) (by simp), h.2 0x77F (by simp)]; exact w
    · exact ⟨(has_count h (by decide)).trans cb, .inr h.1⟩
  rcases t with t | ⟨a, b, s, e, t⟩
  · exact rest q rfl (.inl ⟨rfl, rfl⟩) t
  · have q := carry c s (.rfl' q)
    have ok : (allSlots.all fun k => carriesFam (ticksFam k) (before k .wait [4]) (before k .wait [4]) digitCells) = true := by native_decide
    have e : Did (ticksFam k) a b := e
    have q' : Has (before k .wait [4]) digitCells r a := ⟨q.1, fun i hi => q.2 i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))⟩
    have q1 := carry_fam (at_slot ok k) e q'
    refine rest q1.1 (has_count q1 (by decide)) ?_ t
    have ap := q.2 0x77F (by simp)
    have at' := q.2 (waitOf k) (by simp)
    obtain ⟨F, hF, p, hp, pre, ⟨l, hl, post⟩, same⟩ := e
    simp only [ticksFam, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      rw [List.mem_singleton.1 hl] at post
      have h1 : a 0x77F ∈ turns := by simpa [VS.mem] using pre (0x77F, .set turns) (by simp [turnCase])
      have h2 : a (waitOf k) = v := by simpa [VS.mem] using pre (waitOf k, .set [v]) (by simp [turnCase])
      have h3 : b 0x77F = 0x14 := by simpa [VS.mem] using post (0x77F, .set [0x14]) (by simp)
      have h4 : b (waitOf k) = v - 1 := by simpa [VS.mem] using post (waitOf k, .set [v - 1]) (by simp)
      exact .inr (.inr ⟨ap ▸ h1, by rw [← at', h2]; exact hv, by rw [h4, ← at', h2], h3⟩)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      rw [List.mem_singleton.1 hl] at post
      have h1 : a 0x77F = v := by simpa [VS.mem] using pre (0x77F, .set [v]) (by simp [stepCase])
      have h3 : b 0x77F = v - 1 := by simpa [VS.mem] using post (0x77F, .set [v - 1]) (by simp)
      have away : (allSlots.all fun k => decide (waitOf k < 0x800) && !inRanges [(0x77F, 0x794)] (waitOf k)) = true := by native_decide
      have away := at_slot away k
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at away
      exact .inr (.inl ⟨(same _ away.1 away.2).trans at', by rw [← ap, h1]; exact hv, by rw [h3, ← ap, h1]⟩)

end

/-! ## Without a star flag -/

/-- The slots hold no star flag. -/
def plain (d : EndKind) (S : List UInt8) : Cells := allTame ++ [(0x746, .set S)] ++ d.busy

theorem early_cases {x y : Ram} (h : Did earlyFam x y) : Did [poleFam, restFam] x y ∨ ∃ k, Did [flagFam k] x y := by
  obtain ⟨F, hF, h⟩ := h
  simp only [earlyFam, List.mem_cons, List.mem_map] at hF
  rcases hF with rfl | rfl | ⟨k, _, rfl⟩
  · exact .inl ⟨_, by simp, h⟩
  · exact .inl ⟨_, by simp, h⟩
  · exact .inr ⟨k, _, by simp, h⟩

/-- At the end of such a frame there is still none, or the loader has made one, with the flag at the bottom. -/
theorem plain_trail {d : EndKind} {m m' : Follow} {S : List UInt8} {H : List UInt16} {r r' : Ram}
    (hm : m.carries (plain d S) H = true) (hb : m'.carries (plain d S) H = true)
    (hk : (allSlots.all fun k => m'.carries (before k d S ++ [(topOf k, .set [0x90])]) H) = true)
    (h1 : carriesFam [poleFam, restFam] (plain d S) (plain d S) H = true)
    (h2 : (allSlots.all fun k => carriesFam [flagFam k] (plain d S) (before k d S ++ [(topOf k, .set [0x90])]) H) = true)
    (q : ∀ c ∈ plain d S, c.2.mem (r c.1) = true) (t : Trail m (effsOf [(sortJoint, m), (earlyJoint, m')]) r r') :
    Has (plain d S) H r r' ∨ ∃ k, Has (before k d S ++ [(topOf k, .set [0x90])]) H r r' := by
  have t : Trail m [(earlyJoint.eff, m')] r r' := Trail.first_same (carries_solo hm) t rfl
  rcases t with t | ⟨a, b, s, e, t⟩
  · rw [carries_solo hm] at t; exact .inl (carry hm t (.rfl' q))
  · have q := carry hm s (.rfl' q)
    rcases early_cases e with e | ⟨k, e⟩
    · exact .inl (carry hb t (carry_fam h1 e q))
    · exact .inr ⟨k, carry (at_slot hk k) t (carry_fam (at_slot h2 k) e q)⟩

theorem early_read {r r' : Ram} (q : ∀ c ∈ plain .early [0], c.2.mem (r c.1) = true) (t : Trail earlyMode (effsOf earlyJoints) r r') :
    Has (plain .early [0]) [] r r' ∨ ∃ k, Has (before k .early [0] ++ [(topOf k, .set [0x90])]) [] r r' :=
  plain_trail (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) q t

theorem idle_read {r r' : Ram} (q : ∀ c ∈ plain .digit [0, 1], c.2.mem (r c.1) = true) (t : Trail idleMode (effsOf idleJoints) r r') :
    Has (plain .digit [0, 1]) digitCells r r' ∨ ∃ k, Has (before k .digit [0, 1] ++ [(topOf k, .set [0x90])]) digitCells r r' :=
  plain_trail (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) q t

/-- A power-up has taken the flag's slot: there will be no other flag. -/
theorem after_read {r r' : Ram} (q : ∀ c ∈ behind .digit [0, 1, 2, 3, 4], c.2.mem (r c.1) = true) (t : Trail idleMode (effsOf afterJoints) r r') :
    Has (behind .digit [0, 1, 2, 3, 4]) digitCells r r' := by
  have hm : idleMode.carries (behind .digit [0, 1, 2, 3, 4]) digitCells = true := by native_decide
  have t : Trail idleMode [(lateJoint.eff, idleMode)] r r' := Trail.first_same (carries_solo hm) t rfl
  rcases t with t | ⟨a, b, s, e, t⟩
  · rw [carries_solo hm] at t; exact carry hm t (.rfl' q)
  · exact carry hm t (carry_fam (by native_decide) e (carry hm s (.rfl' q)))

#print axioms wait_read
end Smb.Level.Play
