import Smb.Level.Play.EndingFrames
import Smb.Level.Phase

/-!
# The ending of 1-1, counted in moves of `$77F`

`Metered M n c` is `Ending` with the number of moves of `$77F` in place of the number of frames, and `M` in place of 1770. The wait at the end is counted down
when `$77F` starts over, each 21 moves. The flag is at the top at move `M` + 33 or later, the wait starts with the next one, and
its end is then not before move `endMove M`: `due_wait`. `Checked.meter` is one frame that moves `$77F`, `Metered.rest` one that is paused.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- The move before which the ending is not over, with `M` moves gone or left on the timer. -/
def endMove (M : Nat) : Nat := 21 * ((M + 54) / 21) + 106

theorem due_wait {M n : Nat} (h : M + 34 ≤ n) : endMove M ≤ n + waitLeft 6 (phase n) := by
  have s := phase_sum n
  have small : phase n ≤ 0x80 := by have := phase_le n; revert this; generalize phase n = u; intro _; bv_decide
  unfold endMove waitLeft
  rw [ite_eq_right (by decide), ite_eq_left small, show (6 : UInt8).toNat = 6 from rfl]
  omega

/-- How far the ending has got, `q` moves of `$77F` in. -/
inductive Meter (M : Nat) (q : Nat) (r : Ram) : Prop
  /-- Mario is on his way, and there is no star flag. -/
  | early (h : Fit (plain .early [0]) r)
  /-- He has arrived, and there is no star flag. -/
  | idle (h : Fit (plain .digit [0, 1]) r)
  /-- A power-up has taken the star flag's slot. -/
  | after (h : Fit (behind .digit [0, 1, 2, 3, 4]) r)
  /-- He is on his way, and the star flag waits. -/
  | walk (k : Slot) (h : Fit (before k .early [0]) r) (top : r (topOf k) = 0x90)
  | digit (k : Slot) (h : Fit (before k .digit [0, 1]) r) (top : r (topOf k) = 0x90)
  | points (k : Slot) (h : Fit (before k .digit [2]) r) (top : r (topOf k) = 0x90) (left : M + 1 ≤ q + count r)
  | raise (k : Slot) (h : Fit (before k .digit [3]) r) (low : 0x71 ≤ (r (topOf k)).toNat) (high : (r (topOf k)).toNat ≤ 0x90)
      (left : M + 33 ≤ q + ((r (topOf k)).toNat - 0x71))
  | wait (k : Slot) (h : Fit (before k .digit [4]) r) (short : r (waitOf k) ≤ 6) (left : endMove M ≤ q + waitLeft (r (waitOf k)) (r 0x77F))

structure Metered (M : Nat) (q : Nat) (c : Plan.Core) : Prop where
  entry : Entry passing.Between c
  /-- Known until Mario arrives. -/
  slow : ¬ Busy c.p.ram → c.p.ram 0x787 ≤ 0x18
  total : M ≤ q + count c.p.ram
  stage : Meter M q c.p.ram

/-- **One frame that moves `$77F`.** Before move `endMove M` play goes on, or it ends in a death or a change of area. -/
theorem Checked.meter (K : Checked) {M q : Nat} {c : Plan.Core} (E : Metered M q c) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ ((q + 1 < endMove M → c'.p.ram 0x77F = phase (q + 1) → Metered M (q + 1) c') ∧ Entry passing.Between c' ∨ Entry passing.Off c') := by
  obtain ⟨he, slow, total, stage⟩ := E
  have m := he.ram.mem
  -- behind a frame with `$0E` at 5 or 6
  have fin {c' : Plan.Core} (e' : Entry passing.Between c') (b : Busy c'.p.ram) (tot : M ≤ q + 1 + count c'.p.ram) (s : Meter M (q + 1) c'.p.ram) :
      Metered M (q + 1) c' := ⟨e', fun n => absurd b n, tot, s⟩
  have cell {v : List UInt8} {a : UInt16} (h : c.p.ram a ∈ v) : (VS.set v).mem (c.p.ram a) = true := by simpa [VS.mem] using h
  -- the last digit is looked at
  have digit (k : Slot) (h : Fit (before k .digit [0, 1]) c.p.ram) (top : c.p.ram (topOf k) = 0x90) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ ((q + 1 < endMove M → c'.p.ram 0x77F = phase (q + 1) → Metered M (q + 1) c') ∧ Entry passing.Between c' ∨ Entry passing.Off c') := by
    obtain ⟨_, _, _, _, h5, h6⟩ := tail_of_before h
    have x := K.run (d := .digit) he h (.cons (h6 ends (by simp [EndKind.busy])) (.cons (cell h5) (.cons (by simp [VS.mem, top]) .nil))) (fun e => by cases e)
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
    · refine ⟨n1, .inl ⟨fun _ _ => ?_, e'⟩⟩
      rcases digit_read (before_to h (by revert h5; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => h.elim .inl fun h => .inr (.inl h)) h6) t with r | r
      · have cnt : count c'.p.ram = count c.p.ram := has_count r (by simp [digitCells])
        have f : Fit (before k .digit [0, 1, 2]) c'.p.ram := r.1
        obtain ⟨_, _, _, _, i5, i6⟩ := tail_of_before f
        have tp : c'.p.ram (topOf k) = 0x90 := (r.2 _ (by simp)).trans top
        have b := busy_of (d := .digit) (by decide) f
        by_cases two : c'.p.ram 0x746 = 2
        · exact fin e' b (by omega) (.points k (before_to f (by simp [two]) i6) tp (by omega))
        · exact fin e' b (by omega) (.digit k (before_to f (by simpa [two] using i5) i6) tp)
      · have cnt : count c'.p.ram = count c.p.ram := has_count r (by decide)
        have f := behind_after (d := .digit) (by decide) (by decide) r.1
        exact fin e' (busy_of (d := .digit) (by decide) f) (by omega) (.after f)
    · exact ⟨n1, .inr o⟩
  have idle (h : Fit (plain .digit [0, 1]) c.p.ram) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ ((q + 1 < endMove M → c'.p.ram 0x77F = phase (q + 1) → Metered M (q + 1) c') ∧ Entry passing.Between c' ∨ Entry passing.Off c') := by
    have x := run_frame_of (js := idleJoints) K.idleS K.idle he (((lows_fit m).append h.left.left).append
      (.cons (ends_mem.2 (busy_of (d := .digit) (by decide) h)) (.cons (h.left.right _ (List.mem_singleton.2 rfl)) .nil)))
      (Needs.trivial (fun j hj r => by simp only [idleJoints, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> trivial) _)
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
    · refine ⟨n1, .inl ⟨fun _ _ => ?_, e'⟩⟩
      rcases idle_read h t with r | ⟨k, r⟩
      · have cnt : count c'.p.ram = count c.p.ram := has_count r (by decide)
        exact fin e' (busy_of (d := .digit) (by decide) r.1) (by omega) (.idle r.1)
      · have cnt : count c'.p.ram = count c.p.ram := has_count r (by decide)
        obtain ⟨f, tp⟩ := fit_top r.1
        exact fin e' (busy_of (d := .digit) (by decide) f) (by omega) (.digit k f tp)
    · exact ⟨n1, .inr o⟩
  by_cases b : Busy c.p.ram
  · -- he has arrived
    rcases stage with h | h | h | ⟨k, h, top⟩ | ⟨k, h, top⟩ | ⟨k, h, top, left⟩ | ⟨k, h, low, high, left⟩ | ⟨k, h, short, left⟩
    · refine idle ((h.left.left.append (.cons ?_ .nil)).append (busy_fit b))
      have : c.p.ram 0x746 = 0 := by simpa [VS.mem] using h.left.right _ (List.mem_singleton.2 rfl)
      simp [VS.mem, this]
    · exact idle h
    · obtain ⟨_, after⟩ := K.after
      have x := run_frame_of (js := afterJoints) K.afterS after he ((((lows_fit m).append h.left.left.left).append h.left.left.right).append
        (.cons (ends_mem.2 b) (.cons (h.left.right _ (List.mem_singleton.2 rfl)) .nil)))
        (Needs.trivial (fun j hj r => by simp only [afterJoints, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> trivial) _)
      refine ⟨x.1, fun n c' t => ?_⟩
      obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
      · have r := after_read h t
        have cnt : count c'.p.ram = count c.p.ram := has_count r (by decide)
        exact ⟨n1, .inl ⟨fun _ _ => fin e' (busy_of (d := .digit) (by decide) r.1) (by omega) (.after r.1), e'⟩⟩
      · exact ⟨n1, .inr o⟩
    · obtain ⟨_, _, _, _, h5, _⟩ := tail_of_before h
      exact digit k (before_to h (by simp only [List.mem_singleton] at h5; simp [h5]) (busy_fit b)) top
    · exact digit k h top
    · -- the timer is turned into points
      obtain ⟨_, _, _, _, h5, _⟩ := tail_of_before h
      have x := K.run (d := .points) he h (.cons (ends_mem.2 b) (.cons (cell h5) (.cons (by simp [VS.mem, top]) .nil))) (fun e => by cases e)
      refine ⟨x.1, fun n c' t => ?_⟩
      obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
      · refine ⟨n1, .inl ⟨fun _ _ => ?_, e'⟩⟩
        obtain ⟨paid, r⟩ := points_read h t
        have tot : M + 1 ≤ q + 1 + count c'.p.ram ∨ c'.p.ram 0x746 = 3 ∧ M + 1 ≤ q := by
          rcases paid with ⟨_, p⟩ | ⟨p, p'⟩
          · exact .inl (by omega)
          · exact .inr ⟨p, by omega⟩
        have tot' : M ≤ q + 1 + count c'.p.ram := by omega
        rcases r with ⟨f, tp⟩ | f
        · have f : Fit (before k .points [2, 3]) c'.p.ram := f
          have b' := busy_of (d := .points) (by decide) f
          have tp := tp.trans top
          rcases paid with ⟨p, p'⟩ | ⟨p, p'⟩
          · exact fin e' b' tot' (.points k (before_to f (by simp [p]) (busy_fit b')) tp (by omega))
          · refine fin e' b' tot' (.raise k (before_to f (by simp [p]) (busy_fit b')) ?_ ?_ ?_) <;> rw [tp, show (0x90 : UInt8).toNat = 144 from rfl]
            · decide
            · decide
            · omega
        · have f := behind_after (d := .points) (by decide) (by decide) f
          exact fin e' (busy_of (d := .digit) (by decide) f) tot' (.after f)
      · exact ⟨n1, .inr o⟩
    · obtain ⟨_, _, _, _, h5, _⟩ := tail_of_before h
      by_cases h71 : c.p.ram (topOf k) = 0x71
      · -- the flag is at the top
        have x := K.run (d := .top) he h (.cons (ends_mem.2 b) (.cons (cell h5) (.cons (by simp [VS.mem, h71]) .nil))) (fun e => by cases e)
        refine ⟨x.1, fun n c' t => ?_⟩
        obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
        · refine ⟨n1, .inl ⟨fun _ ph => ?_, e'⟩⟩
          obtain ⟨cnt, r⟩ := top_read h t
          rcases r with ⟨f, tp⟩ | ⟨f, w⟩ | f
          · have b' := busy_of (d := .top) (by decide) (show Fit (before k .top [3]) c'.p.ram from f)
            exact fin e' b' (by omega) (.raise k f (by rw [tp]; exact low) (by rw [tp]; exact high) (by rw [tp]; omega))
          · have b' := busy_of (d := .top) (by decide) (show Fit (before k .top [4]) c'.p.ram from f)
            have := due_wait (M := M) (n := q + 1) (by rw [h71, show (0x71 : UInt8).toNat = 113 from rfl] at left; omega)
            exact fin e' b' (by omega) (.wait k f (by rw [w]; decide) (by rw [w, ph]; exact this))
          · have f := behind_after (d := .top) (by decide) (by decide) f
            exact fin e' (busy_of (d := .digit) (by decide) f) (by omega) (.after f)
        · exact ⟨n1, .inr o⟩
      · -- the flag goes up
        have ne : (c.p.ram (topOf k)).toNat ≠ 113 := fun e => h71 (UInt8.toNat_inj.1 e)
        have rng : (VS.set (bytesFrom 0x72 31)).mem (c.p.ram (topOf k)) = true := by
          have w : (allBytes.all fun u => !(decide (0x72 ≤ u.toNat) && decide (u.toNat ≤ 0x90)) || (VS.set (bytesFrom 0x72 31)).mem u) = true := by native_decide
          have := List.all_eq_true.1 w _ (mem_allBytes (c.p.ram (topOf k)))
          simpa [show 0x72 ≤ (c.p.ram (topOf k)).toNat by omega, high] using this
        have x := K.run (d := .raise) he h (.cons (ends_mem.2 b) (.cons (cell h5) (.cons rng .nil))) (fun e => by cases e)
        refine ⟨x.1, fun n c' t => ?_⟩
        obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
        · refine ⟨n1, .inl ⟨fun _ _ => ?_, e'⟩⟩
          obtain ⟨cnt, r⟩ := raise_read h t
          rcases r with ⟨f, tp⟩ | f
          · have b' := busy_of (d := .raise) (by decide) (show Fit (before k .raise [3]) c'.p.ram from f)
            have : (c'.p.ram (topOf k)).toNat = (c.p.ram (topOf k)).toNat ∨ (c'.p.ram (topOf k)).toNat = (c.p.ram (topOf k)).toNat - 1 := by
              rcases tp with tp | tp
              · exact .inl (by rw [tp])
              · refine .inr ?_
                rw [tp, UInt8.toNat_sub, show (1 : UInt8).toNat = 1 from rfl]
                have := (c.p.ram (topOf k)).toNat_lt
                omega
            exact fin e' b' (by omega) (.raise k f (by omega) (by omega) (by omega))
          · have f := behind_after (d := .raise) (by decide) (by decide) f
            exact fin e' (busy_of (d := .digit) (by decide) f) (by omega) (.after f)
        · exact ⟨n1, .inr o⟩
    · obtain ⟨_, _, _, _, h5, _⟩ := tail_of_before h
      by_cases w : Waiting k c.p.ram
      · -- the wait goes on
        have x := K.run (d := .wait) he h (.cons (ends_mem.2 b) (.cons (cell h5) (.cons (some_mem.2 ⟨w.1, w.2.1⟩) .nil))) (fun _ => w)
        refine ⟨x.1, fun n c' t => ?_⟩
        obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
        · refine ⟨n1, .inl ⟨fun _ _ => ?_, e'⟩⟩
          obtain ⟨cnt, r⟩ := wait_read h t
          rcases r with ⟨f, tp⟩ | f
          · have b' := busy_of (d := .wait) (by decide) (show Fit (before k .wait [4]) c'.p.ram from f)
            obtain ⟨l, s⟩ := waited_left short tp
            exact fin e' b' (by omega) (.wait k f s (by omega))
          · have f := behind_after (d := .wait) (by decide) (by decide) f
            exact fin e' (busy_of (d := .digit) (by decide) f) (by omega) (.after f)
        · exact ⟨n1, .inr o⟩
      · -- the wait is over, and so are the `endMove M` moves
        have one := wait_over short w
        have x := K.run (d := .last) he h (.cons (ends_mem.2 b) (.cons (cell h5) .nil)) (fun e => by cases e)
        refine ⟨x.1, fun n c' t => ?_⟩
        obtain ⟨n1, ⟨e', _⟩ | o⟩ := x.2 n c' t
        · exact ⟨n1, .inl ⟨fun lt _ => absurd lt (by rw [one] at left; omega), e'⟩⟩
        · exact ⟨n1, .inr o⟩
  · -- he is on his way
    have away : ¬ Fit EndKind.digit.busy c.p.ram := fun h => b (ends_mem.1 (h ends (by simp [EndKind.busy])))
    have went {c' : Plan.Core} {n : Nat} (h0 : c.p.ram 0x746 = 0) (t : Tick oneOne c n c') (e' : Entry passing.Between c') (s : Meter M (q + 1) c'.p.ram) : Metered M (q + 1) c' := by
      obtain ⟨a, d⟩ := walk_count he b (slow b) h0 t e'
      exact ⟨e', fun _ => a, by omega, s⟩
    rcases stage with h | h | h | ⟨k, h, top⟩ | ⟨k, h, top⟩ | ⟨k, h, top, left⟩ | ⟨k, h, low, high, left⟩ | ⟨k, h, short, left⟩
    · have h0 : c.p.ram 0x746 = 0 := by simpa [VS.mem] using h.left.right _ (List.mem_singleton.2 rfl)
      have x := run_frame_of (js := earlyJoints) K.earlyS K.early he (((lows_fit m).append h.left.left).append
        (.cons (walks_mem m b) (.cons (by simp [VS.mem, h0]) .nil)))
        (Needs.trivial (fun j hj r => by simp only [earlyJoints, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> trivial) _)
      refine ⟨x.1, fun n c' t => ?_⟩
      obtain ⟨n1, ⟨e', tr⟩ | o⟩ := x.2 n c' t
      · refine ⟨n1, .inl ⟨fun _ _ => went h0 t e' ?_, e'⟩⟩
        rcases early_read h tr with r | ⟨k, r⟩
        · exact .early r.1
        · obtain ⟨f, tp⟩ := fit_top r.1
          exact .walk k f tp
      · exact ⟨n1, .inr o⟩
    · exact absurd h.right away
    · exact absurd h.right away
    · have h0 : c.p.ram 0x746 = 0 := by simpa using (tail_of_before h).2.2.2.2.1
      have x := K.run (d := .early) he h (.cons (walks_mem m b) (.cons (by simp [VS.mem, h0]) (.cons (by simp [VS.mem, top]) .nil))) (fun e => by cases e)
      refine ⟨x.1, fun n c' t => ?_⟩
      obtain ⟨n1, ⟨e', tr⟩ | o⟩ := x.2 n c' t
      · refine ⟨n1, .inl ⟨fun _ _ => went h0 t e' ?_, e'⟩⟩
        rcases early_star h tr with r | r
        · exact .walk k r.1 ((r.2 _ (by simp)).trans top)
        · have f : Fit (behind .early [0]) c'.p.ram := r.1
          exact .early ((f.left.left.left.append f.left.right).append f.right)
      · exact ⟨n1, .inr o⟩
    · exact absurd h.right away
    · exact absurd h.right away
    · exact absurd h.right away
    · exact absurd h.right away

/-- A paused frame leaves these cells alone, and so it keeps the index. -/
def meterCells : List UInt16 := [0x77F, 0x0E, 0x746, 0x787] ++ digitCells ++ stageCells ++ slotCells ++ allSlots.map waitOf

theorem Fit.same {C : Cells} {r r' : Ram} (h : Fit C r) (s : ∀ d ∈ C, r' d.1 = r d.1) : Fit C r' := fun d hd => by rw [s d hd]; exact h d hd

theorem meter_in (k : Slot) : ((before k .early [0] ++ before k .digit [0, 1] ++ before k .digit [2] ++ before k .digit [3] ++ before k .digit [4]).all
    fun d => meterCells.contains d.1) = true := by revert k; decide

theorem Metered.rest {M n : Nat} {c c' : Plan.Core} (E : Metered M n c) (e' : Entry passing.Between c') (s : ∀ a ∈ meterCells, c'.p.ram a = c.p.ram a) : Metered M n c' := by
  have g {a : UInt16} (h : a ∈ meterCells) : c'.p.ram a = c.p.ram a := s a h
  have all {C : Cells} (hC : C.all (fun d => meterCells.contains d.1) = true) (h : Fit C c.p.ram) : Fit C c'.p.ram :=
    h.same fun d hd => g (by simpa using List.all_eq_true.1 hC d hd)
  have cnt : count c'.p.ram = count c.p.ram := by
    simp only [count, g (show 0x7F8 ∈ meterCells by decide), g (show 0x7F9 ∈ meterCells by decide), g (show 0x7FA ∈ meterCells by decide)]
  have eq0E := g (show 0x0E ∈ meterCells by decide)
  have bz : Busy c'.p.ram ↔ Busy c.p.ram := by unfold Busy; rw [eq0E]
  have pin (k : Slot) := by have := meter_in k; simpa only [List.all_append, Bool.and_eq_true] using this
  have t (k : Slot) : topOf k ∈ meterCells := by revert k; decide
  have w (k : Slot) : waitOf k ∈ meterCells := by revert k; decide
  refine ⟨e', fun b => by rw [g (show 0x787 ∈ meterCells by decide)]; exact E.slow fun x => b (bz.2 x), by rw [cnt]; exact E.total, ?_⟩
  rcases E.stage with h | h | h | ⟨k, h, top⟩ | ⟨k, h, top⟩ | ⟨k, h, top, left⟩ | ⟨k, h, low, high, left⟩ | ⟨k, h, short, left⟩
  · exact .early (all (by decide) h)
  · exact .idle (all (by decide) h)
  · exact .after (all (by decide) h)
  · exact .walk k (all (pin k).1.1.1.1 h) ((g (t k)).trans top)
  · exact .digit k (all (pin k).1.1.1.2 h) ((g (t k)).trans top)
  · exact .points k (all (pin k).1.1.2 h) ((g (t k)).trans top) (by rw [cnt]; exact left)
  · exact .raise k (all (pin k).1.2 h) (by rw [g (t k)]; exact low) (by rw [g (t k)]; exact high) (by rw [g (t k)]; exact left)
  · exact .wait k (all (pin k).2 h) (by rw [g (w k)]; exact short) (by rw [g (w k), g (show 0x77F ∈ meterCells by decide)]; exact left)

#print axioms Checked.meter
#print axioms Metered.rest
end Smb.Level.Play
