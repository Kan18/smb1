import Smb.Level.Play.EndingRead

/-!
# How many frames the ending of 1-1 takes

`Ending q c`: what holds `q` frames in. The sum of `q` and what is left on the game timer is at least 1770 all the time, and `Stage`
says how far the star flag has got. From there at least 1910 - `q` frames are left: with `n` on the timer it takes `n` + 140, for the
last digit's test 1, for the points `n` + 1, for the flag 31 + 1 and for the wait behind it 106 (`waitLeft`). `Checked` lists the
frame checks that this rests on, and `Checked.next` is one frame.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def Fit (C : Cells) (r : Ram) : Prop := ∀ d ∈ C, d.2.mem (r d.1) = true

theorem Fit.append {C C' : Cells} {r : Ram} (h : Fit C r) (h' : Fit C' r) : Fit (C ++ C') r :=
  fun d hd => (List.mem_append.1 hd).elim (h d) (h' d)
theorem Fit.left {C C' : Cells} {r : Ram} (h : Fit (C ++ C') r) : Fit C r := fun d hd => h d (List.mem_append_left _ hd)
theorem Fit.right {C C' : Cells} {r : Ram} (h : Fit (C ++ C') r) : Fit C' r := fun d hd => h d (List.mem_append_right _ hd)
theorem Fit.cons {a : UInt16} {v : VS} {C : Cells} {r : Ram} (h : v.mem (r a) = true) (h' : Fit C r) : Fit ((a, v) :: C) r :=
  fun d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ h) (h' d)
theorem Fit.nil {r : Ram} : Fit [] r := fun _ h => absurd h List.not_mem_nil

/-- The checks of the frames. -/
structure Checked : Prop where
  kind : ∀ k d, passing.frameOk endHints (EndKind.start k d) (d.mode k) (cutsOf (d.joints k)) = true
  kindStart : ∀ k d, passing.startOk (watched (EndKind.start k d) (d.mode k)) = true
  early : passing.frameOk endHints earlyStart earlyMode (cutsOf earlyJoints) = true
  earlyS : passing.startOk (watched earlyStart earlyMode) = true
  idle : passing.frameOk endHints idleStart idleMode (cutsOf idleJoints) = true
  idleS : passing.startOk (watched idleStart idleMode) = true
  after : ∃ hints, passing.frameOk hints afterStart idleMode (cutsOf afterJoints) = true
  afterS : passing.startOk (watched afterStart idleMode) = true

/-! ## What a frame needs at its start -/

def Busy (r : Ram) : Prop := r 0x0E = 5 ∨ r 0x0E = 6

theorem lows_fit {r : Ram} (m : passing.Mem r) : Fit lows r := by
  have h := (clock_mem (passing_mem.1 m)).slots
  have k {u : UInt8} (h : u < 0x30) : (VS.set (bytesFrom 0 48)).mem u = true := by
    have : (allBytes.all fun u => !decide (u < 0x30) || (VS.set (bytesFrom 0 48)).mem u) = true := by native_decide
    simpa [h] using List.all_eq_true.1 this u (mem_allBytes u)
  exact .cons (k (h _ (by decide))) (.cons (k (h _ (by decide))) (.cons (k (h _ (by decide))) .nil))

theorem walks_mem {r : Ram} (m : passing.Mem r) (h : ¬ Busy r) : walks.2.mem (r 0x0E) = true := by
  have k : (allBytes.all fun u => !(gAt clock.G 0x0E).mem u || u == 5 || u == 6 || walks.2.mem u) = true := by native_decide
  have := List.all_eq_true.1 k _ (mem_allBytes (r 0x0E))
  have g := (passing_mem.1 m).glob 0x0E
  simp only [Busy, not_or] at h
  simpa [g, h.1, h.2] using this

theorem ends_mem {r : Ram} : ends.2.mem (r 0x0E) = true ↔ Busy r := by simp [ends, VS.mem, Busy]

theorem busy_of {d : EndKind} (hd : d ≠ .early) {r : Ram} {C : Cells} (h : Fit (C ++ d.busy) r) : Busy r :=
  ends_mem.1 (h.right (0x0E, ends.2) (by simp [EndKind.busy, hd, ends]))

section
variable {k : Slot} {r : Ram}

theorem tail_of_before {d : EndKind} {S : List UInt8} (h : Fit (before k d S) r) :
    Fit (others k) r ∧ Fit castle r ∧ r (idOf k) = 0x31 ∧ r (onOf k) = 1 ∧ r 0x746 ∈ S ∧ Fit d.busy r := by
  have h1 := h.left.right
  refine ⟨h.left.left.left, h.left.left.right, ?_, ?_, ?_, h.right⟩
  · simpa [VS.mem] using h1 (idOf k, .set [0x31]) (by simp)
  · simpa [VS.mem] using h1 (onOf k, .set [1]) (by simp)
  · simpa [VS.mem] using h1 (0x746, .set S) (by simp)

theorem before_of {d : EndKind} {S : List UInt8} (h : Fit (others k) r) (h2 : Fit castle r) (h3 : r (idOf k) = 0x31) (h4 : r (onOf k) = 1)
    (h5 : r 0x746 ∈ S) (h6 : Fit d.busy r) : Fit (before k d S) r :=
  ((h.append h2).append (.cons (by simp [VS.mem, h3]) (.cons (by simp [VS.mem, h4]) (.cons (by simpa [VS.mem] using h5) .nil)))).append h6

/-- `$746` known better, or the same cells for another kind. -/
theorem before_to {d d' : EndKind} {S S' : List UInt8} (h : Fit (before k d S) r) (h5 : r 0x746 ∈ S') (hb : Fit d'.busy r) : Fit (before k d' S') r := by
  obtain ⟨a, b, c, d, _, _⟩ := tail_of_before h
  exact before_of a b c d h5 hb

theorem start_of {d : EndKind} {S : List UInt8} (m : passing.Mem r) (h : Fit (before k d S) r) (hc : Fit (d.cells k) r) : Fit (d.start k) r := by
  obtain ⟨a, b, c, d, _, _⟩ := tail_of_before h
  exact ((((lows_fit m).append b).append a).append (.cons (by simp [VS.mem, c]) (.cons (by simp [VS.mem, d]) .nil))).append hc
end

theorem passing_oneOne : passing.spec = oneOne := passing_spec.trans main_spec

/-- One frame, from a check. -/
theorem run_frame_of {st : Cells} {m : Follow} {hints : String} {js : List (Joint passing × Follow)} (hs : passing.startOk (watched st m) = true)
    (hp : passing.frameOk hints st m (cutsOf js) = true) {c : Plan.Core} (he : Entry passing.Between c) (h : Fit st c.p.ram)
    (n : Needs m js c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ (Entry passing.Between c' ∧ Trail m (effsOf js) c.p.ram c'.p.ram ∨ Entry passing.Off c') := by
  have x := Area.handler hs hp (Area.routine passing_loader) he h (Area.no_exit rfl c) n
  rw [passing_oneOne] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  exact ⟨n1, e.ram.imp (fun i => ⟨{ e with ram := i.1 }, i.2⟩) fun i => { e with ram := i }⟩

theorem free_needs {d : EndKind} {k : Slot} : ∀ j ∈ (d.lead k).map (·, d.mode k) ++ (d.task k).map (·, d.modeB k) ++
    (turnsOf k.val 6).map (·, d.modeB k) ++ (d.taken k).map (·, d.gone) ++ [(lateJoint, d.modeB k)], ∀ r, j.1.need r := by
  have turn {a b : Nat} {j : Joint passing} (h : j ∈ turnsOf a b) (r : Ram) : j.need r := by
    obtain ⟨i, rfl⟩ := mem_turns h; exact trivial
  intro j hj r
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hj
  rcases hj with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl
  · simp only [EndKind.lead, List.mem_append] at hi
    rcases hi with hi | hi
    · split at hi
      · rw [List.mem_singleton.1 hi]; cases d <;> first | trivial | exact alive_need _ _ r
      · cases hi
    · exact turn hi r
  · cases d <;> simp only [EndKind.task, List.mem_cons, List.not_mem_nil, or_false] at hi
    · rcases hi with rfl | rfl | rfl <;> trivial
    · rw [hi]; trivial
    · rw [hi]; trivial
  · exact turn hi r
  · simp only [EndKind.taken] at hi
    split at hi
    · rcases List.mem_cons.1 hi with rfl | hi
      · cases d <;> trivial
      · simp only [goneTurns, List.mem_map, List.mem_cons] at hi
        obtain ⟨u, hu, rfl⟩ := hi
        show u.need r
        rcases hu with rfl | hu
        · trivial
        · exact turn hu r
    · cases hi
  · trivial

theorem kind_needs {k : Slot} {d : EndKind} {r : Ram} (w : d = .wait → Waiting k r) : Needs (d.mode k) (d.joints k) r := by
  have rest := fun m r => Needs.trivial (m := m) (free_needs (d := d) (k := k)) r
  have back {r a : Ram} (s : (d.mode k).Still r a) (w : d = .wait → Waiting k r) : d = .wait → Waiting k a := by
    rintro rfl
    have e1 : a (waitOf k) = r (waitOf k) := s.1 _ (by simp [EndKind.mode, EndKind.held])
    have e2 : a 0x77F = r 0x77F := s.1 _ (by simp [EndKind.mode, EndKind.held])
    unfold Waiting at w ⊢; rw [e1, e2]; exact w rfl
  have main {r : Ram} (w : d = .wait → Waiting k r) : Needs (d.mode k) ((d.ticks k).map (·, d.mode k) ++ ((d.lead k).map (·, d.mode k) ++ (d.task k).map (·, d.modeB k) ++
    (turnsOf k.val 6).map (·, d.modeB k) ++ (d.taken k).map (·, d.gone) ++ [(lateJoint, d.modeB k)])) r := by
    by_cases hd : d = .wait
    · rw [EndKind.ticks, ite_eq_left hd]
      exact ⟨fun _ => rest _ _, fun a s => ⟨back s w hd, fun b _ => rest _ _⟩⟩
    · rw [EndKind.ticks, ite_eq_right hd]; exact rest _ _
  have e : d.joints k = (sortJoint, d.mode k) :: ((d.ticks k).map (·, d.mode k) ++ ((d.lead k).map (·, d.mode k) ++ (d.task k).map (·, d.modeB k) ++
    (turnsOf k.val 6).map (·, d.modeB k) ++ (d.taken k).map (·, d.gone) ++ [(lateJoint, d.modeB k)])) := by
    simp only [EndKind.joints, List.cons_append, List.append_assoc]
  rw [e]
  exact ⟨fun _ => main w, fun a s => ⟨trivial, fun b (hb : b = a) => hb ▸ main (back s w)⟩⟩

theorem Checked.run (K : Checked) {k : Slot} {d : EndKind} {S : List UInt8} {c : Plan.Core} (he : Entry passing.Between c) (h : Fit (before k d S) c.p.ram)
    (hc : Fit (d.cells k) c.p.ram) (w : d = .wait → Waiting k c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ (Entry passing.Between c' ∧ Trail (d.mode k) (effsOf (d.joints k)) c.p.ram c'.p.ram ∨ Entry passing.Off c') :=
  run_frame_of (K.kindStart k d) (K.kind k d) he (start_of he.ram.mem h hc) (kind_needs w)

/-! ## What is left -/

/-- Frames left of the wait `$796+k` = `t`, which goes down each 21 frames, with `$77F` = `p`. -/
def waitLeft (t p : UInt8) : Nat := if t = 0 then 1 else 21 * (t.toNat - 1) + if p ≤ 0x80 then p.toNat + 1 else 1

theorem waited_left {k : Slot} {r r' : Ram} (h6 : r (waitOf k) ≤ 6) (h : Waited k r r') :
    waitLeft (r (waitOf k)) (r 0x77F) ≤ waitLeft (r' (waitOf k)) (r' 0x77F) + 1 ∧ r' (waitOf k) ≤ 6 := by
  have t1 : (allBytes.all fun t => (bytesFrom 1 128).all fun p => decide (waitLeft t p ≤ waitLeft t (p - 1) + 1)) = true := by native_decide
  have t2 : ((bytesFrom 2 5).all fun t => turns.all fun p => decide (waitLeft t p ≤ waitLeft (t - 1) 0x14 + 1 ∧ t - 1 ≤ 6)) = true := by native_decide
  simp only [List.all_eq_true, decide_eq_true_eq] at t1 t2
  rcases h with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
  · rw [a, b]; exact ⟨by omega, h6⟩
  · rw [a, c]; exact ⟨t1 _ (mem_allBytes _) _ b, h6⟩
  · rw [c, d]; exact t2 _ b _ a

theorem wait_long (p : UInt8) : 106 ≤ waitLeft 6 p := by
  unfold waitLeft
  rw [ite_eq_right (by decide)]
  have : (6 : UInt8).toNat = 6 := rfl
  split <;> omega

theorem wait_over {t p : UInt8} (h6 : t ≤ 6) (h : ¬ (t ≠ 0 ∧ t ≤ 6 ∧ (t = 1 → p ∉ turns))) : waitLeft t p = 1 := by
  have k : (allBytes.all fun p => !turns.contains p || waitLeft 1 p == 1) = true := by native_decide
  by_cases t0 : t = 0
  · rw [t0]; rfl
  · have : t = 1 ∧ p ∈ turns := by
      refine Classical.byContradiction fun n => h ⟨t0, h6, fun e m => n ⟨e, m⟩⟩
    rw [this.1]
    simpa [this.2] using List.all_eq_true.1 k p (mem_allBytes p)

/-- How far the ending has got, `q` frames in. -/
inductive Stage (q : Nat) (r : Ram) : Prop
  /-- Mario is on his way, and there is no star flag. -/
  | early (h : Fit (plain .early [0]) r)
  /-- He has arrived, and there is no star flag. -/
  | idle (h : Fit (plain .digit [0, 1]) r)
  /-- A power-up has taken the star flag's slot. -/
  | after (h : Fit (behind .digit [0, 1, 2, 3, 4]) r)
  /-- He is on his way, and the star flag waits. -/
  | walk (k : Slot) (h : Fit (before k .early [0]) r) (top : r (topOf k) = 0x90)
  | digit (k : Slot) (h : Fit (before k .digit [0, 1]) r) (top : r (topOf k) = 0x90)
  | points (k : Slot) (h : Fit (before k .digit [2]) r) (top : r (topOf k) = 0x90) (left : 1771 ≤ q + count r)
  | raise (k : Slot) (h : Fit (before k .digit [3]) r) (low : 0x71 ≤ (r (topOf k)).toNat) (high : (r (topOf k)).toNat ≤ 0x90)
      (left : 1910 ≤ q + ((r (topOf k)).toNat - 0x71) + 107)
  | wait (k : Slot) (h : Fit (before k .digit [4]) r) (short : r (waitOf k) ≤ 6) (left : 1910 ≤ q + waitLeft (r (waitOf k)) (r 0x77F))

structure Ending (q : Nat) (c : Plan.Core) : Prop where
  entry : Entry passing.Between c
  /-- Known until Mario arrives. -/
  slow : ¬ Busy c.p.ram → c.p.ram 0x787 ≤ 0x18
  total : 1770 ≤ q + count c.p.ram
  stage : Stage q c.p.ram

theorem passing_fits : passing.fitsClock = true := by native_decide

/-- A frame on the way takes at most 1 off the timer, and `$746` stays 0. -/
theorem walk_count {c c' : Plan.Core} (he : Entry passing.Between c) (hb : ¬ Busy c.p.ram) (hs : c.p.ram 0x787 ≤ 0x18) (h0 : c.p.ram 0x746 = 0)
    {n : Nat} (t : Tick oneOne c n c') (he' : Entry passing.Between c') : c'.p.ram 0x787 ≤ 0x18 ∧ count c.p.ram ≤ count c'.p.ram + 1 := by
  have x := Area.clock_runs passing_fits he ⟨clock_mem (passing_mem.1 he.ram.mem), hs⟩ h0 (fun e => hb (.inl e)) (tick_of main_spec t) he'.ram.mem.base.2.1
  exact ⟨x.1.clock, x.2.2.1⟩

theorem behind_after {d : EndKind} (hd : d ≠ .early) {S : List UInt8} (hS : ∀ u ∈ S, u ∈ ([0, 1, 2, 3, 4] : List UInt8)) {r : Ram}
    (h : ∀ x ∈ behind d S, x.2.mem (r x.1) = true) : Fit (behind .digit [0, 1, 2, 3, 4]) r := by
  have : behind .digit S = behind d S := by simp [behind, EndKind.busy, hd]
  exact behind_wider (this ▸ h) hS

theorem fit_top {C : Cells} {k : Slot} {r : Ram} (h : Fit (C ++ [(topOf k, .set [0x90])]) r) : Fit C r ∧ r (topOf k) = 0x90 :=
  ⟨h.left, by simpa [VS.mem] using h.right _ (List.mem_singleton.2 rfl)⟩

theorem busy_fit {d : EndKind} {r : Ram} (h : Busy r) : Fit d.busy r := by
  unfold EndKind.busy
  split
  · exact .nil
  · exact .cons (ends_mem.2 h) .nil

theorem no_busy {r : Ram} : Fit EndKind.early.busy r := .nil

/-- **One frame.** Until frame 1910 play goes on, or it ends in a death or a change of area. -/
theorem Checked.next (K : Checked) {q : Nat} {c : Plan.Core} (hq : q < 1910) (E : Ending q c) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ ((q + 1 < 1910 → Ending (q + 1) c') ∧ Entry passing.Between c' ∨ Entry passing.Off c') := by
  obtain ⟨he, slow, total, stage⟩ := E
  have m := he.ram.mem
  -- behind a frame with `$0E` at 5 or 6
  have fin {c' : Plan.Core} (e' : Entry passing.Between c') (b : Busy c'.p.ram) (tot : 1770 ≤ q + 1 + count c'.p.ram) (s : Stage (q + 1) c'.p.ram) :
      Ending (q + 1) c' := ⟨e', fun n => absurd b n, tot, s⟩
  have cell {v : List UInt8} {a : UInt16} (h : c.p.ram a ∈ v) : (VS.set v).mem (c.p.ram a) = true := by simpa [VS.mem] using h
  -- the last digit is looked at
  have digit (k : Slot) (h : Fit (before k .digit [0, 1]) c.p.ram) (top : c.p.ram (topOf k) = 0x90) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ ((q + 1 < 1910 → Ending (q + 1) c') ∧ Entry passing.Between c' ∨ Entry passing.Off c') := by
    obtain ⟨_, _, _, _, h5, h6⟩ := tail_of_before h
    have x := K.run (d := .digit) he h (.cons (h6 ends (by simp [EndKind.busy])) (.cons (cell h5) (.cons (by simp [VS.mem, top]) .nil))) (fun e => by cases e)
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
    · refine ⟨n1, .inl ⟨fun _ => ?_, e'⟩⟩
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
      n = 1 ∧ ((q + 1 < 1910 → Ending (q + 1) c') ∧ Entry passing.Between c' ∨ Entry passing.Off c') := by
    have x := run_frame_of (js := idleJoints) K.idleS K.idle he (((lows_fit m).append h.left.left).append
      (.cons (ends_mem.2 (busy_of (d := .digit) (by decide) h)) (.cons (h.left.right _ (List.mem_singleton.2 rfl)) .nil)))
      (Needs.trivial (fun j hj r => by simp only [idleJoints, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> trivial) _)
    refine ⟨x.1, fun n c' t => ?_⟩
    obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
    · refine ⟨n1, .inl ⟨fun _ => ?_, e'⟩⟩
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
        exact ⟨n1, .inl ⟨fun _ => fin e' (busy_of (d := .digit) (by decide) r.1) (by omega) (.after r.1), e'⟩⟩
      · exact ⟨n1, .inr o⟩
    · obtain ⟨_, _, _, _, h5, _⟩ := tail_of_before h
      exact digit k (before_to h (by simp only [List.mem_singleton] at h5; simp [h5]) (busy_fit b)) top
    · exact digit k h top
    · -- the timer is turned into points
      obtain ⟨_, _, _, _, h5, _⟩ := tail_of_before h
      have x := K.run (d := .points) he h (.cons (ends_mem.2 b) (.cons (cell h5) (.cons (by simp [VS.mem, top]) .nil))) (fun e => by cases e)
      refine ⟨x.1, fun n c' t => ?_⟩
      obtain ⟨n1, ⟨e', t⟩ | o⟩ := x.2 n c' t
      · refine ⟨n1, .inl ⟨fun _ => ?_, e'⟩⟩
        obtain ⟨paid, r⟩ := points_read h t
        have tot : 1771 ≤ q + 1 + count c'.p.ram ∨ c'.p.ram 0x746 = 3 ∧ 1771 ≤ q := by
          rcases paid with ⟨_, p⟩ | ⟨p, p'⟩
          · exact .inl (by omega)
          · exact .inr ⟨p, by omega⟩
        have tot' : 1770 ≤ q + 1 + count c'.p.ram := by omega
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
        · refine ⟨n1, .inl ⟨fun _ => ?_, e'⟩⟩
          obtain ⟨cnt, r⟩ := top_read h t
          rcases r with ⟨f, tp⟩ | ⟨f, w⟩ | f
          · have b' := busy_of (d := .top) (by decide) (show Fit (before k .top [3]) c'.p.ram from f)
            exact fin e' b' (by omega) (.raise k f (by rw [tp]; exact low) (by rw [tp]; exact high) (by rw [tp]; omega))
          · have b' := busy_of (d := .top) (by decide) (show Fit (before k .top [4]) c'.p.ram from f)
            have := wait_long (c'.p.ram 0x77F)
            rw [h71, show (0x71 : UInt8).toNat = 113 from rfl] at left
            exact fin e' b' (by omega) (.wait k f (by rw [w]; decide) (by rw [w]; omega))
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
        · refine ⟨n1, .inl ⟨fun _ => ?_, e'⟩⟩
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
        · refine ⟨n1, .inl ⟨fun _ => ?_, e'⟩⟩
          obtain ⟨cnt, r⟩ := wait_read h t
          rcases r with ⟨f, tp⟩ | f
          · have b' := busy_of (d := .wait) (by decide) (show Fit (before k .wait [4]) c'.p.ram from f)
            obtain ⟨l, s⟩ := waited_left short tp
            exact fin e' b' (by omega) (.wait k f s (by omega))
          · have f := behind_after (d := .wait) (by decide) (by decide) f
            exact fin e' (busy_of (d := .digit) (by decide) f) (by omega) (.after f)
        · exact ⟨n1, .inr o⟩
      · -- the wait is over, and so are the 1910 frames
        have one := wait_over short w
        have x := K.run (d := .last) he h (.cons (ends_mem.2 b) (.cons (cell h5) .nil)) (fun e => by cases e)
        refine ⟨x.1, fun n c' t => ?_⟩
        obtain ⟨n1, ⟨e', _⟩ | o⟩ := x.2 n c' t
        · exact ⟨n1, .inl ⟨fun _ => by omega, e'⟩⟩
        · exact ⟨n1, .inr o⟩
  · -- he is on his way
    have away : ¬ Fit EndKind.digit.busy c.p.ram := fun h => b (ends_mem.1 (h ends (by simp [EndKind.busy])))
    have went {c' : Plan.Core} {n : Nat} (h0 : c.p.ram 0x746 = 0) (t : Tick oneOne c n c') (e' : Entry passing.Between c') (s : Stage (q + 1) c'.p.ram) : Ending (q + 1) c' := by
      obtain ⟨a, d⟩ := walk_count he b (slow b) h0 t e'
      exact ⟨e', fun _ => a, by omega, s⟩
    rcases stage with h | h | h | ⟨k, h, top⟩ | ⟨k, h, top⟩ | ⟨k, h, top, left⟩ | ⟨k, h, low, high, left⟩ | ⟨k, h, short, left⟩
    · have h0 : c.p.ram 0x746 = 0 := by simpa [VS.mem] using h.left.right _ (List.mem_singleton.2 rfl)
      have x := run_frame_of (js := earlyJoints) K.earlyS K.early he (((lows_fit m).append h.left.left).append
        (.cons (walks_mem m b) (.cons (by simp [VS.mem, h0]) .nil)))
        (Needs.trivial (fun j hj r => by simp only [earlyJoints, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> trivial) _)
      refine ⟨x.1, fun n c' t => ?_⟩
      obtain ⟨n1, ⟨e', tr⟩ | o⟩ := x.2 n c' t
      · refine ⟨n1, .inl ⟨fun _ => went h0 t e' ?_, e'⟩⟩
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
      · refine ⟨n1, .inl ⟨fun _ => went h0 t e' ?_, e'⟩⟩
        rcases early_star h tr with r | r
        · exact .walk k r.1 ((r.2 _ (by simp)).trans top)
        · have f : Fit (behind .early [0]) c'.p.ram := r.1
          exact .early ((f.left.left.left.append f.left.right).append f.right)
      · exact ⟨n1, .inr o⟩
    · exact absurd h.right away
    · exact absurd h.right away
    · exact absurd h.right away
    · exact absurd h.right away

#print axioms Checked.next
end Smb.Level.Play
