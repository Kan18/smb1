import Smb.Level.Surface.LateMove
import Smb.Level.Surface.LateSlots
import Smb.Level.Surface.LateTurn0

/-! # Slot 0's turn, and the end of slot 1's -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- What the end of slot `k`'s turn says. -/
structure Turned (k : Foe) (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAF08 0xF9 (.set [k.x]) c
  tl : Has (turnC k) c.p.ram
  self : Walker n c.p.ram k
  others : ∀ a ∈ looks ++ wholeOf (1 - k), c.p.ram a = r a
  same : ∀ a ∈ saved, c.p.ram a = r a

theorem turn_plain : ([0, 1] : List Foe).all (fun k => plain (turnC k) && plain (backC ++ turnC k)) = true := by native_decide
theorem turn_plain1 {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) : plain (turnC k) = true := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 turn_plain k hk)).1
theorem turn_plain2 {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) : plain (backC ++ turnC k) = true := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 turn_plain k hk)).2

theorem keptAll {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {a : UInt16} (h : a ∈ looks ++ wholeOf (1 - k) ∨ a ∈ wholeOf k) : a ∈ allKept.held := by
  have := List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => (looks ++ wholeOf (1 - k) ++ wholeOf k).all fun a => allKept.held.contains a) = true) k hk
  simpa using List.all_eq_true.1 this a (by rcases h with h | h; exact List.mem_append_left _ h; exact List.mem_append_right _ h)

/-- The return at `$D6D5`. -/
theorem back_run {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} {c : Plan.Core} (h : Here 0xD6D5 0xF7 (.set [k.x]) c)
    (b : Has backC c.p.ram) (t : Has (turnC k) c.p.ram) (w : Walker n c.p.ram k) : Thru late.spec V c (Turned k n c.p.ram) := by
  refine (way (List.all_eq_true.1 mid_back k hk) h (b.app t)).mono ?_
  rintro c' ⟨h', t', kept, s⟩
  exact ⟨h', Has.unsort (l := turnC k) t' (turn_plain1 hk), w.same fun a ha => kept a (keptAll hk (.inr ha)), fun a ha => kept a (keptAll hk (.inl ha)), s⟩

theorem Turned.after {k : Foe} {n : Nat} {r r' : Ram} {c : Plan.Core} (h : Turned k n r' c) (o : ∀ a ∈ looks ++ wholeOf (1 - k), r' a = r a)
    (s : ∀ a ∈ saved, r' a = r a) : Turned k n r c :=
  ⟨h.here, h.tl, h.self, fun a ha => (h.others a ha).trans (o a ha), fun a ha => (h.same a ha).trans (s a ha)⟩

/-- **From `$C8FA` to the end of the turn.** -/
theorem rest_run {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xC8FA 0xF7 (.set [k.x]) c)
    (b : Has backC c.p.ram) (t : Has (turnC k) c.p.ram) (w : Has (offC k) c.p.ram ∨ Has (deadC k) c.p.ram ∨ (Has (liveC k) c.p.ram ∧ Strolled n c.p.ram k)) :
    Thru late.spec V c (Turned k (n + 1) c.p.ram) := by
  have go {pre : Cells} {posts : List Cells} {x : Foe}
      (hx : 1 - k = x) (hp : late.familiesOk (turnR [k.val]) (.set [k.x]) 0xC8FA 0xD6D5 0xF7
        (famOf (8 :: turnStack ++ looks ++ wholeOf x) [tailCase (turnC k) pre posts]) = true) (hv : Has pre c.p.ram)
      (q : ∀ l ∈ posts, ∀ r', Has l r' → Walker (n + 1) r' k) : Thru late.spec V c (Turned k (n + 1) c.p.ram) := by
    subst hx
    refine (across hp (List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => (8 :: turnStack ++ looks ++ wholeOf (1 - k)).all (· < 0x800)) = true) k hk)
      (List.mem_singleton.2 rfl) h (hv.app t).sort).bind ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    refine (back_run hk h' (b.same fun d hd => same _ ?_) post.right (q l' hl' _ post.left)).mono fun c2 T => T.after (fun a ha => same a ?_) fun a ha => same a ?_
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_)))
      simp only [backC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp
    · rcases List.mem_append.1 ha with ha | ha
      · exact List.mem_append_left _ (List.mem_append_right _ ha)
      · exact List.mem_append_right _ ha
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ (saved_stack ha))))
  rcases w with w | w | ⟨w, p⟩
  · have q : ∀ l ∈ [offC k], ∀ r', Has l r' → Walker (n + 1) r' k := by simp only [List.forall_mem_singleton]; exact fun _ => .off
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact go rfl move0_off w q
    · exact go rfl move1_off w q
  · have q : ∀ l ∈ [offC k, deadC k], ∀ r', Has l r' → Walker (n + 1) r' k := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨fun _ => .off, fun _ => .dead⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact go rfl move0_dead w q
    · exact go rfl move1_dead w q
  · exact (move_run hk hn h b t w p).mono fun c' ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩

/-- **Into `$C8E0` with a live goomba.** -/
theorem in_run {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c)
    (t : Has (turnC k) c.p.ram) (l : Has (liveC k) c.p.ram) :
    Thru late.spec V c fun c' => Here 0xC8E0 0xF7 (.set [k.x]) c' ∧ Has backC c'.p.ram ∧ Has (turnC k) c'.p.ram ∧
      (∀ a ∈ allKept.held, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  refine (way (List.all_eq_true.1 mid_in k hk) h (l.app t)).mono ?_
  rintro c' ⟨h', t', kept, s⟩
  have t' := Has.unsort (l := backC ++ turnC k) t' (turn_plain2 hk)
  exact ⟨h', t'.left, t'.right, kept, s⟩

/-- **Slot 0's turn.** -/
theorem turn0_run {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [(0 : Foe).x]) c)
    (t : Has (turnC 0) c.p.ram) (w : Walker n c.p.ram 0) : Thru late.spec V c (Turned 0 (n + 1) c.p.ram) := by
  have go {cs : List Case} {pre : Cells} {posts : List Cells}
      (hp : late.familiesOk (turnR [0]) (.set [0]) 0xAF05 0xAF08 0xF9 (famOf (bodyStack ++ looks ++ wholeOf 1) cs) = true)
      (hc : tailCase (turnC 0) pre posts ∈ cs) (hv : Has pre c.p.ram) (q : ∀ l ∈ posts, ∀ r', Has l r' → Walker (n + 1) r' 0) :
      Thru late.spec V c (Turned 0 (n + 1) c.p.ram) := by
    refine (across hp (by native_decide) hc h (hv.app t).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    refine ⟨h', post.right, q l' hl' _ post.left, fun a ha => same a ?_, fun a ha => same a ?_⟩
    · rw [List.append_assoc]; exact List.mem_append_right _ ha
    · exact List.mem_append_left _ (List.mem_append_left _ (saved_stack ha))
  cases w with
  | off w => exact go turn0_still List.mem_cons_self w (by simp only [List.forall_mem_singleton]; exact fun _ => .off)
  | flag w => exact go turn0_still (List.mem_cons_of_mem _ List.mem_cons_self) w (by simp only [List.forall_mem_singleton]; exact fun _ => .flag)
  | dead w => exact go turn0_dead List.mem_cons_self w (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨fun _ => .off, fun _ => .dead⟩)
  | live w p =>
    refine (in_run (k := 0) (by decide) h t w).bind ?_
    rintro c1 ⟨h1, b1, t1, kept, s1⟩
    have w1 : Has (liveC 0) c1.p.ram := w.same fun d hd => kept _ (by revert d; decide)
    have p1 : Strolled n c1.p.ram 0 := p.same fun a ha => kept a (by revert a; decide)
    refine (across run0_live (by native_decide) (List.mem_singleton.2 rfl) h1 (w1.app t1).sort).bind ?_
    rintro c2 ⟨h2, ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    have p2 : Strolled n c2.p.ram 0 := p1.same fun a ha => same a (List.mem_append_right _ ha)
    refine (rest_run (k := 0) (by decide) hn h2 (b1.same fun d hd => same _ ?_) post.right ?_).mono fun c3 T =>
      T.after (fun a ha => (same a ?_).trans (kept a (keptAll (by decide) (.inl ha)))) fun a ha => (same a ?_).trans (s1 a ha)
    · revert d; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl
      · exact .inl post.left
      · exact .inr (.inr ⟨post.left, p2⟩)
      · exact .inr (.inl post.left)
    · refine List.mem_append_left _ ?_; rw [List.append_assoc]; exact List.mem_append_right _ ha
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (saved_stack ha))))

#print axioms rest_run
#print axioms turn0_run

end Smb.Level.Surface
