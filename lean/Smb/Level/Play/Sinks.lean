import Smb.Level.Play.Steps

/-!
# Where `$0E` is 3, the count `$6DE` is `$30`

`Sinks` is kept by every mode and by every cut of `Frames`, so it holds after any frame. The way down the pipe starts from there.
Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall

def Sinks (r : Ram) : Prop := r 0x0E = 3 → r 0x6DE = 0x30

theorem Sinks.of_ne {r : Ram} (h : ¬ Down r) : Sinks r := fun e => absurd (.inr e) h

theorem Sinks.same {r r' : Ram} (h : Sinks r) (e : r' 0x0E = r 0x0E) (d : r' 0x6DE = r 0x6DE) : Sinks r' := fun k => d.trans (h (e.symm.trans k))

/-- A condition that every mode and every cut keeps. -/
theorem Trip.inv {g e : Bool} (Q : Ram → Prop) : ∀ {m : Follow} {es : List (Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram},
    (∀ m' ∈ m :: es.map (·.2.2), ∀ x y, m'.Still x y → Q x → Q y) → (∀ s ∈ es, ∀ x y, s.2.1 x y → Q x → Q y) → Trip g e m es r r' → Q r → Q r'
  | _, [], _, _, hm, _, t, q => hm _ List.mem_cons_self _ _ t.2 q
  | m, s :: es, _, _, hm, hs, t, q => by
    have rest {x y : Ram} (t : Trip g e s.2.2 es x y) (q : Q x) : Q y :=
      Trip.inv Q (fun m' h => hm m' (List.mem_cons_of_mem _ h)) (fun s' h => hs s' (List.mem_cons_of_mem _ h)) t q
    rcases t with ⟨_, t⟩ | ⟨_, _, h⟩ | ⟨a, b, h1, h2, t⟩
    · refine Trip.inv Q (fun m' h => hm m' ?_) (fun s' h => hs s' (List.mem_cons_of_mem _ h)) t q
      simp only [List.map_cons, List.mem_cons] at h ⊢
      exact h.imp id .inr
    · exact hm _ List.mem_cons_self _ _ h q
    · exact rest t (hs _ List.mem_cons_self _ _ h2 (hm _ List.mem_cons_self _ _ h1 q))

/-- The mode follows the count, and `$0E` does not get 3 in it. -/
def Follow.sinks (m : Follow) : Bool :=
  m.held.contains 0x6DE && (m.held.contains 0x0E || m.loose.any fun c => c.1 == 0x0E && !c.2.mem 3)

theorem sinks_still {m : Follow} (h : Follow.sinks m = true) {x y : Ram} (s : m.Still x y) (q : Sinks x) : Sinks y := by
  simp only [Follow.sinks, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨h1, h2 | ⟨c, hc, e, h3⟩⟩ := h
  · exact q.same (s.1 _ h2) (s.1 _ h1)
  · rcases s.2 c hc with k | k
    · rw [e] at k; exact q.same k (s.1 _ h1)
    · intro w; rw [e, w, h3] at k; cases k

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {ex : List UInt16}

/-- Every mode and cut of a head or a tail keeps it. -/
def Keeping (m : Follow) (js : List (Station A)) : Prop :=
  (∀ m' ∈ m :: js.map (·.2.2), Follow.sinks m' = true) ∧ ∀ j ∈ js, ∀ x y, j.2.1.eff x y → Sinks x → Sinks y

theorem Keeping.trip {g e : Bool} {m : Follow} {js : List (Station A)} (h : Keeping m js) {r r' : Ram} (t : Trip g e m (effs2 js) r r') (q : Sinks r) : Sinks r' := by
  refine Trip.inv Sinks (fun m' hm x y s => sinks_still (h.1 m' ?_) s) (fun s hs x y => ?_) t q
  · simpa [effs2] using hm
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    exact h.2 j hj x y

theorem moving_sinks : Follow.sinks (moving ex) = true := by simp [Follow.sinks, moving, his, loading, airs, VS.mem]
theorem pushed_sinks : Follow.sinks (pushed ex) = true := moving_sinks
theorem foes_sinks {lo : Cells} : Follow.sinks (foes ex lo) = true := by simp [Follow.sinks, foes, his, loading]

theorem struck_sinks {vs : List UInt8} (h : 3 ∉ vs) {x y : Ram} (s : Struck vs x y) : Sinks y := fun e => absurd (e ▸ s.1) h
theorem load_sinks {x y : Ram} (s : LoadEff A x y) (q : Sinks x) : Sinks y := q.same (s.2 _ (by decide)) (s.2 _ (by decide))

theorem keep_frozen {m : Follow} (h : Follow.sinks m = true) : Keeping waiting (k.frozen m) := by
  constructor
  · simp only [Area.Kit.frozen, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro m' (rfl | rfl | rfl)
    · decide
    · decide
    · exact h
  · simp only [Area.Kit.frozen, List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl) x y s q
    · have s : y = x := s
      rw [s]; exact q
    · have s : Tocked x y := s
      exact q.same (s.2.2.2 _ (by decide) (by decide)) (s.2.2.2 _ (by decide) (by decide))

theorem keep_runs {t j : Joint A} (ht : ∀ x y, t.eff x y → Sinks x → Sinks y) (hj : ∀ x y, j.eff x y → Sinks x → Sinks y) :
    Keeping waiting (k.runs t j ex) := by
  constructor
  · simp only [Area.Kit.runs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro m' (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · decide
    · decide
    · decide
    · exact moving_sinks
    · exact moving_sinks
    · exact moving_sinks
    · exact pushed_sinks
  · simp only [Area.Kit.runs, List.mem_cons, List.not_mem_nil, or_false]
    rintro j' (rfl | rfl | rfl | rfl | rfl | rfl) x y s q
    · have s : y = x := s
      rw [s]; exact q
    · exact ht x y s q
    · exact hj x y s q
    · have s := k.aim_eff _ _ s
      exact q.same (s _ (by decide)) (s _ (by decide))
    · exact fun _ => (k.sink_eff _ _ s).2.1
    · have s : Push.Pushed x y := s
      exact q.same (s.1 _ (by decide)) (s.1 _ (by decide))

theorem keep_dies : Keeping dying k.dies := by
  constructor
  · simp only [Area.Kit.dies, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro m' (rfl | rfl | rfl | rfl) <;> decide
  · simp only [Area.Kit.dies, List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl | rfl) x y s q
    · have s : y = x := s
      rw [s]; exact q
    · have s : y = x := s
      rw [s]; exact q
    · obtain ⟨_, _, _, _, o⟩ : Scroll.Scrolled x y := s
      exact q.same (o _ (by decide)) (o _ (by decide))

theorem keep_size : Keeping (foes [0x70B, 0x70D] small) k.tailSize := by
  constructor
  · simp only [Area.Kit.tailSize, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self]
    rintro m' rfl; exact foes_sinks
  · simp only [Area.Kit.tailSize, List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl) x y s q
    · exact struck_sinks (by decide) s
    · exact load_sinks s q
theorem keep_anim : Keeping (foes [0x70B, 0x70D] small) k.tailAnim := by
  constructor
  · simp only [Area.Kit.tailAnim, List.map_cons, List.mem_cons]
    rintro m' (rfl | rfl | h)
    · exact foes_sinks
    · exact foes_sinks
    · exact keep_size.1 m' (List.mem_cons_of_mem _ h)
  · simp only [Area.Kit.tailAnim, List.mem_cons]
    rintro j (rfl | h) x y s q
    · have s : Grown x y := s
      exact q.same (s.2.2.2 _ (by decide) (by decide)) (s.2.2.2 _ (by decide) (by decide))
    · exact keep_size.2 j h x y s q
theorem keep_still : Keeping (foes [0x70B] small) k.tailStill := by
  constructor
  · simp only [Area.Kit.tailStill, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self]
    rintro m' rfl; exact foes_sinks
  · simp only [Area.Kit.tailStill, List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl) x y s q
    · exact struck_sinks (by decide) s
    · exact load_sinks s q
theorem keep_back : Keeping (foes [0x70B] []) k.tailBack := by
  constructor
  · simp only [Area.Kit.tailBack, List.map_cons, List.mem_cons]
    rintro m' (rfl | rfl | h)
    · exact foes_sinks
    · exact foes_sinks
    · exact keep_still.1 m' (List.mem_cons_of_mem _ h)
  · simp only [Area.Kit.tailBack, List.mem_cons]
    rintro j (rfl | h) x y s q
    · exact struck_sinks (by decide) s
    · exact keep_still.2 j h x y s q
theorem keep_open : Keeping openMode k.tailOpen := by
  constructor
  · simp only [Area.Kit.tailOpen, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro m' (rfl | rfl | rfl | rfl | rfl) <;> exact foes_sinks
  · simp only [Area.Kit.tailOpen, List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl | rfl | rfl) x y s q
    · exact struck_sinks (by decide) s
    · exact struck_sinks (by decide) s
    · have s : y = x := s.1
      rw [s]; exact q
    · exact load_sinks s q
theorem keep_tdies : Keeping dead k.tailDies := by
  constructor
  · simp only [Area.Kit.tailDies, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self]
    rintro m' rfl; decide
  · simp only [Area.Kit.tailDies, List.mem_cons, List.not_mem_nil, or_false]
    rintro j rfl x y s q
    exact load_sinks s q

theorem sinks_tick {x y : Ram} (s : k.tickJ.eff x y) (q : Sinks x) : Sinks y := by
  have s : Tocked x y := s
  exact q.same (s.2.2.2 _ (by decide) (by decide)) (s.2.2.2 _ (by decide) (by decide))
theorem sinks_inc {x y : Ram} (s : k.incJ.eff x y) (q : Sinks x) : Sinks y := by
  have s : Counted x y := s
  exact q.same (s.2 _ (by decide)) (s.2 _ (by decide))
theorem sinks_move {x y : Ram} (s : k.moveJ.eff x y) (q : Sinks x) : Sinks y := by
  have s : Stepped x y := s
  exact q.same (s.same _ (by decide) (by decide)) (s.same _ (by decide) (by decide))
theorem sinks_size {x y : Ram} (s : k.sizeJ.eff x y) (q : Sinks x) : Sinks y := by
  have s : Sizing x y := s
  exact q.same (s.same _ (by decide) (by decide)) (s.same _ (by decide) (by decide))
end
end Smb.Level.Play
