import Smb.Level.Play.SizedFrame

/-!
# A frame of normal control is one run of his routine and at most one push

`Area.Checks.one_move`: from normal control, at any size and in any area with the checks `Area.Checks`, a frame that is not paused is `OneMove`: nothing moves him up to his routine
(`Ready`), it runs once (`Stepped`: scroll and movement are those of `moveRam`), a wall pushes him at most once (`Pushed`), and nothing moves him to the end of the frame (`Drift`), whatever
the frame ends in. A paused one is `NoMove`. The frame counter `$09` tells the two apart. No new check is run: the head is `h8` and the tail `tBack`.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X)

/-- A paused frame. -/
structure NoMove (r r' : Ram) : Prop where
  count : r' 9 = r 9
  drift : Drift r r'

/-- A frame that is not paused. His routine starts in `c` and ends in `d`; the push finds `y` and leaves `z`. -/
structure OneMove (r r' : Ram) : Prop where
  count : r' 9 = r 9 + 1
  run : ∃ c d y z, Ready r c ∧ Stepped c d ∧ Near [] d y ∧ (z = y ∨ Push.Pushed y z) ∧ Drift z r'

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N n b l : Nat} {r r' : Ram}

/-- The head: up to the enemies. -/
theorem OneMove.head (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [])) r r') : OneMove r r' := by
  obtain ⟨a, b', c, d, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := runs_head (by simp) t
  obtain ⟨dr, _, es, _⟩ := runs_end (by simp) h5 h6 h7
  have h4 : Stepped c d := h4
  have h2 : Counted a b' := h2
  refine ⟨?_, c, d, y, z, (ready_inc h1 h2 h3).1, h4, h5, h6, dr⟩
  rw [es _ (by decide), h4.same _ (by decide) (by decide), h3.1 _ (by decide), h2.1, h1.1 _ (by decide)]

/-- The tail: the enemies and the loader do not move him. -/
theorem OneMove.tail {x : Ram} (h : OneMove r x) (t : Trip true true (foes [0x70B] []) (effs2 k.tailBack) x r') : OneMove r r' := by
  refine Trip.inv (OneMove r) (fun m hm x y s h => ?_) (fun e he x y s h => ?_) t h
  · have q : Quiet [0x70B] x y := by
      simp only [Area.Kit.tailBack, Area.Kit.tailStill, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact foes_quiet s
    obtain ⟨c, d, u, z, h1, h2, h3, h4, h5⟩ := h.run
    exact ⟨(q.keep _ (by decide)).trans h.count, c, d, u, z, h1, h2, h3, h4, h5.trans q.drift⟩
  · have q : Drift x y ∧ y 9 = x 9 := by
      simp only [Area.Kit.tailBack, Area.Kit.tailStill, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · have s : Struck _ x y := s
        exact ⟨(struck s).1, (struck s).2.2.2.2 _ (by decide)⟩
      · have s : Struck _ x y := s
        exact ⟨(struck s).1, (struck s).2.2.2.2 _ (by decide)⟩
      · have s : LoadEff A x y := s
        exact ⟨.of_same fun a ha => s.2 a (by revert a; decide), s.2 _ (by decide)⟩
    obtain ⟨c, d, u, z, h1, h2, h3, h4, h5⟩ := h.run
    exact ⟨q.2.trans h.count, c, d, u, z, h1, h2, h3, h4, h5.trans q.1⟩

/-- **A frame from normal control**, at any size, in any area. -/
theorem Area.Checks.one_move (K : A.Checks k) (R : Runner k.lane N F) (hn : n < N) {c c' : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat}
    (t : Tick A.spec c m c') : NoMove c.p.ram c'.p.ram ∨ OneMove c.p.ram c'.p.ram := by
  have dk := k.dry _ he.ram.mem
  refine ((K.step (P := fun r => NoMove c.p.ram r ∨ OneMove c.p.ram r) (Q := OneMove c.p.ram) K.h8 K.tBack (by decide) he ?_ (Kit.loose_needs R hn T hl h dk) (fun r' t => ?_)
    (fun s kn t => ⟨(Kit.loose_head R hn t T hl h dk).1, .head t⟩) (fun s T => Kit.need_back hb T) (fun s r' _ t _ q => .inr (q.tail t))
    (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_back (fun e => by rw [h.engine] at e; cases e)).2 m c' t).2.ram.2.1
  · simp only [st8, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, h.engine, h.timer, h.size]
  · have q := waiting_quiet (gate_end t (by simp))
    exact .inl ⟨q.keep _ (by decide), q.drift⟩
end

#print axioms Area.Checks.one_move
end Smb.Level.Play
