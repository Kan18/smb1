import Smb.Level.Play.Frame

/-!
# A frame in normal control: paused, or counted

`Area.Checks.counted`: from normal control (`Calm`) a run of the handler either is paused, and then every cell that says where Mario, the
screen and the loader are is as it was (`waiting.Still`), or the frame counter `$09` has gone up and the bounds of `Area.Checks.frame`
hold with the next index. So the index can count the runs that are not paused. The checks are those of `Area.Checks`.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X readX)

/-- Normal control, from the start or after an interruption. -/
structure Calm (F : Nat → X → Nat → Prop) (n : Nat) (r : Ram) : Prop where
  hale : Hale r
  engine : r 0x0E = 8
  run : Back n r ∨ Open F n r

variable {F : Nat → X → Nat → Prop} {n : Nat} {r r' : Ram}

theorem Calm.timer (h : Calm F n r) : r 0x747 = 0 := h.run.elim (·.timer) (·.timer)
theorem Calm.before (h : Calm F n r) : Before F n r := .inr (.inr ⟨h.hale, .inr (h.run.imp (⟨h.engine, ·⟩) (⟨h.engine, ·⟩))⟩)
theorem Calm.up (h : Calm F n r) : ¬ Down r := by
  rintro (e | e) <;> rw [h.engine] at e <;> cases e

/-- In normal control `Before` is `Calm`. -/
theorem Before.inPlay (h : Before F n r) (e : r 0x0E = 8) : Calm F n r := by
  rcases h with (h | h) | h | ⟨g, h | h | h⟩
  · rw [e] at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h.1
  · rcases h with h | h | h <;> (have := h.1; rw [e] at this; cases this)
  · exact ⟨g, e, .inl h.2⟩
  · exact ⟨g, e, .inr h.2⟩

/-- A paused run keeps the index. -/
theorem Calm.still (h : Calm F n r) (s : waiting.Still r r') : Calm F n r' := by
  have q := waiting_quiet s
  exact (h.before.drift q.drift (fun a ha => q.keep a (by revert a; decide)) (.inr (q.keep _ (by decide))) (.inr (.inl (q.keep _ (by decide))))
    (.inl (q.keep _ (by decide)))).inPlay ((q.keep _ (by decide)).trans h.engine)

/-- What the enemies leave: the frame counter, and `$747` is 0 if he goes down a pipe. -/
structure Behindhand (v : UInt8) (r : Ram) : Prop where
  count : r 0x09 = v
  timer : r 0x747 = 0 ∨ r 0x0E ≠ 3

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {v : UInt8}

theorem behind_same (e : ∀ a ∈ [0x09, 0x747, 0x0E], r' a = r a) (h : Behindhand v r) : Behindhand v r' :=
  ⟨(e _ (by decide)).trans h.count, by rw [e 0x747 (by decide), e 0x0E (by decide)]; exact h.timer⟩

theorem behind_foes {ex : List UInt16} {lo : Cells} (s : (foes ex lo).Still r r') : Behindhand v r → Behindhand v r' :=
  behind_same fun a ha => (foes_quiet s).keep a (List.mem_append_left _ (by revert a; decide))

theorem behind_struck {vs : List UInt8} (hv : 3 ∉ vs) (s : Struck vs r r') (h : Behindhand v r) : Behindhand v r' :=
  ⟨(s.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide)).trans h.count, .inr fun e => hv (e ▸ s.1)⟩

theorem behind_load (s : LoadEff A r r') : Behindhand v r → Behindhand v r' := behind_same fun a ha => s.2 a (by revert a; decide)

theorem behind_open (t : Trip true true openMode (effs2 k.tailOpen) r r') : Behindhand v r → Behindhand v r' := by
  refine Trip.inv (Behindhand v) (fun m' hm x y s => ?_) (fun e he x y s => ?_) t
  · simp only [effs2, Area.Kit.tailOpen, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact behind_foes s
  · simp only [effs2, Area.Kit.tailOpen, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact behind_struck (by decide) s
    · exact behind_struck (by decide) s
    · have s : y = x := s.1
      rw [s]; exact id
    · exact behind_load s

theorem behind_back (t : Trip true true (foes [0x70B] []) (effs2 k.tailBack) r r') : Behindhand v r → Behindhand v r' := by
  refine Trip.inv (Behindhand v) (fun m' hm x y s => ?_) (fun e he x y s => ?_) t
  · simp only [effs2, Area.Kit.tailBack, Area.Kit.tailStill, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact behind_foes s
  · simp only [effs2, Area.Kit.tailBack, Area.Kit.tailStill, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact behind_struck (by decide) s
    · exact behind_struck (by decide) s
    · exact behind_load s

/-- The head of a frame that is not paused. -/
theorem behind_head {ex : List UInt16} (hex : ∀ a ∈ ex, a = 0x756) (z : r 0x747 = 0)
    (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ ex)) r r') : Behindhand (r 0x09 + 1) r' := by
  obtain ⟨a, b, c, d, y, z', h1, h2, h3, h4, h5, h6, h7⟩ := runs_head hex t
  obtain ⟨_, u⟩ := ready_inc h1 h2 h3
  obtain ⟨_, _, es, _⟩ := runs_end hex h5 h6 h7
  have ed {a : UInt16} (ha : a ∈ [0x0E, 0x747, 9, 0x70B, 0x70D, 0x756]) : d a = c a := h4.same a (outside ha).1 (outside ha).2
  refine ⟨?_, .inl ?_⟩
  · rw [es _ (by simp), ed (by decide), h3.1 _ (by decide), h2.1, h1.1 _ (by decide)]
  · rw [es _ (by simp), ed (by decide), u, z]

/-- What a run does: it is paused, or it counts. -/
def PausedOr (w : Prop) (A : Area) (F : Nat → X → Nat → Prop) (s0 n b l : Nat) (r r' : Ram) : Prop :=
  waiting.Still r r' ∨ (r' 0x09 = r 0x09 + 1 ∧ (r' 0x747 = 0 ∨ r' 0x0E ≠ 3)) ∧ Next w A F s0 n b l r'

/-- **A frame in normal control.** -/
theorem Area.Checks.counted {N b l : Nat} (K : A.Checks k) (R : Runner k.lane N F) (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N)
    {c : Plan.Core} (he : Entry A.Between c) (B : Calm F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top)
    (hl : l + 3 < 0xFF00) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Entry (fun r => A.Between r ∧ PausedOr k.watch A F s0 n b l c.p.ram r ∧ Sinks r) c' := by
  have room := k.room
  have sk := Sinks.of_ne B.up
  have hb3 : k.watch → b + 3 < 16 * A.lastCol := fun i => by have := room i; have := hb i; omega
  obtain ⟨g, h8, h | h⟩ := B
  · refine K.step K.h8 K.tBack (by decide) he ?_ (Kit.need_count hN hn T hl g h.size h8 (by simp) (.inl h.pot)) (fun r' t => .inl (gate_end t (by simp)))
      (Q := fun s => (Hale s ∧ Back (n + 1) s) ∧ Behindhand (c.p.ram 0x09 + 1) s)
      (fun s kn t => have x := Kit.back_head t T hl g h h8; ⟨x.1, x.2, behind_head (by simp) h.timer t⟩) (fun s T => Kit.need_back hb T)
      (fun s r' kn t T q =>
        have x := Kit.back_tail t T hb3 q.1.1 q.1.2 (back_zero k.downs_ok kn).2
        have y := behind_back t q.2
        .inr ⟨⟨y.count, y.timer⟩, x.1.of_never, x.2⟩)
      (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_back sk
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, h8, h.timer, h.size]
  · have dk := k.dry _ he.ram.mem
    refine K.step K.hOpen K.tOpen (by decide) he ?_ (Kit.need_count hN hn T hl g h.size h8 (by simp) (.inr ⟨F, R, h, dk⟩)) (fun r' t => .inl (gate_end t (by simp)))
      (Q := fun s => (Hale s ∧ Open F (n + 1) s) ∧ Behindhand (c.p.ram 0x09 + 1) s)
      (fun s kn t => have x := Kit.open_head R hn t T hl g h h8 dk; ⟨x.1, x.2, behind_head (by simp) h.timer t⟩) (fun s T => Kit.need_open hb T)
      (fun s r' kn t T q =>
        have x := Kit.open_tail R t T hb3 q.1.1 q.1.2 (open_engine k.downs_ok kn)
        have y := behind_open t q.2
        .inr ⟨⟨y.count, y.timer⟩, x⟩)
      (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_open sk
    simp only [stOpen, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl | rfl) <;> simp [VS.mem, h8, h.timer, h.size, h.star]
end

#print axioms Area.Checks.counted
end Smb.Level.Play
