import Smb.Level.Leg

/-!
# States met on a path from boot

`FromBoot S q c`: `c` is entered at charge `q` on a clean path from boot. A leg keeps it (`Leg.booted`), so every node of a level's graph
may ask for it (`bound_of_paths`), and it brings what an earlier theorem says of *every* path into a later node: `Graph.quiet` is
"before the bound of one goal, its event is not met", for the states of another goal's graph.
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware

/-- On a clean path from boot, `c` is entered at charge `q`. -/
def FromBoot (S : Spec) : Cls := fun q c => ∃ c₀, Boot.Start c₀ ∧ Until S (fun _ _ => False) 0 c₀ q c

theorem FromBoot.start {S : Spec} {c : Plan.Core} (h : Boot.Start c) : FromBoot S 0 c := ⟨c, h, .start⟩

theorem FromBoot.tick {S : Spec} {q n : Nat} {c c' : Plan.Core} : FromBoot S q c → Tick S c n c' → FromBoot S (q + n) c' :=
  fun ⟨c₀, h, p⟩ t => ⟨c₀, h, .tick p (.inr id) t⟩

theorem FromBoot.until {S : Spec} {E : Cls} {q₀ q : Nat} {c₀ c : Plan.Core} (h : FromBoot S q₀ c₀) (p : Until S E q₀ c₀ q c) : FromBoot S q c := by
  induction p with
  | start => exact h
  | tick _ _ t ih => exact ih.tick t

theorem Tick.same {S S' : Spec} (h : S.ok = S'.ok) {c c' : Plan.Core} {n : Nat} (t : Tick S c n c') : Tick S' c n c' := by
  obtain ⟨δ, i, t, k, e, d, cl, r⟩ := t
  exact ⟨δ, i, t, k, e, d, fun j hj => h ▸ cl j hj, r⟩

/-- Two goals with the same assumption have the same paths. -/
theorem FromBoot.same {S S' : Spec} (h : S.ok = S'.ok) {q : Nat} {c : Plan.Core} : FromBoot S q c → FromBoot S' q c := by
  rintro ⟨c₀, b, p⟩
  refine ⟨c₀, b, ?_⟩
  induction p with
  | start => exact .start
  | tick _ ne t ih => exact .tick ih ne (t.same h)

theorem Tick.quiet {S : Spec} {c c' : Plan.Core} {n : Nat} (safe : Safe S c) (t : Tick S c n c') : S.out c'.p.ram = false := by
  obtain ⟨δ, _, t, k, rfl, done, clean, rfl, _⟩ := t
  exact (Lem.enter_out S ((Mach.run k t).core.on ())).trans (safe δ t rfl k done.1 clean).2.2

/-- A leg whose exits also are on a path from boot. -/
theorem Leg.booted {S : Spec} {T : Nat} {A E : Cls} (h : Leg S T A E) :
    Leg S T (fun q c => A q c ∧ FromBoot S q c) fun q c => E q c ∧ FromBoot S q c := by
  intro q₀ c₀ ⟨a, b⟩ q c path hq hn
  have lift : ∀ {q c}, Until S (fun q c => E q c ∧ FromBoot S q c) q₀ c₀ q c → Until S E q₀ c₀ q c := by
    intro q c path
    induction path with
    | start => exact .start
    | tick p ne t ih => exact .tick ih (ne.imp id fun ne e => ne ⟨e, b.until p⟩) t
  exact h q₀ c₀ a q c (lift path) hq (hn.imp id fun ne e => ne ⟨e, b.until path⟩)

section
variable {S : Spec} {T : Nat} {ι : Type} {A : ι → Cls}

/-- In a graph of legs, every state on a path from boot is safe before the deadline. -/
theorem graph_safe (start : ∀ c, Boot.Start c → ∃ i, A i 0 c) (leg : ∀ i, Leg S T (A i) fun q c => ∃ j, A j q c) {q : Nat} {c : Plan.Core}
    (h : FromBoot S q c) (hq : q < T) : Safe S c := by
  classical
  obtain ⟨c₀, b, p⟩ := h
  have key : ∃ i q₁ c₁, A i q₁ c₁ ∧ Until S (fun q c => ∃ j, A j q c) q₁ c₁ q c ∧ (q = q₁ ∨ ¬ ∃ j, A j q c) := by
    clear hq
    induction p with
    | start => obtain ⟨i, hi⟩ := start c₀ b; exact ⟨i, 0, c₀, hi, .start, .inl rfl⟩
    | @tick q n c c' _ _ t ih =>
      obtain ⟨i, q₁, c₁, a, p, ne⟩ := ih
      by_cases e : ∃ j, A j (q + n) c'
      · obtain ⟨j, hj⟩ := e
        exact ⟨j, _, _, hj, .start, .inl rfl⟩
      · exact ⟨i, q₁, c₁, a, .tick p ne t, .inr e⟩
  obtain ⟨i, q₁, c₁, a, p, ne⟩ := key
  exact leg i q₁ c₁ a q c p hq ne

/-- The event of a graph of legs is not met on a path from boot, up to its deadline. -/
theorem graph_late (start : ∀ c, Boot.Start c → ∃ i, A i 0 c) (leg : ∀ i, Leg S T (A i) fun q c => ∃ j, A j q c)
    (boot : ∀ c, Boot.Start c → S.out c.p.ram = false) {q : Nat} {c : Plan.Core} (h : FromBoot S q c) (out : S.out c.p.ram = true) : T < q := by
  obtain ⟨c₀, b, p⟩ := h
  cases p with
  | start => rw [boot _ b] at out; cases out
  | @tick q n c c' p _ t =>
    have := t.pos
    refine Nat.lt_of_not_le fun le => ?_
    rw [t.quiet (graph_safe start leg ⟨c₀, b, p⟩ (by omega))] at out; cases out

/-- **A graph of legs with an end** is one leg from any of its nodes to that end. -/
theorem leg_of_graph {E : Cls} (leg : ∀ i, Leg S T (A i) fun q c => (∃ j, A j q c) ∨ E q c) : Leg S T (fun q c => ∃ i, A i q c) E := by
  classical
  intro q₀ c₀ ⟨i, hi⟩ q c p hq hn
  have key : (q = q₀ ∨ ¬ E q c) → ∃ i q₁ c₁, A i q₁ c₁ ∧ Until S (fun q c => (∃ j, A j q c) ∨ E q c) q₁ c₁ q c ∧
      (q = q₁ ∨ ¬ ((∃ j, A j q c) ∨ E q c)) := by
    clear hq hn
    induction p with
    | start => exact fun _ => ⟨i, q₀, c₀, hi, .start, .inl rfl⟩
    | @tick q n c c' p ne t ih =>
      intro h
      obtain ⟨i, q₁, c₁, a, p', ne'⟩ := ih ne
      by_cases e : ∃ j, A j (q + n) c'
      · obtain ⟨j, hj⟩ := e
        exact ⟨j, _, _, hj, .start, .inl rfl⟩
      · have e' : ¬ E (q + n) c' := h.resolve_left (by have := p.le; have := t.pos; omega)
        exact ⟨i, q₁, c₁, a, .tick p' ne' t, .inr (not_or.2 ⟨e, e'⟩)⟩
  obtain ⟨i, q₁, c₁, a, p', ne⟩ := key hn
  exact leg i q₁ c₁ a q c p' hq ne

/-- `bound_of_graph`, where every node may also ask for a path from boot. -/
theorem bound_of_paths (start : ∀ c, Boot.Start c → ∃ i, A i 0 c)
    (leg : ∀ i, Leg S T (fun q c => A i q c ∧ FromBoot S q c) fun q c => FromBoot S q c → ∃ j, A j q c) : S.Bound (32 + T + 1) := by
  refine bound_of_graph S T (fun i q c => A i q c ∧ FromBoot S q c) (fun c h => (start c h).imp fun _ a => ⟨a, .start h⟩) fun i => ?_
  refine ((leg i).booted.mono (fun q c h => ⟨h, h.2⟩) fun q c _ h => ?_)
  obtain ⟨e, b⟩ := h
  exact (e b).imp fun _ a => ⟨a, b⟩
end

#print axioms graph_late
#print axioms leg_of_graph
#print axioms bound_of_paths
end Smb.Level
