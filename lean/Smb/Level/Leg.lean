import Smb.Hardware.Final

/-!
# Legs: timing statements about real handler runs that compose

The object every leg talks about is the cartridge itself: entry states of the NMI handler
(`Plan.Core`), and the relation `Tick S c n c'` "some clean handler run from `c` returns into the
entry state `c'`, costing `n` frames", for any device. There is no shared game model here. A small
model is a private tool of one leg's proof (`Smb.Level.Local`), so two legs may use different
models, and neither has to say anything about states outside its leg.

A `Cls` is a class of entry states with a clock: `A q c` says the state `c` may be met with `q`
frames charged since frame 32. A leg from `A` to `E` by deadline `T` says: from a state of `A`,
until the run meets a state of `E`, every handler run is fault-free, regular and quiet (the event
`S.out` does not show). The lower bound is in `E`'s clock: a class such as
`fun q c => 1255 ≤ q ∧ AtPole c` cannot be met early, so an early arrival is *not* an exit of the
leg and the proof has to rule it out.

`bound_of_graph` chains legs into the level's acceptance theorem. Its nodes are the interface
classes, and nothing else is shared between the legs. For a later level the same theorem is used
with another `Spec`, more nodes and a later deadline.
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware

/-- A class of entry states, with the frames charged since frame 32. -/
abbrev Cls := Nat → Plan.Core → Prop

/-- A clean handler run from `c` returns into `c'`, costing `n` frames: two if it clears the area, one
otherwise. A leg quantifies over every `Tick`, so the cost has to be exact. If a clearing run could also
cost one, the TAS would leave at charge 1,907 and no set of legs could reach 1,910. -/
def Tick (S : Spec) (c : Plan.Core) (n : Nat) (c' : Plan.Core) : Prop :=
  ∃ (δ : Type) (_ : Device δ) (t : Mach δ) (k : Nat), t.core = c ∧ t.Done k ∧ S.Clean t k ∧
    c' = enterCore (Mach.run k t).core ∧ ((n = 1 ∧ ¬ t.Clears k) ∨ (n = 2 ∧ t.Clears k))

/-- No clean prefix of a handler run from `c` trips a guard, breaks what the NES side needs, or
shows the event. -/
def Safe (S : Spec) (c : Plan.Core) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Mach δ), t.core = c → ∀ k, t.Inside k → S.Clean t k →
    (Mach.run k t).p.bad = false ∧ RegPc δ t k ∧ S.out (Mach.run k t).p.ram = false

theorem Tick.pos {S : Spec} {c c' : Plan.Core} {n : Nat} (h : Tick S c n c') : 0 < n := by
  obtain ⟨_, _, _, _, _, _, _, _, h | h⟩ := h <;> omega

/-- The states met from `c₀`, entered at time `q₀`, while no state of `E` has been met after it. -/
inductive Until (S : Spec) (E : Cls) (q₀ : Nat) (c₀ : Plan.Core) : Nat → Plan.Core → Prop
  | start : Until S E q₀ c₀ q₀ c₀
  | tick {q n : Nat} {c c' : Plan.Core} : Until S E q₀ c₀ q c → (q = q₀ ∨ ¬ E q c) → Tick S c n c' →
      Until S E q₀ c₀ (q + n) c'

theorem Until.le {S : Spec} {E : Cls} {q₀ q : Nat} {c₀ c : Plan.Core} (h : Until S E q₀ c₀ q c) : q₀ ≤ q := by
  induction h with
  | start => exact Nat.le_refl _
  | tick _ _ _ ih => omega

/-- **A leg.** From `A` until `E`, before the deadline `T`, every handler run is safe. -/
def Leg (S : Spec) (T : Nat) (A E : Cls) : Prop :=
  ∀ q₀ c₀, A q₀ c₀ → ∀ q c, Until S E q₀ c₀ q c → q < T → (q = q₀ ∨ ¬ E q c) → Safe S c

namespace Leg
variable {S : Spec} {T : Nat} {A A' B E E' : Cls}

/-- **Proving a leg** with an invariant of its own. -/
theorem of_inv (I : Cls) (start : ∀ q c, A q c → I q c) (safe : ∀ q c, q < T → I q c → Safe S c)
    (step : ∀ q c n c', q < T → I q c → Tick S c n c' → q + n < T → I (q + n) c' ∨ E (q + n) c') :
    Leg S T A E := by
  intro q₀ c₀ ha q c path
  have key : q < T → (q = q₀ ∨ ¬ E q c) → I q c := by
    induction path with
    | start => exact fun _ _ => start _ _ ha
    | @tick q n c c' p hne ht ih =>
      intro hq hn
      have hp := ht.pos
      have hle := p.le
      rcases step q c n c' (by omega) (ih (by omega) hne) ht hq with h | h
      · exact h
      · rcases hn with hn | hn
        · omega
        · exact absurd h hn
  exact fun hq hn => safe q c hq (key hq hn)

theorem mono (h : Leg S T A E) (ha : ∀ q c, A' q c → A q c) (he : ∀ q c, q < T → E q c → E' q c) :
    Leg S T A' E' := by
  intro q₀ c₀ h0 q c path hq hn
  have lift : q < T → Until S E q₀ c₀ q c := by
    induction path with
    | start => exact fun _ => .start
    | @tick q n c c' _ hne ht ih =>
      exact fun hq => .tick (ih (by omega) hne (by omega))
        (hne.imp id fun hh ho => hh (he _ _ (by omega) ho)) ht
  exact h q₀ c₀ (ha _ _ h0) q c (lift hq) hq (hn.imp id fun hh ho => hh (he _ _ hq ho))

/-- A sooner deadline asks for less. -/
theorem deadline {T' : Nat} (h : Leg S T A E) (ht : T' ≤ T) : Leg S T' A E :=
  fun q₀ c₀ h0 q c path hq hn => h q₀ c₀ h0 q c path (by omega) hn

/-- Two entry classes with the same exits. -/
theorem or (h : Leg S T A E) (h' : Leg S T A' E) : Leg S T (fun q c => A q c ∨ A' q c) E :=
  fun q₀ c₀ h0 => h0.elim (h q₀ c₀) (h' q₀ c₀)

/-- A path either has not met `B` before its end, or goes on from a state of `B` it met. -/
theorem split {q₀ q : Nat} {c₀ c : Plan.Core} (p : Until S E q₀ c₀ q c) :
    Until S (fun q c => B q c ∨ E q c) q₀ c₀ q c ∨
      ∃ q₁ c₁, q₀ ≤ q₁ ∧ B q₁ c₁ ∧ Until S E q₁ c₁ q c := by
  induction p with
  | start => exact Or.inl .start
  | @tick q n c c' p hne ht ih =>
    rcases ih with h | ⟨q₁, c₁, hq, hb, h⟩
    · by_cases hb : B q c
      · exact Or.inr ⟨q, c, p.le, hb, .tick .start (Or.inl rfl) ht⟩
      · rcases hne with e | hne
        · exact Or.inl (.tick h (Or.inl e) ht)
        · exact Or.inl (.tick h (Or.inr fun hh => hh.elim hb hne) ht)
    · refine Or.inr ⟨q₁, c₁, hq, hb, .tick h ?_ ht⟩
      have := h.le
      exact hne.imp (fun e => by omega) id

/-- **Cutting a leg in two** at an intermediate class. -/
theorem comp (h : Leg S T A (fun q c => B q c ∨ E q c)) (h' : Leg S T B E) : Leg S T A E := by
  intro q₀ c₀ ha q c path hq hn
  rcases split (B := B) path with p | ⟨q₁, c₁, hle, hb, p⟩
  · by_cases hb : B q c
    · exact h' q c hb q c .start hq (Or.inl rfl)
    · exact h q₀ c₀ ha q c p hq (hn.imp id fun hh ho => ho.elim hb hh)
  · exact h' q₁ c₁ hb q c p hq (hn.imp (fun e => by have := p.le; omega) id)

end Leg

/-! ## The level's theorem from its legs -/

/-- **A level from a graph of legs.** The nodes are clocked classes. The first handler entry is in
some node at time 0, and each node has a leg whose exits are states of nodes. -/
theorem bound_of_graph (S : Spec) (T : Nat) {ι : Type} (A : ι → Cls)
    (start : ∀ c, Boot.Start c → ∃ i, A i 0 c)
    (leg : ∀ i, Leg S T (A i) (fun q c => ∃ j, A j q c)) :
    S.Bound (32 + T + 1) := by
  refine timed S (fun q c => ∃ i q₀ c₀, A i q₀ c₀ ∧ Until S (fun q c => ∃ j, A j q c) q₀ c₀ q c ∧
      (q = q₀ ∨ ¬ ∃ j, A j q c)) T ?_ ?_ ?_
  · intro c hc
    obtain ⟨i, hi⟩ := start c hc
    exact ⟨i, 0, c, hi, .start, Or.inl rfl⟩
  · rintro q t hq ⟨i, q₀, c₀, ha, p, hn⟩ k hin hcl
    exact leg i q₀ c₀ ha q _ p hq hn _ t rfl k hin hcl
  · rintro q t hq ⟨i, q₀, c₀, ha, p, hn⟩ k hd hcl
    classical
    let n := if t.Clears k then 2 else 1
    have tick : Tick S t.core n (enterCore (Mach.run k t).core) := by
      refine ⟨_, _, t, k, rfl, hd, hcl, rfl, ?_⟩
      by_cases h : t.Clears k
      · exact Or.inr ⟨by simp [n, h], h⟩
      · exact Or.inl ⟨by simp [n, h], h⟩
    refine ⟨q + n, ?_, ?_⟩
    · by_cases h : t.Clears k
      · exact Or.inr ⟨by simp [n, h], h⟩
      · exact Or.inl (by simp [n, h])
    · by_cases hj : ∃ j, A j (q + n) (enterCore (Mach.run k t).core)
      · obtain ⟨j, hj⟩ := hj
        exact ⟨j, q + n, _, hj, .start, Or.inl rfl⟩
      · exact ⟨i, q₀, c₀, ha, .tick p hn tick, Or.inr hj⟩

#print axioms Leg.of_inv
#print axioms bound_of_graph
end Smb.Level
