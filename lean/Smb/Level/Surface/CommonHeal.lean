import Smb.Level.Surface.PerchWaking
import Smb.Level.Surface.PrimePath

/-!
# From the hit back to normal control, for `Common.Missing`

With `Sick` = `Sick Raised B` and `Leap` = `Leapt`: `heals`, `waits`, `misses`, `springs`. `Healed` is what is asked for by name:

* `LastFrame` (`PerchWaking.lean`): a fact of the frame in which control comes back: whoever stomps a goomba in it is low.
* `bare`, `none`: of the map and the sixth slot, carried by `Set`.
* `struck`: `Missing.hit` for a tick from `Leapt`.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room

variable {n q B : Nat} {c c' : Plan.Core} {Set : Smb.Level.Cls}

/-! ## The lower row of the floor -/

theorem deep_told : (deepRow.all fun a => (Open.soonSheet.extra.any fun d => d.1 == a && Prize.prizes.all fun p => !d.2.mem p) &&
    Open.lastSheet.extra.any fun d => d.1 == a && Prize.prizes.all fun p => !d.2.mem p) = true := by native_decide

theorem _root_.Smb.Level.Surface.Opened.deep {r : Ram} (h : Opened r) : Deep r := fun a ha p => by
  have t := List.all_eq_true.1 deep_told a ha
  rw [Bool.and_eq_true] at t
  have go {T : Bed.Sheet} (k : (T.extra.any fun d => d.1 == a && Prize.prizes.all fun p => !d.2.mem p) = true) (h : T.Holds r) : False := by
    obtain ⟨d, hd, k⟩ := List.any_eq_true.1 k
    rw [Bool.and_eq_true, beq_iff_eq] at k
    have m := h.1 d hd
    have := List.all_eq_true.1 k.2 _ p
    rw [← k.1] at this; rw [m] at this; cases this
  exact h.elim (go t.1) (go t.2)

/-- **What is still asked for.** -/
structure Healed (B : Nat) (Set : Smb.Level.Cls) : Prop extends LastFrame B Set where
  /-- The two cells of the map that `Opened` leaves open. -/
  bare : ∀ {q c}, Set q c → Void.Bare c.p.ram
  /-- No power-up is there. -/
  none : ∀ {q c}, Set q c → Play.Prize.NoUp c.p.ram
  /-- The tick in which he is hit with a jump that waits. -/
  struck : ∀ {n q c c'}, q < 1415 → Set q c → Leapt n q c → Tick oneOne c 1 c' → Hits.Out c'.p.ram → Dying c' ∨ ∃ n', Sick Raised B n' (q + 1) c'

/-- **`Missing.heals`.** `B` is left of pixel 3130. -/
theorem Healed.heals (H : Healed B Set) (hB : B < 801280) : ∀ {n q c c'}, q < 1416 → Set q c → Sick Raised B n q c → Tick oneOne c 1 c' →
    Dying c' ∨ ∃ n', Path n' (q + 1) c' ∨ Sick Raised B n' (q + 1) c' ∨ Leapt n' (q + 1) c' :=
  Sick.heals raised_heights H.bare (raised_waking H.toLastFrame) (unprized Opened.deep H.none) hB

/-- **`Missing.springs`.** -/
theorem Healed.springs (H : Healed B Set) : ∀ {n q c c'}, q < 1415 → Set q c → Leapt n q c → Tick oneOne c 1 c' →
    Dying c' ∨ (c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6) ∨ ∃ n', Path n' (q + 1) c' ∨ Sick Raised B n' (q + 1) c' ∨ Leapt n' (q + 1) c' := by
  intro n q c c' hq s h t
  rcases ((h.next (by have := h.roamed.clock; omega)).2 1 c' t).2 with g | l
  · cases g with
    | on g => obtain ⟨n', _, p⟩ := g; exact .inr (.inr ⟨n', .inl p⟩)
    | hurt _ o => exact (H.struck hq s h t o).imp id fun ⟨n', k⟩ => .inr ⟨n', .inr (.inl k)⟩
    | leaves d => exact .inr (.inl d)
    | grabs d => exact absurd d (h.no_grab t)
  · exact .inr (.inr ⟨n, .inr (.inr l)⟩)

/-- The five fields fit `Missing` as they stand. -/
example (H : Healed B Set) (hB : B < 801280) (M : Missing Set (Sick Raised B) Leapt) : Missing Set (Sick Raised B) Leapt :=
  { M with sick := Sick.does, heals := H.heals hB, waits := Leapt.waits, misses := Leapt.no_grab, springs := H.springs }

#print axioms Healed.heals
#print axioms Healed.springs
end Smb.Level.Surface.Common
