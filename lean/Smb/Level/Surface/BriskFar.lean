import Smb.Level.Surface.BriskStep

/-!
# `Brisk` from pixel 3143.5 on

`Comes.brisk` gives `Brisk` from pixel 3153.5 on. Of the ways of `Comes` only `soon` hangs on the place, and from pixel 3143.5 to 3153.5 it says that he is on the floor within 3 movements:
that is `Brisk` too. The search over ten movements (`Soon.ram_fair_ten`) asks for `Brisk` from pixel 3148 on.
-/
namespace Smb.Level.Surface.FrontOf
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play

theorem move_way (a : AirS) : airMove a true ∈ airWays a := by unfold airWays; split <;> simp

/-- On the floor within `n + 1` movements. -/
theorem soon_quick : ∀ {n : Nat} {a : AirS}, Soon (n + 1) a → quick n a := by
  intro n
  induction n with
  | zero => exact fun h => (h _ (move_way _)).resolve_right id
  | succ n ih => exact fun h => (h _ (move_way _)).imp id ih

theorem quick_one_more : ∀ {n : Nat} {a : AirS}, quick n a → quick (n + 1) a := by
  intro n
  induction n with
  | zero => exact fun h => .inl h
  | succ n ih => exact fun h => h.imp id ih

/-- **`Comes.brisk` from pixel 3143.5 on.** -/
theorem Comes.brisk_far {c : Foot} (h : Comes c) (l : Level c) (near : 804736 ≤ c.p) : Brisk c := by
  by_cases n : 807296 ≤ c.p
  · exact h.brisk l n
  -- the other ways do not see the place
  have other (w : Way { c with p := 807296 }) : Brisk c := by
    have b := Comes.brisk (c := { c with p := 807296 }) ⟨h.pull, w⟩ ⟨l.fair, l.row, fun _ _ _ _ => by show beside (807296 / 16) = true; decide, l.deep⟩ (Int.le_refl _)
    exact ⟨fun _ => b.enters (show (807296 : Int) < 807936 by decide), fun _ => b.inside (show (807296 : Int) < 807936 by decide)⟩
  cases h.way with
  | stands a b => exact other (.stands a b)
  | strong a b => exact other (.strong a b)
  | slips k a b => exact other (.slips k a ⟨b.few, b.path, b.speed⟩)
  | waited a b => exact other (.waited a b)
  | soon k _ s place =>
    cases k with
    | zero => exact s.elim
    | succ k =>
      have q := soon_quick s
      exact ⟨fun _ _ _ _ _ => ⟨k, quick_one_more q, .inl (by omega)⟩, fun _ _ _ _ _ => ⟨k, q, .inl (by omega)⟩⟩

#print axioms Comes.brisk_far
end Smb.Level.Surface.FrontOf
