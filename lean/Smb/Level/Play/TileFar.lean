import Smb.Level.Play.BounceFar

/-!
# Struck tiles are back in their places before he has gone a certain way

As `BounceFar`, for the tiles alone: brick pieces may still fly (`TileDue` in place of `Due`), so the way is shorter. `NoTile`: no block bounces and no tile waits to be put back. `Tiling` is carried by the same `Advance`.
Nothing here is about one level: `Range.TileFits` is what the level's numbers have to satisfy, with `rim` for the tiles.
-/
namespace Smb.Level.Play.Bounce

variable {R : Range} {place : Ram → Nat} {r r' : Ram} {s s' : Nat}

def Range.TileFits (R : Range) (rim : Nat) : Prop := R.lastHit + R.stride * (1 + (bounceN + 10) + 5 * R.scores) ≤ rim

/-- No tile is missing. -/
def NoTile (r : Ram) : Prop := ∀ k, ¬ Pending k r
theorem NoTile.cells (h : NoTile r) (k : Two) : ¬ Bouncing k r ∧ r (nth 0x3EC k) = 0 := ⟨fun b => h k (.inl b), Classical.byContradiction fun e => h k (.inr e)⟩
theorem NoTile.turn {q : Prop} (h : NoTile r) (t : Turn q r r') : NoTile r' := fun k p => h k (t.pending p)
theorem NoTile.same (h : NoTile r) (e : ∀ k, ∀ a ∈ slotL, r' (nth a k) = r (nth a k)) : NoTile r' := fun k p => h k (by
  unfold Pending Bouncing at p ⊢
  rwa [e k 0x26 (by simp [slotL]), e k 0x3EC (by simp [slotL])] at p)
theorem AtRest.no_tile (h : AtRest r) : NoTile r := both
  (fun p => p.elim (fun p => by rcases p with p | p <;> exact absurd (h.1.symm.trans p) (by decide)) fun p => p h.2.2.1)
  (fun p => p.elim (fun p => by rcases p with p | p <;> exact absurd (h.2.1.symm.trans p) (by decide)) fun p => p h.2.2.2)

/-- **What is carried.** -/
def Tiling (R : Range) (rim : Nat) (place : Ram → Nat) (s : Nat) (r : Ram) : Prop := s ≤ R.scores ∧ (NoTile r ∨ ∃ d, TileDue d r ∧ place r + R.stride * (d + 5 * s) ≤ rim)

variable {rim : Nat}

/-- **A tick keeps it.** -/
theorem Tiling.next (F : R.TileFits rim) (h : Tiling R rim place s r) (a : Advance R place s s' r r') : Tiling R rim place s' r' := by
  obtain ⟨hs, h⟩ := h
  cases a with
  | paused same sent goes few =>
    exact ⟨Nat.le_trans few hs, h.imp (·.same same) fun ⟨d, D, w⟩ => ⟨d, D.paused same sent, less_way w (by omega) goes⟩⟩
  | quiet turn hq goes few =>
    refine ⟨Nat.le_trans few hs, ?_⟩
    rcases h with h | ⟨d, D, w⟩
    · exact .inl (h.turn turn)
    · by_cases z : d = 0
      · subst z; exact .inl (NoTile.turn (fun k p => p.elim (D.done k).1 fun p => p (D.done k).2) turn)
      · exact .inr ⟨d - 1, D.quiet turn hq, one_way w (by omega) goes⟩
  | loud turn goes few =>
    refine ⟨by omega, ?_⟩
    rcases h with h | ⟨d, D, w⟩
    · exact .inl (h.turn turn)
    · exact .inr ⟨d + 4, D.loud turn, one_way w (by omega) goes⟩
  | strike life near goes few =>
    refine ⟨Nat.le_trans few hs, .inr ⟨_, TileDue.top life, ?_⟩⟩
    unfold Range.TileFits at F
    exact one_way (Nat.le_trans (Nat.add_le_add_right near _) F) (by omega) goes

/-- **Behind the rim no tile is missing.** -/
theorem Tiling.done (h : Tiling R rim place s r) (far : rim < place r) : NoTile r := h.2.resolve_right fun ⟨_, _, w⟩ => by omega
/-- **And none goes missing again** in a tick from a place where he strikes no block, wherever he is by then. -/
theorem NoTile.next (h : NoTile r) (a : Advance R place s s' r r') (far : R.lastHit < place r) : NoTile r' := by
  cases a with
  | paused same => exact h.same same
  | quiet turn => exact h.turn turn
  | loud turn => exact h.turn turn
  | strike _ near => omega
theorem Tiling.start (h : AtRest r) (hs : s ≤ R.scores) : Tiling R rim place s r := ⟨hs, .inl h.no_tile⟩

#print axioms Tiling.next
#print axioms NoTile.next
end Smb.Level.Play.Bounce
