import Smb.Level.Surface.LateStep
import Smb.Level.Surface.LateFireLive
import Smb.Level.Surface.LateFireDead
import Smb.Level.Surface.LateFireOff
import Smb.Level.Surface.LateFireFlag
import Smb.Level.Surface.LateTurn0
import Smb.Level.Surface.LateTurn1A
import Smb.Level.Surface.LateTurn1B
import Smb.Level.Surface.LateTurn1C
import Smb.Level.Surface.LateTurns

/-! # The slots through the fireballs and through their turns -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- A class of a slot, with what the place says for a live one. -/
theorem Walker.of {n : Nat} {r r' : Ram} {k : Foe} (h : Walker n r k) (e : ∀ a ∈ placeOf k, r' a = r a)
    (p : Has (offC k) r' ∨ Has (flagC k) r' ∨ Has (deadC k) r' ∨ (Has (liveC k) r' ∧ Has (liveC k) r)) : Walker n r' k := by
  rcases p with p | p | p | ⟨p, q⟩
  · exact .off p
  · exact .flag p
  · exact .dead p
  · refine .live p ?_
    have on : r k.on = 1 := by simpa [VS.mem] using q (k.on, .set [1]) (by simp [liveC])
    have six : r k.kind = 6 := by simpa [VS.mem] using q (k.kind, .set [6]) (by simp [liveC])
    have st : (VS.set [0, 1, 2, 3, 4]).mem (r k.state) = true := q (k.state, .set [0, 1, 2, 3, 4]) (by simp [liveC])
    cases h with
    | off h => have := h (k.on, .set [0]) (by simp [offC]); rw [on] at this; cases this
    | flag h => have := h (k.kind, .set [0x31]) (by simp [flagC]); rw [six] at this; cases this
    | dead h =>
      have := show (VS.set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]).mem (r k.state) = true from h (k.state, _) (by simp [deadC])
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at this st
      exfalso; rcases st with e | e | e | e | e <;> rw [e] at this <;> revert this <;> decide
    | live _ h => exact h.same e

/-- What a stretch or a way leaves behind it, besides the slots. -/
structure Goes (pc : UInt16) (x : VS) (tl : Cells) (n0 n1 : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here pc 0xF9 x c
  tl : Has tl c.p.ram
  herd : Herd n0 n1 c.p.ram
  same : ∀ a ∈ saved, c.p.ram a = r a

theorem saved_stack {a : UInt16} (h : a ∈ saved) : a ∈ bodyStack := by revert a; decide

/-- **The fireballs.** -/
theorem fire_run {n0 n1 : Nat} {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram) :
    Thru late.spec V c (Goes 0xAF01 .top bodyC n0 n1 c.p.ram) := by
  have go {p0 p1 : Cells} {posts : List Cells}
      (hp : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9 (famOf fireKept [tailCase bodyC (p0 ++ p1) posts]) = true)
      (h0 : Has p0 c.p.ram) (h1 : Has p1 c.p.ram)
      (q : ∀ l ∈ posts, ∀ r', Has l r' → (Has (offC 0) r' ∨ Has (flagC 0) r' ∨ Has (deadC 0) r' ∨ (Has (liveC 0) r' ∧ Has (liveC 0) c.p.ram)) ∧
        (Has (offC 1) r' ∨ Has (flagC 1) r' ∨ Has (deadC 1) r' ∨ (Has (liveC 1) r' ∧ Has (liveC 1) c.p.ram))) :
      Thru late.spec V c (Goes 0xAF01 .top bodyC n0 n1 c.p.ram) := by
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) h ((h0.app h1).app b).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    obtain ⟨z, o⟩ := q l' hl' _ post.left
    refine ⟨h', post.right, H.looks (fun a ha => same a ?_) (H.zero.of (fun a ha => same a ?_) z) (H.one.of (fun a ha => same a ?_) o), fun a ha => same a ?_⟩
    · exact List.mem_append_left _ (List.mem_append_right _ ha)
    · revert a; decide
    · revert a; decide
    · exact List.mem_append_left _ (List.mem_append_left _ (saved_stack ha))
  cases H.zero with
  | off h0 =>
    cases H.one with
    | off h1 => exact go fire_off_off h0 h1 (by simp only [List.forall_mem_singleton]; exact fun r' p => ⟨.inl p.left, .inl p.right⟩)
    | flag h1 => exact go fire_off_flag h0 h1 (by simp only [List.forall_mem_singleton]; exact fun r' p => ⟨.inl p.left, .inr (.inl p.right)⟩)
    | dead h1 => exact go fire_off_dead h0 h1 (by simp only [List.forall_mem_singleton]; exact fun r' p => ⟨.inl p.left, .inr (.inr (.inl p.right))⟩)
    | live h1 _ => exact go fire_off_live h0 h1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun r' p => ⟨.inl p.left, .inr (.inr (.inr ⟨p.right, h1⟩))⟩, fun r' p => ⟨.inl p.left, .inr (.inr (.inl p.right))⟩⟩)
  | flag h0 =>
    cases H.one with
    | off h1 => exact go fire_flag_off h0 h1 (by simp only [List.forall_mem_singleton]; exact fun r' p => ⟨.inr (.inl p.left), .inl p.right⟩)
    | flag h1 => exact go fire_flag_flag h0 h1 (by simp only [List.forall_mem_singleton]; exact fun r' p => ⟨.inr (.inl p.left), .inr (.inl p.right)⟩)
    | dead h1 => exact go fire_flag_dead h0 h1 (by simp only [List.forall_mem_singleton]; exact fun r' p => ⟨.inr (.inl p.left), .inr (.inr (.inl p.right))⟩)
    | live h1 _ => exact go fire_flag_live h0 h1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun r' p => ⟨.inr (.inl p.left), .inr (.inr (.inr ⟨p.right, h1⟩))⟩, fun r' p => ⟨.inr (.inl p.left), .inr (.inr (.inl p.right))⟩⟩)
  | dead h0 =>
    cases H.one with
    | off h1 => exact go fire_dead_off h0 h1 (by simp only [List.forall_mem_singleton]; exact fun r' p => ⟨.inr (.inr (.inl p.left)), .inl p.right⟩)
    | flag h1 => exact go fire_dead_flag h0 h1 (by simp only [List.forall_mem_singleton]; exact fun r' p => ⟨.inr (.inr (.inl p.left)), .inr (.inl p.right)⟩)
    | dead h1 => exact go fire_dead_dead h0 h1 (by simp only [List.forall_mem_singleton]; exact fun r' p => ⟨.inr (.inr (.inl p.left)), .inr (.inr (.inl p.right))⟩)
    | live h1 _ => exact go fire_dead_live h0 h1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun r' p => ⟨.inr (.inr (.inl p.left)), .inr (.inr (.inr ⟨p.right, h1⟩))⟩, fun r' p => ⟨.inr (.inr (.inl p.left)), .inr (.inr (.inl p.right))⟩⟩)
  | live h0 _ =>
    cases H.one with
    | off h1 => exact go fire_live_off h0 h1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun r' p => ⟨.inr (.inr (.inr ⟨p.left, h0⟩)), .inl p.right⟩, fun r' p => ⟨.inr (.inr (.inl p.left)), .inl p.right⟩⟩)
    | flag h1 => exact go fire_live_flag h0 h1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun r' p => ⟨.inr (.inr (.inr ⟨p.left, h0⟩)), .inr (.inl p.right)⟩, fun r' p => ⟨.inr (.inr (.inl p.left)), .inr (.inl p.right)⟩⟩)
    | dead h1 => exact go fire_live_dead h0 h1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun r' p => ⟨.inr (.inr (.inr ⟨p.left, h0⟩)), .inr (.inr (.inl p.right))⟩, fun r' p => ⟨.inr (.inr (.inl p.left)), .inr (.inr (.inl p.right))⟩⟩)
    | live h1 _ => exact go fire_live_live h0 h1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun r' p => ⟨.inr (.inr (.inr ⟨p.left, h0⟩)), .inr (.inr (.inr ⟨p.right, h1⟩))⟩,
          fun r' p => ⟨.inr (.inr (.inr ⟨p.left, h0⟩)), .inr (.inr (.inl p.right))⟩,
          fun r' p => ⟨.inr (.inr (.inl p.left)), .inr (.inr (.inr ⟨p.right, h1⟩))⟩,
          fun r' p => ⟨.inr (.inr (.inl p.left)), .inr (.inr (.inl p.right))⟩⟩)

#print axioms fire_run
end Smb.Level.Surface
