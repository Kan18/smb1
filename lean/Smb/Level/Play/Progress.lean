import Smb.Level.Play.Cuts
import Smb.Level.Play.Handler

/-!
# The level loader cannot outrun the screen

`ahead` is how far the loader has got, in pixels, plus the pixels it has yet to use. A frame adds at most 3 to it, and
only by scrolling. So a page of the level cannot be loaded before its time.

Nothing here is about one level: the end of the object list (`fin`) and a column the loader has reached by then (`col`)
are the area's.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- The columns that the pair in work has still to finish. -/
def rest (r : Ram) : Nat := if r 0x71F = 0 then 0 else if (r 0x71F).toNat ≤ 4 then 1 else 2

theorem rest_eq (r : Ram) : rest r = if (r 0x71F).toNat = 0 then 0 else if (r 0x71F).toNat ≤ 4 then 1 else 2 := by
  unfold rest
  have : r 0x71F = 0 ↔ (r 0x71F).toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.1 h⟩
  simp only [this]

def ahead (r : Ram) : Nat := 16 * (column r + rest r) + (r 0x73D).toNat

/-- The loader is still in the object list, which ends at `fin`, and at most at `b`. -/
def Behind (fin : UInt8) (b : Nat) (r : Ram) : Prop := r 0x72C ≠ fin ∧ ahead r ≤ b

theorem ahead_congr {r r' : Ram} (h : ∀ a ∈ loading.held, r' a = r a) : ahead r' = ahead r := by
  unfold ahead rest column
  rw [h 0x71F (by decide), h 0x725 (by decide), h 0x726 (by decide), h 0x73D (by decide)]

theorem Behind.congr {fin : UInt8} {b : Nat} {r r' : Ram} (p : Behind fin b r) (h : ∀ a ∈ loading.held, r' a = r a) : Behind fin b r' :=
  ⟨by rw [h 0x72C (by decide)]; exact p.1, by rw [ahead_congr h]; exact p.2⟩

theorem Behind.mono {fin : UInt8} {b b' : Nat} {r : Ram} (p : Behind fin b r) (h : b ≤ b') : Behind fin b' r := ⟨p.1, Nat.le_trans p.2 h⟩

theorem Behind.scrolled {fin : UInt8} {b : Nat} {r r' : Ram} (p : Behind fin b r) (h : Scroll.Scrolled r r') : Behind fin (b + 3) r' := by
  obtain ⟨u, hu, _, hd, other⟩ := h
  obtain ⟨p1, p2⟩ := p
  have o {i : UInt16} (hi : i ∉ Scroll.moved) := other i hi
  refine ⟨by rw [o (by decide)]; exact p1, ?_⟩
  unfold ahead rest column at p2 ⊢
  rw [o (i := 0x71F) (by decide), o (i := 0x725) (by decide), o (i := 0x726) (by decide), hd, UInt8.toNat_add]
  have hu : u.toNat ≤ 3 := UInt8.le_iff_toNat_le.1 hu
  have := Nat.mod_le ((r 0x73D).toNat + u.toNat) (2 ^ 8)
  omega

theorem Behind.loaded {fin : UInt8} {col b : Nat} {r r' : Ram} (p : Behind fin b r) (hb : b < 16 * col)
    (h : Loaded fin col r r') : Behind fin b r' := by
  rcases h with h | ⟨_, _, tk, hd⟩
  · exact p.congr h
  obtain ⟨p1, p2⟩ := p
  have tk := tk p1
  simp only at tk
  obtain ⟨t8, ht, hc, hl⟩ := tk
  have key : ahead r' ≤ ahead r := by
    unfold ahead
    rw [hc, rest_eq, rest_eq, ht]
    rcases hd with ⟨h0, hd⟩ | ⟨h0, hge, hd⟩
    · rw [ite_eq_right h0] at t8 ⊢
      have n0 : (r 0x71F).toNat ≠ 0 := fun h => h0 (UInt8.toNat_inj.1 h)
      rw [hd]
      generalize (r 0x71F).toNat = t at t8 n0 ⊢
      rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · have hn : 32 ≤ (r 0x73D).toNat := UInt8.le_iff_toNat_le.1 hge
      rw [ite_eq_left h0, hd, UInt8.toNat_sub_of_le _ _ hge, h0]
      simp
      omega
  refine ⟨fun e => ?_, Nat.le_trans key p2⟩
  have := hl e
  unfold ahead at key p2
  omega

theorem Behind.page {fin : UInt8} {b : Nat} {r : Ram} (p : Behind fin b r) {n : Nat} (h : b < 256 * (n + 1)) : (r 0x725).toNat ≤ n := by
  have := p.2
  unfold ahead column at this
  omega

/-- **One frame adds at most 3.** -/
theorem Behind.frame {fin : UInt8} {col b : Nat} {r r' : Ram} (p : Behind fin b r) (hb : b + 3 < 16 * col)
    (t : Trail loading [(Scroll.Scrolled, loading), (Loaded fin col, loading)] r r') : Behind fin (b + 3) r' := by
  have last {b : Nat} {r : Ram} (p : Behind fin b r) (hb : b < 16 * col) (t : Trail loading [(Loaded fin col, loading)] r r') : Behind fin b r' := by
    rcases t with t | ⟨x, y, h1, h2, h3⟩
    · exact p.congr t.1
    · exact ((p.congr h1.1).loaded hb h2).congr h3.1
  rcases t with t | ⟨x, y, h1, h2, h3⟩
  · exact (last p (by omega) t).mono (by omega)
  · exact last ((p.congr h1.1).scrolled h2) hb h3

end Smb.Level.Play
