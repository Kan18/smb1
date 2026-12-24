import Smb.Level.Surface.WideGraph

/-!
# Grabs that cost more on the pole

`short_stretch` and `wide_stretch` with `Onto w`: he holds the pole in such a way that it is `125 + w` frames or more to `Door`. The grab may then be `w` frames
sooner. A low grab is `Onto 0`; one higher up, from which he has to wait for the flag, is `Onto w` with the frames of the wait. One leg may end in both.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit

variable {X : Cls}

/-- `Gripped`, `w` moves sooner. -/
def GrippedBy (w N E M q : Nat) (r : Ram) : Prop := ∃ n, N + 9 ≤ n + w ∧ n + E ≤ q ∧ r 0x77F = phase n ∧ M + 1 ≤ 24 * count r + 24 + n

theorem gripped_by {N E M q : Nat} {r : Ram} (h : Gripped N E M q r) : GrippedBy 0 N E M q r := h

/-- **Small Mario from pixel 3155**, with any kinds of grab. -/
theorem short_stretch_by {Onto : Nat → Cls}
    (G : ∀ N E M, Leg oneOne 1910 (fun q c => ShortWith X q c ∧ Tied N E M q c.p.ram) fun q c => (∃ w, Onto w q c ∧ GrippedBy w N E M q c.p.ram) ∨ Rest X q c)
    (D : ∀ w N E k, Leg oneOne 1910 (fun q c => Onto w q c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125 + w) E q c.p.ram ∨ Rest X q c) : Leg oneOne 1910 (ShortWith X) (Rest X) := by
  let Held (q : Nat) (c : Plan.Core) : Prop := 1246 ≤ q ∧ ∃ w, Onto w q c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1606 ≤ n + count c.p.ram + w
  refine Leg.comp (B := Held) ?_ ?_
  · rintro q₀ c₀ ⟨s, p⟩
    obtain ⟨n, n1, n2, n3, n4⟩ := s.2.2.2.2.2.2.2.2.1
    refine ((G n (q₀ - n) (left c₀.p.ram + n)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨s.1, ⟨s, p⟩, n, Nat.le_refl _, by omega, n3, Nat.le_refl _⟩
    rintro ⟨w, o, m, m1, m2, m3, m4⟩
    exact ⟨lo, w, o, m, by omega, m3, by omega⟩
  · refine Leg.comp (B := fun q c => 1246 ≤ q ∧ Door c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram) ?_ door_sharp
    rintro q₀ c₀ ⟨lo, w, o, n, n1, n2, n3⟩
    refine ((D w n 19 (count c₀.p.ram)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨lo, o, Nat.le_refl _, n, Nat.le_refl _, n1, n2⟩
    rintro ⟨d, k, m, m1, m2, m3⟩
    exact ⟨lo, d, m, m2, m3, by omega⟩

/-- **Everyone else**, with any kinds of grab: behind its frame the charge, the count and `w` make 1645 or more. -/
theorem wide_stretch_by {Onto : Nat → Cls}
    (G : Leg oneOne 1910 (LateWide X) fun q c => (∃ w, Onto w q c ∧ 1645 ≤ q + count c.p.ram + w ∧ 9576 ≤ 24 * count c.p.ram + q) ∨ Rest X q c)
    (D : ∀ w start k, Leg oneOne 1910 (fun q c => start ≤ q ∧ Onto w q c ∧ k ≤ count c.p.ram)
      fun q c => start + 125 + w ≤ q ∧ Unit.Walks c ∧ k ≤ count c.p.ram ∨ Rest X q c) : Leg oneOne 1910 (LateWide X) (Rest X) := by
  refine Leg.comp (B := fun q c => 1254 ≤ q ∧ ∃ w, Onto w q c ∧ 1645 ≤ q + count c.p.ram + w ∧ 9576 ≤ 24 * count c.p.ram + q)
    ((G.since (start := 1254)).mono (fun q c h => ⟨by have := h.late; omega, h⟩) fun q c _ h => h.2.imp (⟨h.1, ·⟩) id) ?_
  rintro q₀ c₀ ⟨lo, w, o, tm, l⟩
  refine Leg.comp (B := fun q c => 1254 ≤ q ∧ Unit.Walks c ∧ 1770 ≤ q + count c.p.ram ∧ 9600 ≤ left c.p.ram + q)
    ((D w q₀ (count c₀.p.ram)).mono (A' := fun q c => q = q₀ ∧ c = c₀) (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, o, Nat.le_refl _⟩) fun q c _ h => h.imp ?_ id)
    door_far q₀ c₀ ⟨rfl, rfl⟩
  rintro ⟨h1, d, h2⟩
  simp only [Play.left]
  exact ⟨by omega, d, by omega, by omega⟩

#print axioms short_stretch_by
#print axioms wide_stretch_by
end Smb.Level.Surface.Wide
