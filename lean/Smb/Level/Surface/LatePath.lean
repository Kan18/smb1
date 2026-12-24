import Smb.Level.Surface.LateLeg

/-!
# Every state behind the exit pipe, for as many frames as one likes

`late_path` is for 663 runs. Here the number of runs `N` is free, and so is the pixel: after 400 runs nothing alive and harmful is
past pixel 2992, far to the left of the pole.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Smb.Bound Smb.Bound.Sweep

/-- **Where something alive and harmful is at most** after `n` movements: half a pixel for each. -/
theorem Herd.spot {n : Nat} {r : Ram} (h : Herd n n r) (k : Foe) (on : r k.on ≠ 0) (bad : r k.kind ∉ harmless)
    (live : r k.state &&& 0x20 = 0) : 2 * foeSpot r k ≤ 5584 + n := by
  have offN {k : Foe} (h : Has (offC k) r) : r k.on = 0 := by simpa [VS.mem] using h (k.on, .set [0]) (by simp [offC])
  have flagN {k : Foe} (h : Has (flagC k) r) : r k.kind ∈ harmless := by
    have : r k.kind = 0x31 := by simpa [VS.mem] using h (k.kind, .set [0x31]) (by simp [flagC])
    rw [this]; decide
  have walk {k : Foe} (w : Walker n r k) (on : r k.on ≠ 0) (bad : r k.kind ∉ harmless) (live : r k.state &&& 0x20 = 0) : 2 * foeSpot r k ≤ 5584 + n := by
    cases w with
    | off h => exact absurd (offN h) on
    | flag h => exact absurd (flagN h) bad
    | dead h =>
      have : (VS.set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]).mem (r k.state) = true := h (k.state, _) (by simp [deadC])
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e | e | e | e | e | e | e <;> rw [e] at live <;> exact absurd live (by decide)
    | live _ p => have := p.high; rw [foeSpot_fine]; omega
  have six : ∀ k : Foe, k = 0 ∨ k = 1 ∨ k ∈ ([2, 3, 4] : List Foe) ∨ k = 5 := by decide
  rcases six k with rfl | rfl | hk | rfl
  · exact walk h.zero on bad live
  · exact walk h.one on bad live
  · rcases h.rest k hk with h | h
    · exact absurd (offN h) on
    · exact absurd (flagN h) bad
  · rcases h.six with h | h
    · exact absurd (offN h) on
    · exact absurd (show r 0x1B ∈ harmless by simpa [VS.mem, harmless] using h (0x1B, .set [0x2E, 0x30, 0x31]) (by simp [itemK])) bad

/-- **Every state on the way**, for up to `N` runs that are not paused. -/
theorem roam_path {N start q₀ q : Nat} {c₀ c : Plan.Core} (h0 : 0 < N) (hN : N ≤ 5001) (hq : start ≤ q₀) (h : Risen c₀)
    (p : Until oneOne (LateEnd start N) q₀ c₀ q c) : ∃ n, n ≤ N ∧ Roamed start n q c := by
  have key : (∃ n, n < N ∧ Roaming start n q c) ∨ LateEnd start N q c := by
    induction p with
    | start => exact .inl ⟨0, h0, h.roaming hq⟩
    | @tick q n c c' p hne t ih =>
      have r : ∃ n, n < N ∧ Roaming start n q c := by
        rcases hne with e | hne
        · rcases p with _ | ⟨p, _, t'⟩
          · exact ⟨0, h0, h.roaming hq⟩
          · have := p.le; have := t'.pos; omega
        · exact ih.resolve_right hne
      obtain ⟨n, lt, r⟩ := r
      obtain ⟨n', le, R, s⟩ := r.next (by omega) t
      rcases s with s | s
      · exact .inr ⟨n', by omega, R, .inl s⟩
      · by_cases e : n' < N
        · exact .inl ⟨n', e, s⟩
        · exact .inr ⟨n', by omega, R, .inr ⟨by omega, s.roam⟩⟩
  rcases key with ⟨n, lt, r⟩ | ⟨n, le, r, _⟩
  · exact ⟨n, by omega, r.toRoamed⟩
  · exact ⟨n, le, r⟩

/-- For 400 runs nothing alive and harmful gets past pixel 2992. -/
theorem path_400 {start q₀ q : Nat} {c₀ c : Plan.Core} (hq : start ≤ q₀) (h : Risen c₀) (p : Until oneOne (LateEnd start 400) q₀ c₀ q c)
    (k : Foe) (on : c.p.ram k.on ≠ 0) (bad : c.p.ram k.kind ∉ harmless) (live : c.p.ram k.state &&& 0x20 = 0) : foeSpot c.p.ram k ≤ 2992 := by
  obtain ⟨n, hn, R⟩ := roam_path (by decide) (by decide) hq h p
  have := R.herd.spot k on bad live
  omega

#print axioms Herd.spot
#print axioms roam_path
#print axioms path_400
end Smb.Level.Surface
