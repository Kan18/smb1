import Smb.Level.Surface.SkyFrame

/-!
# What the collision does to his height and his speed upwards, on any map

`Bends q e`: they are as they were; or he is at most lifted to the row above him, and rises with 2 pixels a frame at most (a brick, a block, the ceiling, a landing). His gravities stay.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (vert flying gliding Collided still_cells one9F upFam blockW landFam landW poleFam)

structure Bends (q e : Ram) : Prop where
  kept : e 0xB5 = q 0xB5 ∧ e 0x416 = q 0x416 ∧ e 0x709 = q 0x709 ∧ e 0x70A = q 0x70A
  how : (e 0xCE = q 0xCE ∧ e 0x9F = q 0x9F ∧ e 0x433 = q 0x433) ∨ ((e 0xCE = q 0xCE ∨ e 0xCE = q 0xCE &&& 0xF0) ∧ (0xFE ≤ e 0x9F ∨ e 0x9F < 0x80))

theorem Bends.refl (q : Ram) : Bends q q := ⟨⟨rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl, rfl⟩⟩
theorem Bends.still {q a b : Ram} (h : Bends q a) (e : ∀ i ∈ vert, b i = a i) : Bends q b := by
  obtain ⟨⟨k1, k2, k3, k4⟩, s⟩ := h
  refine ⟨⟨(e _ (by decide)).trans k1, (e _ (by decide)).trans k2, (e _ (by decide)).trans k3, (e _ (by decide)).trans k4⟩, ?_⟩
  rw [e 0xCE (by decide), e 0x9F (by decide), e 0x433 (by decide)]; exact s

theorem Bends.set {q a b : Ram} {w : List (UInt16 × UInt16)} {v : UInt8} (h : Bends q a) (d : Did (upFam w v) a b) (hv : 0xFE ≤ v ∨ v < 0x80)
    (hw : ([0xCE, 0xB5, 0x416, 0x709, 0x70A] : List UInt16).all (fun a => !inRanges w a) = true) : Bends q b := by
  obtain ⟨F, hF, p, hp, _, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hp
  obtain rfl := List.mem_singleton.1 hl
  have e : ∀ i ∈ ([0xCE, 0xB5, 0x416, 0x709, 0x70A] : List UInt16), b i = a i := fun i hi => same i (by revert i; decide) (by simpa using List.all_eq_true.1 hw i hi)
  have v' : b 0x9F = v := by simpa [VS.mem] using post (0x9F, .set [v]) (List.mem_singleton.2 rfl)
  obtain ⟨⟨k1, k2, k3, k4⟩, s⟩ := h
  refine ⟨⟨(e _ (by decide)).trans k1, (e _ (by decide)).trans k2, (e _ (by decide)).trans k3, (e _ (by decide)).trans k4⟩, .inr ⟨?_, by rw [v']; exact hv⟩⟩
  rw [e 0xCE (by decide)]
  exact s.elim (fun k => .inl k.1) (·.1)

theorem Bends.land {q a b : Ram} (h : Bends q a) (d : Did landFam a b) : Bends q b := by
  obtain ⟨F, hF, p, hp, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 hp
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 hl
  replace same : ∀ i, i < 0x800 → inRanges landW i = false → b i = a i := same
  have c2 : b 0x9F = 0 := by simpa [VS.mem] using post (0x9F, .set [0]) (by simp)
  have c0 : a 0xCE = n.toUInt8 := by simpa [VS.mem] using pre (0xCE, .set [n.toUInt8]) (by simp)
  have c1 : b 0xCE = n.toUInt8 &&& 0xF0 := by simpa [VS.mem] using post (0xCE, .set [n.toUInt8 &&& 0xF0]) (by simp)
  obtain ⟨⟨k1, k2, k3, k4⟩, s⟩ := h
  refine ⟨⟨(same _ (by decide) (by decide)).trans k1, (same _ (by decide) (by decide)).trans k2, (same _ (by decide) (by decide)).trans k3,
    (same _ (by decide) (by decide)).trans k4⟩, .inr ⟨.inr ?_, .inr (by rw [c2]; decide)⟩⟩
  rw [c1, ← c0]
  rcases s.elim (fun k => .inl k.1) (·.1) with k | k <;> rw [k]
  generalize q 0xCE = x; bv_decide

/-- **On any map**, or he holds the pole. -/
theorem collides_bends {r r' : Ram} (t : Trip false true flying (effs2 Falling.collides) r r') : Bends r r' ∨ r' 0x0E = 4 := by
  have go {j : Station late} {js : List (Station late)} {x : Ram} (hj : j.2.2 = flying) (o : j.1 = .opt) (ef : ∀ a b, j.2.1.eff a b → Bends r a → Bends r b)
      (next : ∀ {x}, Trip false true flying (effs2 js) x r' → Bends r x → Bends r r' ∨ r' 0x0E = 4)
      (t : Trip false true flying (effs2 (j :: js)) x r') (h : Bends r x) : Bends r r' ∨ r' 0x0E = 4 := by
    rcases t with ⟨_, t⟩ | ⟨e, _⟩ | ⟨a, b, s, e, t⟩
    · exact next t h
    · rw [o] at e; cases e
    · have t : Trip false true j.2.2 (effs2 js) b r' := t
      rw [hj] at t
      exact next t (ef a b e (h.still (still_cells s (by native_decide))))
  have mark {a b : Ram} (e' : b = a) (h : Bends r a) : Bends r b := e' ▸ h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t (.refl r)
  refine go rfl rfl (fun a b e h => h.set (w := one9F) (v := 1) e (.inr (by decide)) (by decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.set (w := blockW) (v := 0) e (.inr (by decide)) (by decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.set (w := one9F) (v := 0xFE) e (.inl (by decide)) (by decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => ?_) (fun t h => ?_) t h
  · obtain ⟨F, hF, _, _, _, _, same⟩ : Did latePower a b := e
    obtain rfl := List.mem_singleton.1 hF
    exact h.still fun i hi => same i (by revert i; decide) (by revert i; decide)
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.land e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.still fun i hi => (show Push.Pushed a b from e).1 i (by revert i; decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
  · exact .inl (h.still (still_cells t.2 (by native_decide)))
  · right
    obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam a b := e
    obtain rfl := List.mem_singleton.1 hF
    obtain rfl := List.mem_singleton.1 hq
    obtain rfl := List.mem_singleton.1 hl
    rw [t.2.1 0x0E List.mem_cons_self]
    simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)

theorem collided_bends {q e : Ram} (C : Collided q e) (e8 : e 0x0E = 8) : Bends q e := by
  obtain ⟨d, t, s⟩ := C
  rcases collides_bends t with k | k
  · exact k.still (still_cells s (by native_decide))
  · rcases Steer.glide_mode s with g | g
    · rw [e8, k] at g; cases g
    · rw [e8] at g; cases g

#print axioms collided_bends
end Smb.Level.Surface.Arcs
