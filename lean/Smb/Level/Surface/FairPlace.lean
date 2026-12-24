import Smb.Level.Surface.FairHead

/-!
# What the collision does to his place

`collides_place`: from behind his routine to the end of the collision his height only gets smaller (`Lower`), and his place and horizontal speed are left alone or a wall
pushes him once (`Aside`); or he has taken hold of the pole.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem still_cells {m : Follow} {r r' : Ram} (s : m.Still r r') {l : List UInt16} (h : (l.all fun a => m.held.contains a) = true) : ∀ a ∈ l, r' a = r a := fun a ha =>
  s.1 a (by simpa using List.all_eq_true.1 h a ha)

/-- Not lower on the screen than before. -/
def Lower (r r' : Ram) : Prop := r' 0xB5 = r 0xB5 ∧ r' 0x416 = r 0x416 ∧ r' 0xCE ≤ r 0xCE
theorem Lower.refl (r : Ram) : Lower r r := ⟨rfl, rfl, UInt8.le_refl _⟩
theorem Lower.trans {a b c : Ram} (h : Lower a b) (k : Lower b c) : Lower a c := ⟨k.1.trans h.1, k.2.1.trans h.2.1, UInt8.le_trans k.2.2 h.2.2⟩
theorem Lower.of_same {r r' : Ram} (h : ∀ i ∈ vert, r' i = r i) : Lower r r' := ⟨h _ (by decide), h _ (by decide), by rw [h _ (by decide)]; exact UInt8.le_refl _⟩

/-- His place and horizontal speed are as they were. -/
def Still (r r' : Ram) : Prop := ∀ i ∈ going, r' i = r i
theorem Still.trans {a b c : Ram} (h : Still a b) (k : Still b c) : Still a c := fun i hi => (k i hi).trans (h i hi)
/-- As they were, or a wall has pushed him once. -/
def Aside (r r' : Ram) : Prop := Still r r' ∨ ∃ a b, Still r a ∧ Push.Pushed a b ∧ Still b r'

theorem still_flying {r r' : Ram} (s : flying.Still r r') : Lower r r' ∧ Still r r' :=
  ⟨.of_same (still_cells s (by native_decide)), still_cells s (by native_decide)⟩

/-- A station that sets cells outside his place and height. -/
theorem did_place {fams : List Family} (c : (fams.all fun F => ([0xCE, 0xB5, 0x416] ++ going).all fun a => decide (a < 0x800) && !inRanges F.writes a) = true) {r r' : Ram}
    (d : Did fams r r') : Lower r r' ∧ Still r r' := by
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  have e := clear_of same (List.all_eq_true.1 c F hF)
  exact ⟨⟨e _ (by simp), e _ (by simp), by rw [e _ (by simp)]; exact UInt8.le_refl _⟩, fun i hi => e i (List.mem_append_right _ hi)⟩

theorem land_place {r r' : Ram} (d : Did landFam r r') : Lower r r' ∧ Still r r' := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
  have e := clear_of (l := [0xB5, 0x416] ++ going) same (by native_decide)
  have c0 : r 0xCE = n.toUInt8 := by simpa [VS.mem] using pre (0xCE, .set [n.toUInt8]) (by simp)
  have c3 : r' 0xCE = n.toUInt8 &&& 0xF0 := by simpa [VS.mem] using post (0xCE, .set [n.toUInt8 &&& 0xF0]) (by simp)
  refine ⟨⟨e _ (by simp), e _ (by simp), ?_⟩, fun i hi => e i (List.mem_append_right _ hi)⟩
  rw [c3, c0]; generalize n.toUInt8 = u; bv_decide

theorem push_low : ([0xCE, 0xB5, 0x416] : List UInt16).all (fun a => decide (a < 0x800)) = true := by decide

theorem collides_place {r r' : Ram} (t : Trip false true flying (effs2 collides) r r') : (Lower r r' ∧ Aside r r') ∨ r' 0x0E = 4 := by
  -- the stations before the push
  have go {j : Station late} {js : List (Station late)} {x : Ram} (hj : j.2.2 = flying) (o : j.1 = .opt)
      (ef : ∀ a b, j.2.1.eff a b → Lower a b ∧ Still a b)
      (next : ∀ {x}, Trip false true flying (effs2 js) x r' → Lower r x ∧ Still r x → (Lower r r' ∧ Aside r r') ∨ r' 0x0E = 4)
      (t : Trip false true flying (effs2 (j :: js)) x r') (h : Lower r x ∧ Still r x) : (Lower r r' ∧ Aside r r') ∨ r' 0x0E = 4 := by
    rcases t with ⟨_, t⟩ | ⟨e, _⟩ | ⟨a, b, s, e, t⟩
    · exact next t h
    · rw [o] at e; cases e
    · have t : Trip false true j.2.2 (effs2 js) b r' := t
      rw [hj] at t
      have p := still_flying s
      have q := ef a b e
      exact next t ⟨(h.1.trans p.1).trans q.1, (h.2.trans p.2).trans q.2⟩
  have mark {a b : Ram} (e' : b = a) : Lower a b ∧ Still a b := e' ▸ ⟨Lower.refl _, fun _ _ => rfl⟩
  have pole1 {x : Ram} (t : Trip false true flying (effs2 [(.opt, poleJ, gripping)]) x r') : (Lower x r' ∧ Still x r') ∨ r' 0x0E = 4 := by
    rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
    · exact .inl (still_flying t.2)
    · right
      obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam a b := e
      obtain rfl := List.mem_singleton.1 hF
      obtain rfl := List.mem_singleton.1 hq
      obtain rfl := List.mem_singleton.1 hl
      rw [t.2.1 0x0E List.mem_cons_self]
      simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)
  have pole {x : Ram} (t : Trip false true flying (effs2 [(.opt, markJointAt late late_limits 0xDE05, flying), (.opt, poleJ, gripping)]) x r') :
      (Lower x r' ∧ Still x r') ∨ r' 0x0E = 4 := by
    rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
    · exact pole1 t
    · have p := still_flying s
      have q : Lower a b ∧ Still a b := mark e
      exact (pole1 t).imp_left fun w => ⟨(p.1.trans q.1).trans w.1, (p.2.trans q.2).trans w.2⟩
  refine go rfl rfl (fun a b e => mark e) (fun t h => ?_) t ⟨Lower.refl _, fun _ _ => rfl⟩
  refine go rfl rfl (fun a b e => did_place (fams := upFam one9F 1) (by native_decide) e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e => mark e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e => did_place (fams := upFam blockW 0) (by native_decide) e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e => did_place (fams := upFam one9F 0xFE) (by native_decide) e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e => did_place (fams := latePower) (by native_decide) e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e => mark e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e => land_place e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e => mark e) (fun t h => ?_) t h
  rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
  · exact (pole t).imp_left fun p => ⟨h.1.trans p.1, .inl (h.2.trans p.2)⟩
  · have e : Push.Pushed a b := e
    have p := still_flying s
    have k : ∀ i ∈ vert, b i = a i := fun i hi => e.1 i (by revert i; decide)
    exact (pole t).imp_left fun q => ⟨((h.1.trans p.1).trans (.of_same k)).trans q.1, .inr ⟨a, b, h.2.trans p.2, e, q.2⟩⟩

/-- **What the first half of a frame did to him**: `a` is the state his routine began in, `b` the one behind it (`$B15A`). -/
def Ran (r e : Ram) : Prop := ∃ a b : Ram, (∀ i ∈ idle.held, i ≠ 0x791 → a i = r i) ∧ Play.Stepped a b ∧ ((Lower b e ∧ Aside b e) ∨ e 0x0E = 4 ∨ e 0x0E = 6)

#print axioms collides_place
end Smb.Level.Surface.Falling
