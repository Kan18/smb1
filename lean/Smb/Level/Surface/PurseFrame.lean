import Smb.Level.Surface.PurseRun
import Smb.Level.Surface.PurseGlide
import Smb.Level.Surface.FairLight
import Smb.Level.Surface.LateOwnEnd

/-!
# The collision makes no hammer, and a power-up only out of a block

`collide_coins`: `Falling.collide_run`, and if no misc object of the slots 6 to 8 is a hammer in front of the collision (`Coins`), none is at the enemies; and the sixth slot is as it was, or a power-up has just come out of
a block (`Slot6`). Wherever he is, and whatever his size.
-/
namespace Smb.Level.Surface.Purse
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Falling

variable {r r' q : Ram}

/-- A power-up has just come out of a block. -/
def Fresh (r : Ram) : Prop := r 0x14 = 1 ∧ r 0x1B = 0x2E ∧ r 0x23 = 1
/-- What the collision does to the sixth slot. -/
def Slot6 (q r : Ram) : Prop := (r 0x14 = q 0x14 ∧ r 0x1B = q 0x1B) ∨ Fresh r

def six : List UInt16 := [0x14, 0x1B, 0x23]
theorem slot_same (h : Slot6 q r) (e : ∀ a ∈ six, r' a = r a) : Slot6 q r' :=
  h.imp (fun h => ⟨(e _ (by decide)).trans h.1, (e _ (by decide)).trans h.2⟩) fun h => ⟨(e _ (by decide)).trans h.1, (e _ (by decide)).trans h.2.1, (e _ (by decide)).trans h.2.2⟩

theorem more_still {m : Follow} (h : (more m).Still r r') : m.Still r r' := ⟨fun a ha => h.1 a (List.mem_cons_of_mem _ ha), fun d hd => h.2 d (List.mem_append_left _ hd)⟩
theorem more_coins {m : Follow} (h : (more m).Still r r') (co : Coins r) : Coins r' := fun a ha => by
  rcases h.2 (a, .set [1]) (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)) with e | e
  · rw [show r' a = r a from e]; exact co a ha
  · rw [show r' a = 1 by simpa [VS.mem] using e]; decide
theorem more_six {m : Follow} (k : 0x14 ∈ m.held ∧ 0x1B ∈ m.held) (h : (more m).Still r r') : ∀ a ∈ six, r' a = r a := fun a ha => by
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact h.1 _ (List.mem_cons_of_mem _ k.1)
  · exact h.1 _ (List.mem_cons_of_mem _ k.2)
  · exact h.1 _ List.mem_cons_self

/-! ## Back to `Collided` -/

/-- The stations of the second list, with more said. -/
inductive Less : List (Play.Kind × (Ram → Ram → Prop) × Follow) → List (Play.Kind × (Ram → Ram → Prop) × Follow) → Prop
  | nil : Less [] []
  | cons {k : Play.Kind} {R R' : Ram → Ram → Prop} {m : Follow} {es es' : List (Play.Kind × (Ram → Ram → Prop) × Follow)} (h : ∀ a b, R a b → R' a b) (t : Less es es') : Less ((k, R, more m) :: es) ((k, R', m) :: es')

theorem trip_less {g e : Bool} {es es' : List (Play.Kind × (Ram → Ram → Prop) × Follow)} (L : Less es es') : ∀ {m : Follow} {r r' : Ram}, Trip g e (more m) es r r' → Trip g e m es' r r' := by
  induction L with
  | nil => exact fun t => ⟨t.1, more_still t.2⟩
  | cons h _ ih =>
    intro m r r' t
    rcases t with t | t | ⟨a, b, s, k, t⟩
    · exact .inl ⟨t.1, ih t.2⟩
    · exact .inr (.inl ⟨t.1, t.2.1, more_still t.2.2⟩)
    · exact .inr (.inr ⟨a, b, more_still s, h _ _ k, ih t⟩)

theorem fresh_power {x y : Ram} (d : Did freshFam x y) : Did latePower x y := by
  obtain ⟨F, hF, p, hp, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨row, hr, rfl⟩ := List.mem_map.1 hp
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨row, hr, rfl⟩, pre, ⟨_, List.mem_singleton.2 rfl, fun c hc => post c (by
    simp only [powerNew, freshNew, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
    rcases hc with rfl | rfl <;> simp)⟩, same⟩

theorem hits_less : Less (effs2 hits) (effs2 Falling.collides) := by
  have i {R : Ram → Ram → Prop} : ∀ a b, R a b → R a b := fun _ _ h => h
  exact .cons i (.cons i (.cons i (.cons i (.cons i (.cons (fun _ _ => fresh_power) (.cons i (.cons i (.cons i (.cons i (.cons i (.cons i .nil)))))))))))

/-! ## The cells -/

private theorem did_same {x y : Ram} {fams : List Family} {l : List UInt16} (c : (fams.all fun F => l.all fun a => decide (a < 0x800) && !inRanges F.writes a) = true) (d : Did fams x y) : ∀ a ∈ l, y a = x a := by
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  exact clear_of same (List.all_eq_true.1 c F hF)

/-- No cut of the collision writes these cells, but the power-up its own. -/
theorem hits_cells : ∀ j ∈ hits, ∀ x y, j.2.1.eff x y → (∀ a ∈ coinCells, y a = x a) ∧ ((∀ a ∈ six, y a = x a) ∨ Fresh y) := by
  have mark (x y : Ram) (e : y = x) : (∀ a ∈ coinCells, y a = x a) ∧ ((∀ a ∈ six, y a = x a) ∨ Fresh y) := ⟨fun _ _ => by rw [e], .inl fun _ _ => by rw [e]⟩
  have go {fams : List Family} (c : (fams.all fun F => (coinCells ++ six).all fun a => decide (a < 0x800) && !inRanges F.writes a) = true) (x y : Ram) (d : Did fams x y) :
      (∀ a ∈ coinCells, y a = x a) ∧ ((∀ a ∈ six, y a = x a) ∨ Fresh y) :=
    ⟨fun a ha => did_same c d a (List.mem_append_left _ ha), .inl fun a ha => did_same c d a (List.mem_append_right _ ha)⟩
  intro j hj
  simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mark
  · exact go (fams := upFam one9F 1) (by native_decide)
  · exact mark
  · exact go (fams := upFam blockW 0) (by native_decide)
  · exact go (fams := upFam one9F 0xFE) (by native_decide)
  · intro x y (d : Did freshFam x y)
    refine ⟨did_same (l := coinCells) (by native_decide) d, .inr ?_⟩
    obtain ⟨F, hF, p, hp, _, ⟨l, hl, post⟩, _⟩ := d
    obtain rfl := List.mem_singleton.1 hF
    obtain ⟨row, _, rfl⟩ := List.mem_map.1 hp
    obtain rfl := List.mem_singleton.1 hl
    have k {a : UInt16} {v : UInt8} (m : (a, VS.set [v]) ∈ freshNew) : y a = v := by simpa [VS.mem] using post _ m
    exact ⟨k (by simp [freshNew]), k (by simp [freshNew]), k (by simp [freshNew])⟩
  · exact mark
  · exact go (fams := landFam) (by native_decide)
  · exact mark
  · exact fun x y e => ⟨fun a ha => (show Push.Pushed x y from e).1 a (by revert a; decide), .inl fun a ha => (show Push.Pushed x y from e).1 a (by revert a; decide)⟩
  · exact mark
  · exact go (fams := poleFam) (by native_decide)

private theorem hits_modes : ∀ m ∈ more flying :: (effs2 hits).map (·.2.2), ∃ n : Follow, m = more n ∧ 0x14 ∈ n.held ∧ 0x1B ∈ n.held := by
  have a : 0x14 ∈ flying.held ∧ 0x1B ∈ flying.held := by native_decide
  have b : 0x14 ∈ gripping.held ∧ 0x1B ∈ gripping.held := by native_decide
  intro m hm
  simp only [effs2, hits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨flying, rfl, a⟩ | exact ⟨gripping, rfl, b⟩

theorem trip_cells (t : Trip false true (more flying) (effs2 hits) r r') (h : (Coins q → Coins r) ∧ Slot6 q r) : (Coins q → Coins r') ∧ Slot6 q r' := by
  refine Trip.inv (fun x => (Coins q → Coins x) ∧ Slot6 q x) (fun m hm x y s h => ?_) (fun j hj x y e h => ?_) t h
  · obtain ⟨n, rfl, k⟩ := hits_modes m hm
    exact ⟨fun co => more_coins s (h.1 co), slot_same h.2 (more_six k s)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    obtain ⟨a, b⟩ := hits_cells i hi _ _ e
    exact ⟨fun co i hi => by rw [a i hi]; exact h.1 co i hi, b.elim (slot_same h.2) .inr⟩

/-- **From behind his movement to the enemies**, with the coins and the sixth slot. -/
theorem collide_coins {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (m : Has behindC c.p.ram) :
    Thru late.spec V c fun e => Here 0xAEF6 0xF9 .top e ∧ Has bodyC e.p.ram ∧ (∀ a ∈ saved, e.p.ram a = c.p.ram a) ∧ Collided c.p.ram e.p.ram ∧ (Coins c.p.ram → Coins e.p.ram) ∧ Slot6 c.p.ram e.p.ram := by
  refine (body_goes (l := homeC ++ bodyC) run_coins (by native_decide) (fun s hs => ?_) (fun s hs => ?_) h m).bind fun d ⟨g, k, s, t⟩ => ?_
  · simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sign_free
    all_goals first | exact fun _ => True.intro | exact fun _ => trivial
  · simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have t0 : Trip false true flying (effs2 Falling.collides) c.p.ram d.p.ram := trip_less hits_less t
  have e4 := collides_mode t0 (by simpa [VS.mem] using m (0x0E, .set [8]) List.mem_cons_self)
  refine (body_goes (js := []) (st := (0x0E, .set [3, 4, 8]) :: (homeC ++ bodyC)) (l := bodyC) glide_coins body_plain (by simp) (by simp) g (fun x hx => ?_)).mono fun z ⟨g', k', s', t'⟩ => ?_
  · rcases List.mem_cons.1 hx with rfl | hx
    · simpa [VS.mem] using e4
    · exact k x hx
  · obtain ⟨a, b⟩ := trip_cells t ⟨id, .inl ⟨rfl, rfl⟩⟩
    exact ⟨g', k', fun a ha => (s' a ha).trans (s a ha), ⟨d.p.ram, t0, more_still t'.2⟩, fun co => more_coins t'.2 (a co), slot_same b (more_six (by native_decide) t'.2)⟩

#print axioms collide_coins
end Smb.Level.Surface.Purse
