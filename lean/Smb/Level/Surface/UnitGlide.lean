import Smb.Level.Surface.FairRun
import Smb.Level.Surface.UnitTrailFrame

/-!
# `Swept` from `Collided`, while he stays under control

`Collided.swept`: what `collide_run` says of the collision with the blocks gives `Swept`, if `$0E` is 8 at the enemies; only the coins (`$30`-`$32`) are asked for besides.
`Collided.mode`: `$0E` is 8, 3, 6 or 4.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Soon
open Smb.Level.Surface.Falling (Collided flying gliding gripping poleJ Lower Aside collides_mode collides_place)
open Smb.Routine.EnemyBox (at16)

/-- The cells no station of the collision writes. -/
def fast : List UInt16 := [0x09, 0x747, 0x756, 0x7F8, 0x7F9, 0x7FA, 0x71A, 0x71B, 0x71C, 0x71D, 0x4AC, 0x4AE]

private theorem fast_flying : ∀ a ∈ fast, a ∈ flying.held := by
  have : (fast.all fun a => flying.held.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem fast_gliding : ∀ a ∈ fast, a ∈ gliding.held := by
  have : (fast.all fun a => gliding.held.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

private theorem front_keep : ∀ j ∈ Falling.collides.dropLast, j.1 = .opt ∧ j.2.2 = flying ∧ ∀ x y, j.2.1.eff x y → ∀ a ∈ fast, y a = x a := by
  have mark (x y : Ram) (e : y = x) : ∀ a ∈ fast, y a = x a := fun _ _ => by rw [e]
  have did {fams : List Family} (c : (fams.all fun F => fast.all fun a => decide (a < 0x800) && !inRanges F.writes a) = true) (x y : Ram) (d : Did fams x y) :
      ∀ a ∈ fast, y a = x a := by
    obtain ⟨F, hF, _, _, _, _, same⟩ := d
    exact clear_of same (List.all_eq_true.1 c F hF)
  intro j hj
  simp only [Falling.collides, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, mark⟩
  · exact ⟨rfl, rfl, did (fams := Falling.upFam Falling.one9F 1) (by native_decide)⟩
  · exact ⟨rfl, rfl, mark⟩
  · exact ⟨rfl, rfl, did (fams := Falling.upFam Falling.blockW 0) (by native_decide)⟩
  · exact ⟨rfl, rfl, did (fams := Falling.upFam Falling.one9F 0xFE) (by native_decide)⟩
  · exact ⟨rfl, rfl, did (fams := latePower) (by native_decide)⟩
  · exact ⟨rfl, rfl, mark⟩
  · exact ⟨rfl, rfl, did (fams := Falling.landFam) (by native_decide)⟩
  · exact ⟨rfl, rfl, mark⟩
  · exact ⟨rfl, rfl, fun x y e a ha => (show Push.Pushed x y from e).1 a (by revert a; decide)⟩
  · exact ⟨rfl, rfl, mark⟩

/-- Before the pole's station the cells stay, and behind it `$0E` is 4. -/
theorem trip_fast : ∀ {js : List (Station late)} {r r' : Ram}, (∀ j ∈ js, j.1 = .opt ∧ j.2.2 = flying ∧ ∀ x y, j.2.1.eff x y → ∀ a ∈ fast, y a = x a) →
    Trip false true flying (effs2 (js ++ [(.opt, poleJ, gripping)])) r r' → (∀ a ∈ fast, r' a = r a) ∨ r' 0x0E = 4
  | [], r, r', _, t => by
    rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
    · exact .inl fun i hi => t.2.1 i (fast_flying i hi)
    · right
      obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did Falling.poleFam a b := e
      obtain rfl := List.mem_singleton.1 hF
      obtain rfl := List.mem_singleton.1 hq
      obtain rfl := List.mem_singleton.1 hl
      rw [t.2.1 0x0E List.mem_cons_self]
      simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)
  | j :: js, r, r', h, t => by
    obtain ⟨o, m, ef⟩ := h j List.mem_cons_self
    have rest := fun i hi => h i (List.mem_cons_of_mem _ hi)
    rcases t with ⟨_, t⟩ | ⟨g, _⟩ | ⟨a, b, s, e, t⟩
    · exact trip_fast rest t
    · rw [o] at g; cases g
    · have t : Trip false true j.2.2 (effs2 (js ++ [(.opt, poleJ, gripping)])) b r' := t
      rw [m] at t
      exact (trip_fast rest t).imp_left fun k i hi => ((k i hi).trans (ef a b e i hi)).trans (s.1 i (fast_flying i hi))

variable {q e : Ram}

theorem glide_mode {d : Ram} (s : gliding.Still d e) : e 0x0E = d 0x0E ∨ e 0x0E = 6 :=
  (s.2 (0x0E, .set [6]) (List.mem_singleton.2 rfl)).imp id fun k => by simpa [VS.mem] using k

theorem Collided.mode (h : Collided q e) (q8 : q 0x0E = 8) : e 0x0E = 8 ∨ e 0x0E = 3 ∨ e 0x0E = 6 ∨ e 0x0E = 4 := by
  obtain ⟨d, t, s⟩ := h
  have k := collides_mode t q8
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases glide_mode s with g | g
  · rw [g]; rcases k with k | k | k <;> simp [k]
  · exact .inr (.inr (.inl g))

theorem Collided.fast (h : Collided q e) (e8 : e 0x0E = 8) : ∀ a ∈ Steer.fast, e a = q a := by
  obtain ⟨d, t, s⟩ := h
  have d8 : d 0x0E = 8 := by
    rcases glide_mode s with g | g
    · exact g.symm.trans e8
    · rw [e8] at g; exact absurd g (by decide)
  rcases trip_fast (js := Falling.collides.dropLast) front_keep t with k | k
  · exact fun a ha => (s.1 a (fast_gliding a ha)).trans (k a ha)
  · rw [d8] at k; exact absurd k (by decide)

theorem Collided.beside (h : Collided q e) (e8 : e 0x0E = 8) : Lower q e ∧ Aside q e := by
  rcases h.place with k | k | k
  · exact k
  · rw [e8] at k; exact absurd k (by decide)
  · rw [e8] at k; exact absurd k (by decide)

theorem lower_tall (h : Lower q e) : tall e ≤ tall q := by
  obtain ⟨a, b, c⟩ := h
  unfold tall high24
  rw [a, b]
  generalize q 0xB5 = p; generalize q 0x416 = m
  generalize q 0xCE = y at *; generalize e 0xCE = z at *
  bv_decide

/-- Where a wall can push him: not a pixel, or one to the left, or one to the right while he does not move forward. -/
theorem aside_px (h : Aside q e) (lo : 684032 ≤ placeR q) (hi : placeR q < 819200) :
    e 0x400 = q 0x400 ∧ (Push.px e = Push.px q ∨ Push.px e + 1 = Push.px q ∨ (Push.px e = Push.px q + 1 ∧ (q 0x57 = 0 ∨ 0x80 ≤ q 0x57))) := by
  have p : 2672 ≤ Push.px q ∧ Push.px q < 3200 := by
    have := (q 0x400).toNat_lt
    unfold placeR at lo hi; unfold Push.px; omega
  have go {a b : Ram} (s : Falling.Still a b) : b 0x400 = a 0x400 ∧ Push.px b = Push.px a ∧ b 0x57 = a 0x57 :=
    ⟨s _ (by decide), by unfold Push.px; rw [s _ (by decide), s _ (by decide)], s _ (by decide)⟩
  rcases h with h | ⟨a, b, h1, h2, h3⟩
  · exact ⟨(go h).1, .inl (go h).2.1⟩
  obtain ⟨a1, a2, a3⟩ := go h1
  obtain ⟨b1, b2, _⟩ := go h3
  refine ⟨(b1.trans (h2.1 _ (by decide))).trans a1, ?_⟩
  rw [b2]
  rcases h2.2 with ⟨_, k1, k2⟩ | ⟨_, ⟨_, k⟩ | ⟨k0, k⟩⟩
  · exact .inl (by rw [← a2]; unfold Push.px; rw [k1, k2])
  · rw [a2] at k; exact .inr (.inl (by omega))
  · rw [a2] at k; rw [a3] at k0
    exact .inr (.inr ⟨by omega, back_speed _ (by simpa using k0)⟩)

theorem px_place (r : Ram) : placeR r = 256 * (Push.px r : Int) + (r 0x400).toNat := by unfold placeR Push.px; omega
theorem px_at (r : Ram) : (at16 (r 0x6D) (r 0x86)).toNat = Push.px r := at16_nat _ _

/-- **While he stays under control, `Collided` is `Swept`.** -/
theorem Collided.swept (h : Collided q e) (e8 : e 0x0E = 8) (lo : 684032 ≤ placeR q) (hi : placeR q < 819200)
    (co : (∀ a ∈ coinCells, q a < 0x30) → ∀ a ∈ coinCells, e a < 0x30) : Swept q e := by
  obtain ⟨lw, sd⟩ := Collided.beside h e8
  have k := Collided.fast h e8
  obtain ⟨f, p⟩ := aside_px sd lo hi
  have pq : 2672 ≤ Push.px q ∧ Push.px q < 3200 := by
    have := (q 0x400).toNat_lt
    rw [px_place] at lo hi; omega
  refine ⟨.inl e8, fun _ => lower_tall lw, fun _ => ?_, co, fun n => h.herd, fun a ha => k a (by revert a; decide), fun a ha => k a (by revert a; decide), fun _ => ?_,
    fun a ha => k a (by revert a; decide)⟩
  · unfold Pushes
    rw [px_place, px_place, f]
    rcases p with p | p | ⟨p, v⟩
    · left; omega
    · left; omega
    · exact .inr ⟨v, by omega⟩
  · have eq : (at16 (q 0x6D) (q 0x86)).toNat = Push.px q := px_at q
    have ee : (at16 (e 0x6D) (e 0x86)).toNat = Push.px e := px_at e
    rcases p with p | p | ⟨p, _⟩
    · exact .inl (UInt16.toNat_inj.1 (by omega))
    · refine .inr (.inr (UInt16.toNat_inj.1 ?_))
      rw [UInt16.toNat_sub, show (1 : UInt16).toNat = 1 from rfl]; omega
    · refine .inr (.inl (UInt16.toNat_inj.1 ?_))
      rw [UInt16.toNat_add, show (1 : UInt16).toNat = 1 from rfl]; omega

#print axioms Collided.swept
end Smb.Level.Surface.Steer
