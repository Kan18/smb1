import Smb.Level.Surface.PoleAbove

/-!
# When `collided` is the collision

`collided` (`PoleMeets`) is `bgcApply` or, where his sides find the pole, the state behind his feet. `Ready.covered`, `Above.covered`: in the first case the path
condition `bgcOk` of `bgcApply` holds. `held`: in the second case the branch is that of `SideClimb`; at the middle 4 pixels of the pole's column he takes hold of it
(`Grabs`), and elsewhere the closed form `applyPole` of that branch is `collided`.
-/
namespace Smb.Level.Surface
open Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play
set_option maxRecDepth 12000

def Plain5 (t : UInt8) : Prop := t = 0 ∨ t = 0x24 ∨ t = 0x25 ∨ t = 0x54 ∨ t = 0x61

theorem plain_facts {t : UInt8} (h : Plain5 t) : coinTile t = false ∧ isCoin t = false ∧ (t == 0xC5) = false ∧ (t == 0x11) = false ∧ (t == 0x67) = false ∧
    (t == 0x68) = false ∧ (t == 0x6C) = false ∧ (t == 0x1F) = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
theorem bare_plain {t : UInt8} (h : Bare t) : Plain5 t := by rcases h with rfl | rfl | rfl <;> simp [Plain5]
theorem pole_plain (a : UInt16) : Plain5 (poleMap a) := by rcases pole_tiles a with h | h | h | h <;> rw [h] <;> simp [Plain5]

/-! ## The order of the side probes, over any tiles -/

/-- Which probe ends the side check: `a`, `c` the upper ones find a wall, `b`, `d` the lower ones find something. -/
def probeOf (a b c d : Bool) : UInt8 := bif a then 3 else bif b then 4 else bif c then 5 else bif d then 6 else 0

theorem low_high (h : UInt8) (a : 8 ≤ h) (b : h < 0xCF) : ¬ 0xE4 ≤ h ∧ ¬ h < 8 ∧ ¬ 0xD0 ≤ h := by bv_decide

theorem probe_form {s : Ram} (y1 : 8 ≤ s 0xCE) (y2 : s 0xCE < 0xCF) : sideHitProbe cart s =
    probeOf (decide (0x20 ≤ s 0xCE) && upperHit (sideTile cart s 3)) (sideTile cart s 4 != 0) (decide (0x20 ≤ s 0xCE) && upperHit (sideTile cart s 5))
      (sideTile cart s 6 != 0) := by
  obtain ⟨h1, h2, h3⟩ := low_high _ y1 y2
  unfold sideHitProbe probeOf
  simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, Bool.cond_false, Bool.or_self]

theorem climb_not0 {t : UInt8} (h : climbable t = true) : (t != 0) = true := by
  revert h; unfold climbable climbExt; simp only [bne]; bv_decide

/-- If the check does not end at the pole, no lower probe finds it. -/
theorem none_climbs (T : UInt8 → UInt8) {p : UInt8} {a c : Bool} (hp : p = probeOf a (T 4 != 0) c (T 6 != 0)) (n : (p != 0 && climbable (T p)) = false)
    (found : climbable (T 4) = true ∨ climbable (T 6) = true → a = false ∧ (climbable (T 4) = true ∨ (T 4 != 0) = false ∧ c = false ∧ climbable (T 6) = true)) :
    climbable (T 4) = false ∧ climbable (T 6) = false := by
  have no : ¬ (climbable (T 4) = true ∨ climbable (T 6) = true) := by
    intro k
    obtain ⟨rfl, c4 | ⟨z4, rfl, c6⟩⟩ := found k
    · rw [climb_not0 c4] at hp
      have hp : p = 4 := hp
      subst hp; rw [c4] at n; exact absurd n (by decide)
    · rw [z4, climb_not0 c6] at hp
      have hp : p = 6 := hp
      subst hp; rw [c6] at n; exact absurd n (by decide)
  exact ⟨by simpa using fun h => no (.inl h), by simpa using fun h => no (.inr h)⟩

theorem climb_pole {t : UInt8} (h : climbable t = true) (p : Plain5 t) : t = 0x24 ∨ t = 0x25 := by
  rcases p with rfl | rfl | rfl | rfl | rfl
  · exact absurd h (by decide)
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- If it ends at the pole, a lower probe found it. -/
theorem one_climbs (T : UInt8 → UInt8) {p : UInt8} (hp : p = probeOf (upperHit (T 3)) (T 4 != 0) (upperHit (T 5)) (T 6 != 0)) (nz : (p != 0) = true)
    (c : climbable (T p) = true) (t : ∀ k, k = 4 ∨ k = 6 → Plain5 (T k)) :
    ∃ k, upperHit (T 3) = false ∧ (k = 4 ∨ (k = 6 ∧ T 4 = 0 ∧ upperHit (T 5) = false)) ∧ (T k = 0x24 ∨ T k = 0x25) := by
  cases u3 : upperHit (T 3) <;> rw [u3] at hp
  · cases z4 : T 4 != 0 <;> rw [z4] at hp
    · cases u5 : upperHit (T 5) <;> rw [u5] at hp
      · cases z6 : T 6 != 0 <;> rw [z6] at hp
        · have hp : p = 0 := hp
          subst hp; exact absurd nz (by decide)
        · have hp : p = 6 := hp
          subst hp; exact ⟨6, rfl, .inr ⟨rfl, by simpa using z4, rfl⟩, climb_pole c (t 6 (.inr rfl))⟩
      · have hp : p = 5 := hp
        subst hp; rw [up_climb u5] at c; exact absurd c (by decide)
    · have hp : p = 4 := hp
      subst hp; exact ⟨4, rfl, .inl rfl, climb_pole c (t 4 (.inl rfl))⟩
  · have hp : p = 3 := hp
    subst hp; rw [up_climb u3] at c; exact absurd c (by decide)

theorem off_side {r : Ram} (n : onPole r = false) (imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false) :
    (sideHitProbe cart (sideInput r) != 0 && climbable (sideTile cart (sideInput r) (sideHitProbe cart (sideInput r)))) = false := by
  unfold onPole at n; rw [imp] at n; exact n

/-! ## The path condition -/

theorem ok_of {r : Ram} (head : headProbed cart (bgcPre r) = true → headTile cart (bgcPre r) (bgcY (bgcPre r)) = 0 ∨
      solidTile (headTile cart (bgcPre r) (bgcY (bgcPre r))) = true ∧ Plain5 (headTile cart (bgcPre r) (bgcY (bgcPre r))))
    (fl : Plain5 (footTileL cart (bgcPre r) (bgcY (bgcPre r)))) (fr : Plain5 (footTileR cart (bgcPre r) (bgcY (bgcPre r))))
    (up : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false → upperProbes (sideInput r) = true →
      Plain5 (sideTile cart (sideInput r) 3) ∧ Plain5 (sideTile cart (sideInput r) 5))
    (lo : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false → lowerProbes (sideInput r) = true →
      (Plain5 (sideTile cart (sideInput r) 4) ∧ climbable (sideTile cart (sideInput r) 4) = false) ∧
      Plain5 (sideTile cart (sideInput r) 6) ∧ climbable (sideTile cart (sideInput r) 6) = false) : bgcOk r = true := by
  have ft : Plain5 (footTile cart (bgcPre r) (bgcY (bgcPre r))) := by
    unfold footTile; cases footTileL cart (bgcPre r) (bgcY (bgcPre r)) == 0
    · exact fl
    · exact fr
  have h1 : headCoin cart (bgcPre r) (bgcY (bgcPre r)) = false := by
    unfold headCoin; cases p : headProbed cart (bgcPre r)
    · rfl
    · rcases head p with t | t
      · rw [t]; decide
      · rw [(plain_facts t.2).1]; rfl
  have h2 : headHit cart (bgcPre r) (bgcY (bgcPre r)) = false := by
    unfold headHit headBlocked; cases p : headProbed cart (bgcPre r)
    · simp
    · rcases head p with t | t
      · simp [t]
      · simp [t.1]
  have h3 : footCoin cart (bgcPre r) (bgcY (bgcPre r)) = false := by
    unfold footCoin; rw [(plain_facts fl).1, (plain_facts fr).1]; simp
  have h4 : footAxeAt cart (bgcPre r) (bgcY (bgcPre r)) = false := by
    unfold footAxeAt; rw [(plain_facts ft).2.2.1]; simp
  have h5 : pipeEntryAt cart (bgcPre r) (bgcY (bgcPre r)) = false := by
    unfold pipeEntryAt; rw [(plain_facts fr).2.2.2.1]; simp
  have h6 : springLand cart (bgcPre r) (bgcY (bgcPre r)) = false := by
    unfold springLand; rw [(plain_facts ft).2.2.2.2.1, (plain_facts ft).2.2.2.2.2.1]; simp
  have h7 : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false →
      (noSideCoin cart (sideInput r) && noSideClimb cart (sideInput r) && noSidePipeEntry cart (sideInput r)) = true := by
    intro imp
    have pe {t : UInt8} (h : Plain5 t) : pipeEntry (sideInput r) t = false := by
      unfold pipeEntry; rw [(plain_facts h).2.2.2.2.2.2.1, (plain_facts h).2.2.2.2.2.2.2]; simp
    unfold noSideCoin noSideClimb noSidePipeEntry
    cases u : upperProbes (sideInput r) <;> cases l : lowerProbes (sideInput r)
    · rfl
    · have k := lo imp l
      simp [(plain_facts k.1.1).2.1, (plain_facts k.2.1).2.1, k.1.2, k.2.2, pe k.1.1, pe k.2.1]
    · have k := up imp u
      simp [(plain_facts k.1).2.1, (plain_facts k.2).2.1, pe k.1, pe k.2]
    · have k := lo imp l
      have j := up imp u
      simp [(plain_facts k.1.1).2.1, (plain_facts k.2.1).2.1, k.1.2, k.2.2, pe k.1.1, pe k.2.1, (plain_facts j.1).2.1, (plain_facts j.2).2.1, pe j.1, pe j.2]
  unfold bgcOk
  show (!bgcGo r || (!headCoin cart (bgcPre r) (bgcY (bgcPre r)) && !headHit cart (bgcPre r) (bgcY (bgcPre r)) && !footCoin cart (bgcPre r) (bgcY (bgcPre r)) &&
    !footAxeAt cart (bgcPre r) (bgcY (bgcPre r)) && !pipeEntryAt cart (bgcPre r) (bgcY (bgcPre r)) && !springLand cart (bgcPre r) (bgcY (bgcPre r)) &&
    (impeded cart (bgcPre r) (bgcY (bgcPre r)) || noSideCoin cart (sideInput r) && noSideClimb cart (sideInput r) && noSidePipeEntry cart (sideInput r)))) = true
  rw [h1, h2, h3, h4, h5, h6]
  cases imp : impeded cart (bgcPre r) (bgcY (bgcPre r))
  · rw [h7 imp]; simp
  · simp

theorem off_pole {r : Ram} (n : onPole r = false) : collided r = bgcApply r := by unfold collided; rw [n]; rfl

theorem Above.covered {r : Ram} (h : Above r) (n : onPole r = false) : bgcOk r = true ∧ collided r = bgcApply r := by
  refine ⟨?_, off_pole n⟩
  have a := h.air.2.2
  have b := h.beside
  have t := b.tiles
  refine ok_of (fun p => ?_) (bare_plain a.feet.1) (bare_plain a.feet.2) (fun _ u => ?_) (fun _ l => ?_)
  · have k := a.headTile p
    generalize headTile cart (bgcPre r) (bgcY (bgcPre r)) = t at k
    rcases k with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨by decide, by simp [Plain5]⟩
    · exact .inr ⟨by decide, by simp [Plain5]⟩
  · unfold upperProbes at u
    have u := of_decide_eq_true (Bool.and_eq_true_iff.1 u).1
    exact ⟨bare_plain (t.1 u).1, bare_plain (t.1 u).2⟩
  · unfold lowerProbes at l
    have l := of_decide_eq_true (Bool.and_eq_true_iff.1 l).1
    have k := t.2 l
    have hi := high_add _ b.y
    have u (z : UInt8) (w : 0x20 ≤ sideInput r 0xCE → Bare z) : (decide (0x20 ≤ sideInput r 0xCE) && upperHit z) = false := by
      by_cases h : 0x20 ≤ sideInput r 0xCE
      · rw [bare_up (w h), Bool.and_false]
      · rw [decide_eq_false h, Bool.false_and]
    have hp := probe_form l hi.2.2.2.2.1
    rw [u _ fun h => (t.1 h).1, u _ fun h => (t.1 h).2] at hp
    have no := none_climbs (sideTile cart (sideInput r)) hp (off_side n a.quiet.2) fun c => ⟨rfl, by
      rcases bare_climb k.1 with z | z
      · rcases c with c | c
        · exact .inl c
        · exact .inr ⟨by rw [z]; rfl, rfl, c⟩
      · exact .inl z⟩
    exact ⟨⟨bare_plain k.1, no.1⟩, bare_plain k.2, no.2⟩

/-- The pole at a lower probe is what the side check finds. -/
theorem pole_found {x y sd : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xB4) (hs : sd = 8 ∨ sd = 0x18)
    (h : climbable (tileAt x y 2 0x18) = true ∨ climbable (tileAt x y 0x0D 0x18) = true) : upperHit (tileAt x y 2 sd) = false ∧
    (climbable (tileAt x y 2 0x18) = true ∨ (tileAt x y 2 0x18 != 0) = false ∧ upperHit (tileAt x y 0x0D sd) = false ∧ climbable (tileAt x y 0x0D 0x18) = true) := by
  unfold tileAt poleMap cellAt upperHit climbable climbExt at *
  simp only [bne] at *
  bv_decide

theorem u8_ge8 {a : UInt8} (h : 0xA0 ≤ a) : 8 ≤ a := by bv_decide
theorem u8_ge20 {a : UInt8} (h : 0xA0 ≤ a) : 0x20 ≤ a := by bv_decide
theorem u8_20 {a : UInt8} (h : 0x20 ≤ a) : 8 ≤ a := by bv_decide

theorem Ready.covered {r : Ram} (h : Ready r) (n : onPole r = false) : bgcOk r = true ∧ collided r = bgcApply r := by
  refine ⟨?_, off_pole n⟩
  obtain ⟨ft, sd⟩ := h.states
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem ft.box))
  have bx := box_small _ ft.box
  refine ok_of (fun _ => ?_) ?_ ?_ (fun imp _ => ?_) (fun imp _ => ?_)
  · have k := head_tiles _ _ _ (ft.tile ad.1 (by decide) bx.1) ft.x1 ft.x2 ft.y1 ft.y2 bx.2.2.1
    change headTile cart (bgcPre r) (bgcY (bgcPre r)) = 0 ∨ headTile cart (bgcPre r) (bgcY (bgcPre r)) = 0x25 ∨ headTile cart (bgcPre r) (bgcY (bgcPre r)) = 0x61 at k
    generalize headTile cart (bgcPre r) (bgcY (bgcPre r)) = t at k
    rcases k with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨by decide, by simp [Plain5]⟩
    · exact .inr ⟨by decide, by simp [Plain5]⟩
  · unfold footTileL; rw [ft.tile ad.2.1 (by decide) (by decide)]; exact pole_plain _
  · unfold footTileR; rw [ft.tile ad.2.2.1 (by decide) (by decide)]; exact pole_plain _
  all_goals
    obtain ⟨sb, s6, s8, y1, y2, eb⟩ := sd imp
    have x1 : 0x40 ≤ sideInput r 0x86 := by rw [s8]; exact h.x1
    have x2 : sideInput r 0x86 < 0x80 := by rw [s8]; exact h.x2
    have rd {k dx dy : UInt8} (e : bbXAdd cart (bbOffset cart (bgcY (bgcPre r)) + k) = dx ∧ bbYAdd cart (bbOffset cart (bgcY (bgcPre r)) + k) = dy)
        (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) : sideTile cart (sideInput r) k = tileAt (sideInput r 0x86) (sideInput r 0xCE) dx dy := by
      unfold sideTile; rw [eb]; exact read0 sb s6 x1 x2 y1 (y_low _ y2) e.1 e.2 hx hy
    have t3 := rd ad.2.2.2.1 (by decide) bx.2.1
    have t5 := rd ad.2.2.2.2.2.1 (by decide) bx.2.1
    have t4 := rd ad.2.2.2.2.1 (by decide) (by decide)
    have t6 := rd ad.2.2.2.2.2.2 (by decide) (by decide)
  · rw [t3, t5]; exact ⟨pole_plain _, pole_plain _⟩
  · have hs : sideDy (bgcY (bgcPre r)) = 8 ∨ sideDy (bgcY (bgcPre r)) = 0x18 := bx.2.2.2.imp (·.2) (·.2)
    have hp := probe_form (s := sideInput r) (u8_ge8 y1) (y_low _ y2)
    rw [decide_eq_true (u8_ge20 y1), Bool.true_and, Bool.true_and] at hp
    have no := none_climbs (sideTile cart (sideInput r)) hp (off_side n imp) fun c => by
      have k := pole_found x1 x2 y1 y2 hs (by rw [← t4, ← t6]; exact c)
      rw [← t3, ← t4, ← t5, ← t6] at k
      exact k
    exact ⟨⟨by rw [t4]; exact pole_plain _, no.1⟩, by rw [t6]; exact pole_plain _, no.2⟩

/-! ## Where his sides find the pole -/

theorem held {r : Ram} (go : bgcGo r = true) (n : onPole r = true) (y1 : 0x20 ≤ sideInput r 0xCE) (y2 : sideInput r 0xCE < 0xCF)
    (t : ∀ k, k = 4 ∨ k = 6 → Plain5 (sideTile cart (sideInput r) k)) : ∃ k, Branch (sideInput r) cart k ∧
    (window (sideInput r) = true → Grabs r k) ∧ (window (sideInput r) = false → ∀ i, i ≠ 0xEB → applyPole r k i = collided r i) := by
  have n' := n
  unfold onPole at n'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at n'
  obtain ⟨⟨imp, nz⟩, c⟩ := n'
  have hp := probe_form (u8_20 y1) y2
  rw [decide_eq_true y1, Bool.true_and, Bool.true_and] at hp
  obtain ⟨k, k1, k2, k3⟩ := one_climbs (sideTile cart (sideInput r)) hp nz c t
  have br : Branch (sideInput r) cart k := ⟨⟨y1, y2⟩, k1, k2, k3⟩
  refine ⟨k, br, fun w => ⟨go, imp, br, w⟩, fun w i e => ?_⟩
  unfold applyPole sideApply collided
  rw [n]
  simp only [w, beq_false_of_ne e, Bool.cond_false, ite_true]
  exact side_eq _ _ _ (beq_false_of_ne e)

#print axioms Above.covered
#print axioms Ready.covered
#print axioms held
end Smb.Level.Surface
