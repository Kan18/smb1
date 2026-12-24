import Smb.Level.Surface.PoleCovered
import Smb.Sim.SideClimbOff

/-!
# The ROM's run of the collision by the pole ends in `collided`

`collision_run`: from `$B15A` in routine 8 (`$0E` = 8, `S = $F7`) near the pole (`Ready` or `Above`), `jsr PlayerBGCollision` comes back to `$B15D` with
`collided r` outside the scratch cells `bgcOut`, whether his sides find the pole or not. The only case left out is `Holds r`: his sides find the pole while he is
at the middle 4 pixels of its column. There the ROM does take hold of it (`$DE45` on), so `collided r` is not the result. `Holds.grabs`: from height `$20` on that
is `Grabs`.
-/
namespace Smb.Level.Surface
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play Smb.Abs
set_option maxRecDepth 12000

/-- He takes hold of the pole in this collision. -/
def Holds (r : Ram) : Prop := onPole r = true ∧ window (sideInput r) = true

theorem flag_or {d u : Bool} (h : (d && u) = false) : d = true → u = false := by cases d <;> cases u <;> simp_all

/-- `one_climbs` at any height: `d` says whether the upper probes are run. -/
theorem one_climbs8 (T : UInt8 → UInt8) (d : Bool) {p : UInt8} (hp : p = probeOf (d && upperHit (T 3)) (T 4 != 0) (d && upperHit (T 5)) (T 6 != 0))
    (nz : (p != 0) = true) (c : climbable (T p) = true) (t : ∀ k, k = 4 ∨ k = 6 → Plain5 (T k)) :
    ∃ k, (d = true → upperHit (T 3) = false) ∧ (k = 4 ∨ (k = 6 ∧ T 4 = 0 ∧ (d = true → upperHit (T 5) = false))) ∧ (T k = 0x24 ∨ T k = 0x25) := by
  cases u3 : d && upperHit (T 3) <;> rw [u3] at hp
  · cases z4 : T 4 != 0 <;> rw [z4] at hp
    · cases u5 : d && upperHit (T 5) <;> rw [u5] at hp
      · cases z6 : T 6 != 0 <;> rw [z6] at hp
        · have hp : p = 0 := hp
          subst hp; exact absurd nz (by decide)
        · have hp : p = 6 := hp
          subst hp; exact ⟨6, flag_or u3, .inr ⟨rfl, by simpa using z4, flag_or u5⟩, climb_pole c (t 6 (.inr rfl))⟩
      · have hp : p = 5 := hp
        subst hp; rw [up_climb (Bool.and_eq_true_iff.1 u5).2] at c; exact absurd c (by decide)
    · have hp : p = 4 := hp
      subst hp; exact ⟨4, flag_or u3, .inl rfl, climb_pole c (t 4 (.inl rfl))⟩
  · have hp : p = 3 := hp
    subst hp; rw [up_climb (Bool.and_eq_true_iff.1 u3).2] at c; exact absurd c (by decide)

/-- Below height 8 no side probe is run. -/
theorem probe_top {s : Ram} (h : s 0xCE < 8) : sideHitProbe cart s = 0 := by
  have a : ¬ 0xE4 ≤ s 0xCE ∧ ¬ 0x20 ≤ s 0xCE := by generalize s 0xCE = v at h; bv_decide
  unfold sideHitProbe
  simp only [decide_eq_false a.1, decide_eq_false a.2, decide_eq_true h, Bool.cond_false, Bool.false_and, Bool.true_or, Bool.cond_true]

theorem found8 {r : Ram} (n : onPole r = true) (y2 : sideInput r 0xCE < 0xCF)
    (t : 8 ≤ sideInput r 0xCE → ∀ k, k = 4 ∨ k = 6 → Plain5 (sideTile cart (sideInput r) k)) : ∃ k, Branch8 (sideInput r) cart k := by
  unfold onPole at n
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at n
  obtain ⟨⟨_, nz⟩, c⟩ := n
  have y1 : 8 ≤ sideInput r 0xCE := by
    rcases u8_split (sideInput r 0xCE) 8 with h | h
    · rw [probe_top h] at nz; exact absurd nz (by decide)
    · exact h
  obtain ⟨k, k1, k2, k3⟩ := one_climbs8 (sideTile cart (sideInput r)) (decide (0x20 ≤ sideInput r 0xCE)) (probe_form y1 y2) nz c (t y1)
  refine ⟨k, ⟨y1, y2⟩, fun h => k1 (decide_eq_true h), ?_, k3⟩
  rcases k2 with e | ⟨e, z, u⟩
  · exact .inl e
  · exact .inr ⟨e, z, fun h => u (decide_eq_true h)⟩

/-- Head and feet touch nothing that leaves the path. -/
theorem feet_quiet {q : Ram} {y : UInt8} (head : headProbed cart q = true → headTile cart q y = 0 ∨ solidTile (headTile cart q y) = true ∧ Plain5 (headTile cart q y))
    (fl : Plain5 (footTileL cart q y)) (fr : Plain5 (footTileR cart q y)) :
    headCoin cart q y = false ∧ headHit cart q y = false ∧ footCoin cart q y = false ∧ footAxeAt cart q y = false ∧ pipeEntryAt cart q y = false ∧
      springLand cart q y = false := by
  have ft : Plain5 (footTile cart q y) := by
    unfold footTile; cases footTileL cart q y == 0
    · exact fl
    · exact fr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold headCoin; cases p : headProbed cart q
    · rfl
    · rcases head p with t | t
      · rw [t]; decide
      · rw [(plain_facts t.2).1]; rfl
  · unfold headHit headBlocked; cases p : headProbed cart q
    · simp
    · rcases head p with t | t
      · simp [t]
      · simp [t.1]
  · unfold footCoin; rw [(plain_facts fl).1, (plain_facts fr).1]; simp
  · unfold footAxeAt; rw [(plain_facts ft).2.2.1]; simp
  · unfold pipeEntryAt; rw [(plain_facts fr).2.2.2.1]; simp
  · unfold springLand; rw [(plain_facts ft).2.2.2.2.1, (plain_facts ft).2.2.2.2.2.1]; simp

theorem solid_or {t : UInt8} (h : t = 0 ∨ t = 0x25 ∨ t = 0x61) : t = 0 ∨ solidTile t = true ∧ Plain5 t := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨by decide, by simp [Plain5]⟩
  · exact .inr ⟨by decide, by simp [Plain5]⟩
theorem solid_bare {t : UInt8} (h : Bare t) : t = 0 ∨ solidTile t = true ∧ Plain5 t := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨by decide, by simp [Plain5]⟩
  · exact .inr ⟨by decide, by simp [Plain5]⟩

theorem on_imp {r : Ram} (n : onPole r = true) : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false := by
  unfold onPole at n; simp only [Bool.and_eq_true, Bool.not_eq_true'] at n; exact n.1.1

theorem Above.guard {r : Ram} (h : Above r) (n : onPole r = true) (w : window (sideInput r) = false) : ∃ k, GuardOff r k := by
  obtain ⟨_, go, a⟩ := h.air
  have b := h.beside
  have hi := high_add _ b.y
  obtain ⟨k, br⟩ := found8 n hi.2.2.2.2.1 fun l k e => by
    rcases e with rfl | rfl
    · exact bare_plain (b.tiles.2 l).1
    · exact bare_plain (b.tiles.2 l).2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := feet_quiet (fun p => solid_bare (a.headTile p)) (bare_plain a.feet.1) (bare_plain a.feet.2)
  exact ⟨k, go, h1, h2, h3, h4, h5, h6, on_imp n, w, br⟩

theorem Ready.go {r : Ram} (h : Ready r) : bgcGo r = true := by
  have en : bgcEnter r = true := by unfold bgcEnter; rw [h.live, h.engine]; decide
  unfold bgcGo; rw [en, h.screen, decide_eq_true (y_low _ h.y2)]; rfl

/-- The lower probes at the foot of the pole. -/
theorem Ready.lower {r : Ram} (h : Ready r) (imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false) :
    0xA0 ≤ sideInput r 0xCE ∧ sideInput r 0xCE ≤ 0xB4 ∧ ∀ k, k = 4 ∨ k = 6 → Plain5 (sideTile cart (sideInput r) k) := by
  obtain ⟨ft, sd⟩ := h.states
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem ft.box))
  obtain ⟨sb, s6, s8, y1, y2, eb⟩ := sd imp
  have x1 : 0x40 ≤ sideInput r 0x86 := by rw [s8]; exact h.x1
  have x2 : sideInput r 0x86 < 0x80 := by rw [s8]; exact h.x2
  have rd {k dx dy : UInt8} (e : bbXAdd cart (bbOffset cart (bgcY (bgcPre r)) + k) = dx ∧ bbYAdd cart (bbOffset cart (bgcY (bgcPre r)) + k) = dy)
      (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) : sideTile cart (sideInput r) k = tileAt (sideInput r 0x86) (sideInput r 0xCE) dx dy := by
    unfold sideTile; rw [eb]; exact read0 sb s6 x1 x2 y1 (y_low _ y2) e.1 e.2 hx hy
  have t4 := rd ad.2.2.2.2.1 (by decide) (by decide)
  have t6 := rd ad.2.2.2.2.2.2 (by decide) (by decide)
  refine ⟨y1, y2, fun k e => ?_⟩
  rcases e with rfl | rfl
  · rw [t4]; exact pole_plain _
  · rw [t6]; exact pole_plain _

theorem Ready.guard {r : Ram} (h : Ready r) (n : onPole r = true) (w : window (sideInput r) = false) : ∃ k, GuardOff r k := by
  obtain ⟨ft, _⟩ := h.states
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem ft.box))
  have bx := box_small _ ft.box
  obtain ⟨_, y2, t⟩ := h.lower (on_imp n)
  obtain ⟨k, br⟩ := found8 n (y_low _ y2) fun _ => t
  have fl : Plain5 (footTileL cart (bgcPre r) (bgcY (bgcPre r))) := by
    unfold footTileL; rw [ft.tile ad.2.1 (by decide) (by decide)]; exact pole_plain _
  have fr : Plain5 (footTileR cart (bgcPre r) (bgcY (bgcPre r))) := by
    unfold footTileR; rw [ft.tile ad.2.2.1 (by decide) (by decide)]; exact pole_plain _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := feet_quiet
    (fun _ => solid_or (head_tiles _ _ _ (ft.tile ad.1 (by decide) bx.1) ft.x1 ft.x2 ft.y1 ft.y2 bx.2.2.1)) fl fr
  exact ⟨k, h.go, h1, h2, h3, h4, h5, h6, on_imp n, w, br⟩

/-- What the run from `$B15A` leaves at `$B15D`. -/
def Back (s v : Plain) : Prop :=
  v.regs.pc = 0xB15D ∧ v.regs.s = 0xF7 ∧ (v.regs.p &&& 4 == 0) = false ∧ v.bad = false ∧ v.prg = s.prg ∧
    ∀ i, bgcOut i = false → v.ram i = collided s.ram i

/-- **The collision by the pole in routine 8 is `collided`**, unless he takes hold of the pole. -/
theorem collision_run (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false)
    (ok : s.bad = false) (h : Ready s.ram ∨ Above s.ram) (free : ¬ Holds s.ram) : Back s ((CPU.runTo 0xB15D 1210).run s).2 := by
  have sz : s.ram 0x754 ≤ 1 := h.elim (·.size) (·.size)
  cases n : onPole s.ram
  · obtain ⟨yes, same⟩ := h.elim (·.covered n) (·.covered n)
    obtain ⟨a, x, y, p, c, R, e, i, k⟩ := bgc_plain s code pc sp irq yes sz
    rw [e]
    exact ⟨rfl, rfl, i, ok, rfl, fun j hj => by rw [same]; exact k j hj⟩
  · have w : window (sideInput s.ram) = false := by simpa using fun w => free ⟨n, w⟩
    obtain ⟨k, g⟩ := h.elim (·.guard n w) (·.guard n w)
    obtain ⟨⟨b, pr, st, i⟩, q, m⟩ := plain_off s code pc sp irq ok g sz
    refine ⟨q, st, i, b, pr, fun j hj => ?_⟩
    rw [m j hj]; unfold collided; rw [ite_eq_left n]
    exact side_eq _ _ _ (off_outside j hj).2

/-- At height `$20` or lower on the screen, `Holds` is `Grabs`. -/
theorem Holds.grabs {r : Ram} (h : Holds r) (at_ : Ready r ∨ Above r) (y : 0x20 ≤ sideInput r 0xCE) : ∃ k, Grabs r k := by
  rcases at_ with a | a
  · obtain ⟨_, y2, t⟩ := a.lower (on_imp h.1)
    obtain ⟨k, _, g, _⟩ := held a.go h.1 y (y_low _ y2) t
    exact ⟨k, g h.2⟩
  · have b := a.beside
    obtain ⟨k, _, g, _⟩ := held a.air.2.1 h.1 y (high_add _ b.y).2.2.2.2.1 fun k e => by
      rcases e with rfl | rfl
      · exact bare_plain (b.tiles.2 (h8_of y)).1
      · exact bare_plain (b.tiles.2 (h8_of y)).2
    exact ⟨k, g h.2⟩

#print axioms collision_run
#print axioms Holds.grabs
end Smb.Level.Surface
