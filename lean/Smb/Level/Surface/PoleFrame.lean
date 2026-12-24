import Smb.Level.Surface.PoleWalks
import Smb.Level.Surface.PoleRun

/-!
# One collision of the ROM at the foot of the pole: a step of `Walks`, or he holds the pole at `$A4` or higher up

`walks` (what `collided` does to a path) and `collision_run` (the ROM's run from `$B15A` to `$B15D` ends in `collided`) joined: `walks_run`. The other case is
`Holds`: his sides find the pole at the middle 4 pixels of its column. His height there, `sideInput r $CE` (the one his sides are checked at), is at most `$A4`:
`Holds.high`. The run through the grab itself (`$DE45` on) is not in it.
-/
namespace Smb.Level.Surface
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play Smb.Abs
open Smb.Bound.Opening33 (X stopped readX)

/-- The two cases of the height, from the invariants of the path. -/
theorem Site.near {c : Foot} {r : Ram} {y : X} (inv : Round.Inv c ∧ Level c) (s : Site r) (mv : Round.Treads c y (placeR r) (airOf r)) :
    Ready r ∨ Above r := by
  rcases u8_split (r 0xCE) 0xA0 with h | h
  · exact .inr ⟨s.high, s.page, s.x1, s.x3, h, s.spring, s.size, s.crouch, s.dry, s.screen, s.live, s.engine⟩
  · have deep : r 0xCE ≤ 0xB4 := cat_b5 _ _ (inv.2.moved mv.moved).2.1
    have dn : 0xB0 ≤ r 0xCE → r 0x9F < 0x80 := fun k => by
      have := floor_down inv.1 inv.2 mv (by show 0xB000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.1]; exact k)
      rw [← (cat_lt (r 0x9F) (r 0x433)).2.2.2]; exact this
    exact .inl ⟨s.low, s.page, s.x1, s.x2, h, deep, dn, s.spring, s.size, s.crouch, s.dry, s.screen, s.live, s.engine⟩

theorem under_a5 {v : UInt8} (h : v < 0xA5) : v ≤ 0xA4 := by bv_decide
theorem under_a0 {v : UInt8} (h : v < 0xA0) : v ≤ 0xA4 := by bv_decide
theorem from_a5 {v : UInt8} (h : 0xA5 ≤ v) : 0x20 ≤ v := by bv_decide
theorem to_a7 {v : UInt8} (h : v ≤ 0xA7) : ¬ 0xA8 ≤ v := by bv_decide

theorem pixel {r : Ram} (page : r 0x6D = 0x0C) (h : r 0x86 = 0x56 ∨ r 0x86 = 0x57 ∨ r 0x86 = 0x68 ∨ r 0x86 = 0x69) :
    placeR r / 256 = 3158 ∨ placeR r / 256 = 3159 ∨ placeR r / 256 = 3176 ∨ placeR r / 256 = 3177 := by
  have f := (r 0x400).toNat_lt
  have p : (0x0C : UInt8).toNat = 12 := rfl
  unfold placeR
  rw [page, p]
  rcases h with h | h | h | h <;> rw [h]
  · rw [show (0x56 : UInt8).toNat = 86 from rfl]; omega
  · rw [show (0x57 : UInt8).toNat = 87 from rfl]; omega
  · rw [show (0x68 : UInt8).toNat = 104 from rfl]; omega
  · rw [show (0x69 : UInt8).toNat = 105 from rfl]; omega

/-- **Where he takes hold of the pole, his height is at most `$A4`.** -/
theorem Holds.high {c : Foot} {r : Ram} {y : X} (inv : Round.Inv c ∧ Level c) (s : Site r) (mv : Round.Treads c y (placeR r) (airOf r)) (h : Holds r) :
    sideInput r 0xCE ≤ 0xA4 := by
  rcases Site.near inv s mv with a | a
  · rcases u8_split (sideInput r 0xCE) 0xA5 with l | l
    · exact under_a5 l
    · obtain ⟨k, g⟩ := h.grabs (.inl a) (from_a5 l)
      obtain ⟨same, top, up, x⟩ := low_grab g s.low s.page s.x1 s.x2 s.spring s.size s.crouch l
      rw [same] at l
      refine (inv.1.no_grab mv (inv.2.moved mv.moved).1 ⟨⟨?_, ?_⟩, ?_, pixel s.page x⟩).elim
      · show 0xA500 ≤ cat _ _; rw [(cat_ge _ _).2.1]; exact l
      · rcases u16_split (airOf r).p 0xA800 with k | k
        · exact k
        · exact (to_a7 top (by rw [← (cat_ge (r 0xCE) (r 0x416)).2.2.1]; exact k)).elim
      · show 0x8000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.2]; exact up
  · exact under_a0 a.beside.y

/-- The abstract state reads no scratch cell. -/
theorem foot_same {a b : Ram} (h : ∀ i, bgcOut i = false → a i = b i) : footOf a = footOf b := by
  unfold footOf placeR airOf readX
  simp (disch := decide) only [h]

/-- **One collision of the ROM on a path.** From `$B15A` the run comes back to `$B15D` and is a step of `Walks`, or he holds the pole, at height `$A4` or higher up. -/
theorem walks_run {c : Foot} {y : X} (inv : Round.Inv c ∧ Level c) (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7)
    (irq : (s.regs.p &&& 4 == 0) = false) (ok : s.bad = false) (site : Site s.ram) (hx : readX s.ram = stopped y y.v)
    (mv : Round.Treads c y (placeR s.ram) (airOf s.ram)) :
    let v := ((CPU.runTo 0xB15D 1210).run s).2
    (Back s v ∧ Round.Walks c (footOf v.ram)) ∨ (Holds s.ram ∧ sideInput s.ram 0xCE ≤ 0xA4) := by
  intro v
  by_cases h : Holds s.ram
  · exact .inr ⟨h, h.high inv site mv⟩
  · have b : Back s v := collision_run s code pc sp irq ok (site.near inv mv) h
    exact .inl ⟨b, by rw [foot_same b.2.2.2.2.2]; exact walks inv site hx mv⟩

/-- The same after any number of steps from the start of the paths. -/
theorem walks_run_round {w : Nat → Foot} (start : Round.Comes (w 0)) {n : Nat} (path : ∀ i, i < n → Round.Walks (w i) (w (i + 1))) {y : X}
    (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7)
    (irq : (s.regs.p &&& 4 == 0) = false) (ok : s.bad = false) (site : Site s.ram) (hx : readX s.ram = stopped y y.v)
    (mv : Round.Treads (w n) y (placeR s.ram) (airOf s.ram)) :
    let v := ((CPU.runTo 0xB15D 1210).run s).2
    (Back s v ∧ Round.Walks (w n) (footOf v.ram)) ∨ (Holds s.ram ∧ sideInput s.ram 0xCE ≤ 0xA4) := by
  have all : ∀ i, i ≤ n → Round.Inv (w i) ∧ Level (w i) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨start.inv, start.comes.level⟩
    | succ i ih => intro h; exact Round.next (ih (by omega)) (path i (by omega))
  exact walks_run (all n (Nat.le_refl n)) s code pc sp irq ok site hx mv

#print axioms walks_run
#print axioms walks_run_round
end Smb.Level.Surface
