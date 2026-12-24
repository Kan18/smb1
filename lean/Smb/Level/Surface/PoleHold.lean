import Smb.Level.Surface.PoleFrame
import Smb.Sim.SideClimbGrab

/-!
# The collision in which he takes hold of the pole

`hold_run`: for `Holds r` (his sides find the pole at the middle 4 pixels of its column) the ROM comes from `$B15A` back to `$B15D` with `Held`: a closed form of
every cell outside `bgcOut`, and what it says of his routine, height, speeds, facing and place, the saved height, the score, the music and the cells left alone.
`Held.place`: with the pole in column 198 only (`Straight`) he is put at pixel 3161 looking right or, less than 16 pixels from the screen's left edge, at 3175
looking left. `frame_run`: every collision on a path is a step of `Walks`, or behind it he is on the pole at height `$A4` or higher up.

The ROM always sets `$0E` to 4 here (`$DE73`). It does not touch `$9F`: his vertical speed is the one behind the check of his head and feet.
-/
namespace Smb.Level.Surface
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play Smb.Abs
open Smb.Bound.Opening33 (X stopped readX)
open Smb.Sim.SideClimb.Grab
set_option maxRecDepth 12000

theorem Above.quiet {r : Ram} (h : Above r) : headCoin cart (bgcPre r) (bgcY (bgcPre r)) = false ∧ headHit cart (bgcPre r) (bgcY (bgcPre r)) = false ∧
    footCoin cart (bgcPre r) (bgcY (bgcPre r)) = false ∧ footAxeAt cart (bgcPre r) (bgcY (bgcPre r)) = false ∧
    pipeEntryAt cart (bgcPre r) (bgcY (bgcPre r)) = false ∧ springLand cart (bgcPre r) (bgcY (bgcPre r)) = false := by
  have a := h.air.2.2
  exact feet_quiet (fun p => solid_bare (a.headTile p)) (bare_plain a.feet.1) (bare_plain a.feet.2)

theorem Ready.quiet {r : Ram} (h : Ready r) : headCoin cart (bgcPre r) (bgcY (bgcPre r)) = false ∧ headHit cart (bgcPre r) (bgcY (bgcPre r)) = false ∧
    footCoin cart (bgcPre r) (bgcY (bgcPre r)) = false ∧ footAxeAt cart (bgcPre r) (bgcY (bgcPre r)) = false ∧
    pipeEntryAt cart (bgcPre r) (bgcY (bgcPre r)) = false ∧ springLand cart (bgcPre r) (bgcY (bgcPre r)) = false := by
  obtain ⟨ft, _⟩ := h.states
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem ft.box))
  have bx := box_small _ ft.box
  refine feet_quiet (fun _ => solid_or (head_tiles _ _ _ (ft.tile ad.1 (by decide) bx.1) ft.x1 ft.x2 ft.y1 ft.y2 bx.2.2.1)) ?_ ?_
  · unfold footTileL; rw [ft.tile ad.2.1 (by decide) (by decide)]; exact pole_plain _
  · unfold footTileR; rw [ft.tile ad.2.2.1 (by decide) (by decide)]; exact pole_plain _

theorem window_le {v : UInt8} (h : (6 ≤ (v &&& 15) && (v &&& 15) < 10 : Bool) = true) : 6 ≤ v &&& 15 ∧ v &&& 15 ≤ 9 := by
  bv_decide

/-- The probe the side check ends at is a lower one, above the ground. -/
theorem Holds.probe {r : Ram} (h : Holds r) (at_ : Ready r ∨ Above r) : 8 ≤ sideInput r 0xCE ∧
    (sideHitProbe cart (sideInput r) = 4 ∨ sideHitProbe cart (sideInput r) = 6) ∧
    (sideTile cart (sideInput r) (sideHitProbe cart (sideInput r)) = 0x24 ∨ sideTile cart (sideInput r) (sideHitProbe cart (sideInput r)) = 0x25) := by
  have n := h.1
  unfold onPole at n
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at n
  obtain ⟨⟨_, nz⟩, c⟩ := n
  have y1 : 8 ≤ sideInput r 0xCE := by
    rcases u8_split (sideInput r 0xCE) 8 with h | h
    · rw [probe_top h] at nz; exact absurd nz (by decide)
    · exact h
  have t : (sideInput r 0xCE < 0xCF) ∧ ∀ k, k = 4 ∨ k = 6 → Plain5 (sideTile cart (sideInput r) k) := by
    rcases at_ with a | a
    · obtain ⟨_, y2, t⟩ := a.lower (on_imp h.1); exact ⟨y_low _ y2, t⟩
    · refine ⟨(high_add _ a.beside.y).2.2.2.2.1, fun k e => ?_⟩
      rcases e with rfl | rfl
      · exact bare_plain (a.beside.tiles.2 y1).1
      · exact bare_plain (a.beside.tiles.2 y1).2
  have hp := probe_form y1 t.1
  have hk : sideHitProbe cart (sideInput r) = 4 ∨ sideHitProbe cart (sideInput r) = 6 := by
    generalize sideHitProbe cart (sideInput r) = p at nz c hp
    cases u3 : decide (0x20 ≤ sideInput r 0xCE) && upperHit (sideTile cart (sideInput r) 3) <;> rw [u3] at hp
    · cases z4 : sideTile cart (sideInput r) 4 != 0 <;> rw [z4] at hp
      · cases u5 : decide (0x20 ≤ sideInput r 0xCE) && upperHit (sideTile cart (sideInput r) 5) <;> rw [u5] at hp
        · cases z6 : sideTile cart (sideInput r) 6 != 0 <;> rw [z6] at hp
          · have hp : p = 0 := hp
            subst hp; exact absurd nz (by decide)
          · exact .inr hp
        · have hp : p = 5 := hp
          subst hp; rw [up_climb (Bool.and_eq_true_iff.1 u5).2] at c; exact absurd c (by decide)
      · exact .inl hp
    · have hp : p = 3 := hp
      subst hp; rw [up_climb (Bool.and_eq_true_iff.1 u3).2] at c; exact absurd c (by decide)
  exact ⟨y1, hk, climb_pole c (t.2 _ hk)⟩

theorem side_x {r : Ram} (imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false) : sideInput r 0x86 = r 0x86 ∧ sideInput r 0x6D = r 0x6D :=
  ⟨(side_eq _ _ _ place_eb.2).trans ((foot_place _ _ imp _ (.inr rfl)).trans (bgcPre_other r (by decide) (by decide))),
    (side_eq _ _ _ place_eb.1).trans ((foot_place _ _ imp _ (.inl rfl)).trans (bgcPre_other r (by decide) (by decide)))⟩

/-- **`Holds` is a fresh grab** by the lower probe the side check ends at. -/
theorem Holds.guard {r : Ram} (h : Holds r) (at_ : Ready r ∨ Above r) : GuardOn r (sideHitProbe cart (sideInput r)) := by
  obtain ⟨y1, k, t⟩ := h.probe at_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := at_.elim (·.quiet) (·.quiet)
  have go : bgcGo r = true := at_.elim (·.go) (·.air.2.1)
  have en : r 14 = 8 := at_.elim (·.engine) (·.engine)
  have y2 : sideInput r 0xCE < 0xCF := at_.elim (fun a => y_low _ (a.lower (on_imp h.1)).2.1) fun a => (high_add _ a.beside.y).2.2.2.2.1
  have e14 : sideInput r 14 = 8 := (side_eq _ _ _ (by decide)).trans ((footApply_other _ _ (by decide)).trans ((bgcPre_other r (by decide) (by decide)).trans en))
  have hp := probe_form y1 y2
  refine ⟨go, h1, h2, h3, h4, h5, h6, on_imp h.1, e14, h.2, ⟨y1, y2⟩, fun l => ?_, ?_, t⟩
  · rw [decide_eq_true l, Bool.true_and] at hp
    cases u : upperHit (sideTile cart (sideInput r) 3)
    · rfl
    · rw [u] at hp
      have hp : sideHitProbe cart (sideInput r) = 3 := hp
      rcases k with e | e <;> (rw [e] at hp; exact absurd hp (by decide))
  · rcases k with e | e
    · exact .inl e
    · refine .inr ⟨e, ?_⟩
      rw [e] at hp
      cases u3 : decide (0x20 ≤ sideInput r 0xCE) && upperHit (sideTile cart (sideInput r) 3) <;> rw [u3] at hp
      · cases z4 : sideTile cart (sideInput r) 4 != 0 <;> rw [z4] at hp
        · refine ⟨by simpa using z4, fun l => ?_⟩
          rw [decide_eq_true l, Bool.true_and] at hp
          cases u : upperHit (sideTile cart (sideInput r) 5)
          · rfl
          · rw [u] at hp; exact absurd (show (6 : UInt8) = 5 from hp) (by decide)
        · exact absurd (show (6 : UInt8) = 4 from hp) (by decide)
      · exact absurd (show (6 : UInt8) = 3 from hp) (by decide)

def selectedCol (r : Ram) : UInt8 := column cart (sideInput r) (sideHitProbe cart (sideInput r))
/-- Where he looks: left only less than 16 pixels from the screen's left edge. -/
def faceOf (r : Ram) : UInt8 := bif r 0x86 - r 0x71C < 16 then 2 else 1

/-- The cells a grab may change: its own, and those of the check of head and feet. -/
def touched (i : UInt16) : Bool :=
  [0x0E, 0x0F, 0x10, 0x11, 0x12, 0x13, 0x33, 0xFC, 0x10F, 0x705, 0x70F, 0x713, 0x723].contains i || bgcW.contains i

theorem touched_not {i : UInt16} (h : touched i = false) (o : bgcOut i = false) :
    touched i = false ∧ (i == 0xEB) = false ∧ bgcW.contains i = false ∧ i ≠ 0x1D ∧ i ≠ 0x490 := by
  refine ⟨h, ?_, ?_, ?_, ?_⟩ <;>
    (revert h o; simp only [touched, bgcOut, bgcW, List.contains_cons, List.contains_nil]; bv_decide)

theorem grabbed_other (col : UInt8) (q : Ram) {i : UInt16} (h : touched i = false) : grabbedOf col q i = q i := by
  have n : (i == 0x1D) = false ∧ (i == 0x57) = false ∧ (i == 0x705) = false ∧ (i == 0x33) = false ∧ (i == 0x86) = false ∧ (i == 0x6D) = false ∧
      (i == 14) = false ∧ (i == 0x10F) = false ∧ (i == 0x70F) = false ∧ (i == 0x713) = false ∧ (i == 0xFC) = false ∧ (i == 0x723) = false ∧
      (i == 15) = false ∧ (i == 16) = false ∧ (i == 17) = false ∧ (i == 18) = false ∧ (i == 19) = false := by
    revert h; simp only [touched, bgcW, List.contains_cons, List.contains_nil]; bv_decide
  obtain ⟨a, b, c, d, e, f, g, h, j, k, l, m, n, o, p, q, r⟩ := n
  simp only [grabbedOf, snap, award, swept, cleared, arm, a, b, c, d, e, f, g, h, j, k, l, m, n, o, p, q, r, Bool.false_and, Bool.or_self, Bool.cond_false]

theorem grabbed_shape (col : UInt8) (q : Ram) : grabbedOf col q 0x33 = (bif q 0x86 - q 0x71C < 16 then 2 else 1) ∧
    grabbedOf col q 0x86 = (col <<< 4) + (bif (bif q 0x86 - q 0x71C < 16 then 2 else 1 : UInt8) == 1 then 0xF9 else 7) ∧
    (col ≠ 0 → grabbedOf col q 0x6D = q 0x6D) := by
  refine ⟨rfl, rfl, fun n => ?_⟩
  have z : (col == 0) = false := by simpa using n
  have e : grabbedOf col q 0x6D = bif (col == 0) then award (swept (arm q)) 0x71B + (bif (bif q 0x86 - q 0x71C < 16 then 2 else 1 : UInt8) == 1 then 0xFF else 0) else q 0x6D := rfl
  rw [e, z]; rfl

/-- The closed form at the cells of the grab. -/
theorem grabbed_cells (col : UInt8) (q : Ram) : grabbedOf col q 0x0E = 4 ∧ grabbedOf col q 0x1D = 3 ∧ grabbedOf col q 0x57 = 0 ∧ grabbedOf col q 0x705 = 0 ∧
    grabbedOf col q 0xCE = q 0xCE ∧ grabbedOf col q 0x9F = q 0x9F ∧ grabbedOf col q 0x70F = q 0xCE ∧ grabbedOf col q 0x10F = tier (q 0xCE) ∧
    grabbedOf col q 0x723 = q 0x723 + 1 ∧ grabbedOf col q 0xFC = 0x80 ∧ grabbedOf col q 0x713 = 0x40 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the run from `$B15A` leaves at `$B15D` when he takes hold. `cells` is the closed form of every cell outside `bgcOut`; the rest reads it off. -/
structure Held (s v : Plain) : Prop where
  pc : v.regs.pc = 0xB15D
  sp : v.regs.s = 0xF7
  irq : (v.regs.p &&& 4 == 0) = false
  ok : v.bad = false
  prg : v.prg = s.prg
  cells : ∀ i, bgcOut i = false → v.ram i = grabbedOf (selectedCol s.ram) (sideInput s.ram) i
  routine : v.ram 0x0E = 4
  state : v.ram 0x1D = 3
  stop : v.ram 0x57 = 0 ∧ v.ram 0x705 = 0
  height : v.ram 0xCE = sideInput s.ram 0xCE
  vertical : v.ram 0x9F = sideInput s.ram 0x9F
  facing : v.ram 0x33 = faceOf s.ram
  x : v.ram 0x86 = (selectedCol s.ram <<< 4) + (bif faceOf s.ram == 1 then 0xF9 else 7)
  page : selectedCol s.ram ≠ 0 → v.ram 0x6D = s.ram 0x6D
  saved : v.ram 0x70F = sideInput s.ram 0xCE
  score : v.ram 0x10F = tier (sideInput s.ram 0xCE)
  lock : v.ram 0x723 = s.ram 0x723 + 1
  music : v.ram 0xFC = 0x80 ∧ v.ram 0x713 = 0x40
  kept : ∀ i, bgcOut i = false → touched i = false → v.ram i = s.ram i

/-- **The collision in which he takes hold of the pole.** -/
theorem hold_run (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false)
    (ok : s.bad = false) (at_ : Ready s.ram ∨ Above s.ram) (h : Holds s.ram) : Held s ((CPU.runTo 0xB15D 1210).run s).2 := by
  have sz : s.ram 0x754 ≤ 1 := at_.elim (·.size) (·.size)
  obtain ⟨⟨b, pr, st, i⟩, q, m⟩ := plain_grab s code pc sp irq ok (h.guard at_) sz
  have m : ∀ i, bgcOut i = false → ((CPU.runTo 0xB15D 1210).run s).2.ram i = grabbedOf (selectedCol s.ram) (sideInput s.ram) i := m
  obtain ⟨x8, x6⟩ := side_x (on_imp h.1)
  have o {i : UInt16} (a : (i == 0xEB) = false) (b : bgcW.contains i = false) (c : i ≠ 0x1D) (d : i ≠ 0x490) : sideInput s.ram i = s.ram i :=
    (side_eq _ _ _ a).trans ((footApply_other _ _ b).trans (bgcPre_other _ c d))
  have sh := grabbed_shape (selectedCol s.ram) (sideInput s.ram)
  rw [x8, x6, o (i := 0x71C) (by decide) (by decide) (by decide) (by decide)] at sh
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := grabbed_cells (selectedCol s.ram) (sideInput s.ram)
  rw [o (i := 0x723) (by decide) (by decide) (by decide) (by decide)] at c9
  exact { pc := q, sp := st, irq := i, ok := b, prg := pr, cells := m, routine := (m _ (by decide)).trans c1, state := (m _ (by decide)).trans c2,
          stop := ⟨(m _ (by decide)).trans c3, (m _ (by decide)).trans c4⟩, height := (m _ (by decide)).trans c5, vertical := (m _ (by decide)).trans c6,
          facing := (m _ (by decide)).trans sh.1, x := (m _ (by decide)).trans sh.2.1, page := fun n => (m _ (by decide)).trans (sh.2.2 n),
          saved := (m _ (by decide)).trans c7, score := (m _ (by decide)).trans c8, lock := (m _ (by decide)).trans c9,
          music := ⟨(m _ (by decide)).trans c10, (m _ (by decide)).trans c11⟩,
          kept := fun i a t => by
            obtain ⟨t1, t2, t3, t4, t5⟩ := touched_not t a
            rw [m i a, grabbed_other _ _ t1]; exact o t2 t3 t4 t5 }

/-! ## The place -/

/-- Nothing in rows 0 to 9 of columns 196 to 199 but in the pole's column. -/
def Straight (r : Ram) : Prop := ∀ a, shaft a = true → a &&& 0xF ≠ 6 → r a = 0

theorem lo_nibble (x y dx dy : UInt8) (x1 : 0x40 ≤ x) (x2 : x < 0x80) (hx : dx ≤ 0x0D) (h : cellAt x y dx dy &&& 0xF = 6) :
    (((((0x0C : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 ||| ((dx + x) >>> 4)) &&& 0x0F) +
      (bif ((((0x0C : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 ||| ((dx + x) >>> 4)) >>> 4 == 0 then 0x00 else 0xD0) = 6 := by
  unfold cellAt at h; bv_decide

theorem column_six {q : Ram} (p : q 0x6D = 0x0C) (x1 : 0x40 ≤ q 0x86) (x2 : q 0x86 < 0x80) {k : UInt8} (hx : bbXAdd cart k ≤ 0x0D)
    (h : cellAt (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k) &&& 0xF = 6) : bbLo cart q 0 k = 6 := by
  have ex : bbXPos q 0 = q 0x86 := by unfold bbXPos; exact congrArg q (by decide)
  have ep : bbPage q 0 = q 0x6D := by unfold bbPage; exact congrArg q (by decide)
  unfold bbLo bbColumn bbXSum
  simp only [ex, ep, p]
  exact lo_nibble _ _ _ _ x1 x2 hx h

theorem map_six {a : UInt16} (h : poleMap a = 0x24 ∨ poleMap a = 0x25) : a &&& 0xF = 6 := by
  unfold poleMap at h; bv_decide

theorem over_20 {y : UInt8} (h : 8 ≤ y) (k : y < 0xA0) : 0x20 ≤ y + 0x18 := by bv_decide

theorem Holds.column {r : Ram} (h : Holds r) (at_ : Ready r ∨ (Above r ∧ Straight r)) : selectedCol r = 6 := by
  have at' : Ready r ∨ Above r := at_.imp id (·.1)
  obtain ⟨y1, k, t⟩ := h.probe at'
  have pg : r 0x6D = 0x0C := at'.elim (·.page) (·.page)
  have x1 : 0x40 ≤ r 0x86 := at'.elim (·.x1) (·.x1)
  have x2 : r 0x86 < 0x80 := at'.elim (·.x2) (·.x2)
  obtain ⟨s8, s6⟩ := side_x (on_imp h.1)
  rw [← s8] at x1 x2
  rw [← s6] at pg
  have box : bgcY (bgcPre r) = 0 ∨ bgcY (bgcPre r) = 2 := at'.elim (·.states.1.box) (·.air.2.2.box2)
  have eb : sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r)) := sideRam_EB _ _
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem box))
  show bbLo cart (sideInput r) 0 (sideInput r 0xEB + sideHitProbe cart (sideInput r)) = 6
  have dd : bbXAdd cart (sideInput r 0xEB + sideHitProbe cart (sideInput r)) ≤ 0x0D ∧ bbYAdd cart (sideInput r 0xEB + sideHitProbe cart (sideInput r)) = 0x18 := by
    rw [eb]
    rcases k with e | e <;> rw [e]
    · rw [ad.2.2.2.2.1.1, ad.2.2.2.2.1.2]; decide
    · rw [ad.2.2.2.2.2.2.1, ad.2.2.2.2.2.2.2]; decide
  refine column_six pg x1 x2 dd.1 ?_
  unfold sideTile at t
  rw [tile_cell pg] at t
  rcases at_ with a | ⟨a, st⟩
  · obtain ⟨sb, _, _, ya, yb, _⟩ := a.states.2 (on_imp h.1)
    rw [sb _ (cell_in0 _ _ _ _ x1 x2 ya (y_low _ yb) dd.1 (by rw [dd.2]; decide))] at t
    exact map_six t
  · have cs := cell_shaft (sideInput r 0x86) (sideInput r 0xCE) (bbXAdd cart (sideInput r 0xEB + sideHitProbe cart (sideInput r)))
      (bbYAdd cart (sideInput r 0xEB + sideHitProbe cart (sideInput r))) x1 (by rw [s8]; exact a.x3) a.beside.y dd.1 (by rw [dd.2]; decide) (by rw [dd.2]; exact over_20 y1 a.beside.y)
    refine Decidable.byContradiction fun no => ?_
    obtain ⟨o1, o2, o3, o4⟩ := shaft_out _ cs
    have same := (side_eq (bgcPre r) (bgcY (bgcPre r)) _ o2).trans ((footApply_other _ _ o1).trans (bgcPre_other r o3 o4))
    have z := same.trans (st _ cs no)
    change sideInput r _ = 0 at z
    rw [z] at t
    exact absurd t (by decide)

/-- **Where the ROM puts him.** -/
theorem Held.place {s v : Plain} (d : Held s v) (at_ : Ready s.ram ∨ (Above s.ram ∧ Straight s.ram)) (h : Holds s.ram) :
    v.ram 0x6D = 0x0C ∧ ((v.ram 0x33 = 1 ∧ v.ram 0x86 = 0x59) ∨ (v.ram 0x33 = 2 ∧ v.ram 0x86 = 0x67)) := by
  have c := h.column at_
  have pg : s.ram 0x6D = 0x0C := at_.elim (·.page) (·.1.page)
  refine ⟨(d.page (by rw [c]; decide)).trans pg, ?_⟩
  have f := d.facing
  have x := d.x
  rw [c] at x
  unfold faceOf at f x
  cases w : (s.ram 0x86 - s.ram 0x71C < 16 : Bool) <;> rw [w] at f x
  · exact .inl ⟨f, x⟩
  · exact .inr ⟨f, x⟩

/-! ## On a path -/

/-- **One collision of the ROM on a path**: a step of `Walks`, or behind it he is on the pole (`$0E` = 4, `$1D` = 3) at height `$A4` or higher up. -/
theorem frame_run {c : Foot} {y : X} (inv : Round.Inv c ∧ Level c) (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7)
    (irq : (s.regs.p &&& 4 == 0) = false) (ok : s.bad = false) (site : Site s.ram) (hx : readX s.ram = stopped y y.v)
    (mv : Round.Treads c y (placeR s.ram) (airOf s.ram)) :
    let v := ((CPU.runTo 0xB15D 1210).run s).2
    (Back s v ∧ Round.Walks c (footOf v.ram)) ∨ (Held s v ∧ v.ram 0x0E = 4 ∧ v.ram 0x1D = 3 ∧ v.ram 0xCE ≤ 0xA4) := by
  intro v
  rcases walks_run inv s code pc sp irq ok site hx mv with a | ⟨h, top⟩
  · exact .inl a
  · have d : Held s v := hold_run s code pc sp irq ok (site.near inv mv) h
    exact .inr ⟨d, d.routine, d.state, by rw [d.height]; exact top⟩

#print axioms hold_run
#print axioms Held.place
#print axioms frame_run
end Smb.Level.Surface
