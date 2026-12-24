import Smb.Level.Surface.MastHold

/-!
# Where he hangs on a flagpole in column `P`

`At P r`: the state `r` by a pole in column `P`, as `PoleHold` asks for it by the one in column 198: moved there (`shift P`), it is `Ready` or `Above`. `hold_at`, `place_at`, `from_at`: `hold_run`, `Held.place` and `Holds.from56` for any `P`.
Pixels are 16-bit (`Push.px`), so no page occurs. `place_at` is for `P % 16 ≠ 0`; in the first column of a page the ROM leaves his page as it is (or takes it from the screen's right edge, for a multiple of 32), and he may be put
256 pixels away: `place_raw` says what it does there.
-/
namespace Smb.Level.Surface.Mast
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Surface Smb.Level.Play Smb.Abs
set_option maxRecDepth 12000

variable {d : UInt16} {q r : Ram} {i : UInt16} {P : Nat}

/-- From column `P` to column 198. -/
def shift (P : Nat) : UInt16 := 0xC60 - (16 * P).toUInt16
theorem shift_whole (P : Nat) : shift P &&& (0xF : UInt16) = 0 := by
  have : (16 * P).toUInt16 = 16 * P.toUInt16 := by
    apply UInt16.toNat.inj; simp [UInt16.toNat_mul]
  unfold shift; rw [this]; generalize P.toUInt16 = v; bv_decide

/-- By the pole in column `P`: what `PoleHold` asks for, of the moved state. -/
def At (P : Nat) (r : Ram) : Prop := Ready (slide (shift P) r) ∨ (Above (slide (shift P) r) ∧ Straight (slide (shift P) r))
theorem At.near (h : At P r) : Ready (slide (shift P) r) ∨ Above (slide (shift P) r) := h.imp id (·.1)

/-! ## Not moved -/

theorem slide_zero (r : Ram) : slide 0 r = r := by
  funext i
  have h (a b : UInt8) : hi (word a b + 0) = a ∧ lo (word a b + 0) = b := by unfold hi lo word; constructor <;> bv_decide
  by_cases b : inside i = true
  · have e : back 0 i = i := by revert b; unfold inside back cellIn colOf rowIn; bv_decide
    rw [slide_in b, e]
  by_cases s : stays i = true
  · exact slide_stays s
  have s : stays i = false := by simpa using s
  unfold stays at s
  simp only [Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at s
  rcases s with ((((((s | s) | s) | s) | s) | s) | s)
  · subst s; rw [slide_page]; exact (h _ _).1
  · subst s; rw [slide_x]; exact (h _ _).2
  · subst s; rw [slide_1a]; exact (h _ _).1
  · subst s; rw [slide_left]; exact (h _ _).2
  · subst s; rw [slide_1b]; exact (h _ _).1
  · subst s; rw [slide_1d]; exact (h _ _).2
  · exact absurd s b
theorem at_one : At 198 r ↔ (Ready r ∨ (Above r ∧ Straight r)) := by
  unfold At; rw [show shift 198 = 0 by decide, slide_zero]

/-! ## The column that is found -/

/-- `$06`: the low byte of the column's first cell. -/
theorem low_of (k : UInt8) : ((0x05 : UInt16) <<< 8 ||| (bbLo cart q 0 k).toUInt16) = cellIn (probeCol (q 0x6D) (q 0x86) (bbXAdd cart k)) 0 := by
  have ex : bbXPos q 0 = q 0x86 := by unfold bbXPos; exact congrArg q (by decide)
  have ep : bbPage q 0 = q 0x6D := by unfold bbPage; exact congrArg q (by decide)
  rw [← low_form, ← ex, ← ep]; rfl

theorem six_of (l : UInt8) (c : UInt16) (hc : c < 32) (h : ((0x05 : UInt16) <<< 8 ||| l.toUInt16) = cellIn c 0) : (l = 6 → c = 6) ∧ l <<< 4 = (c <<< (4 : UInt16)).toUInt8 ∧ (l = 0 ↔ c = 0) := by
  unfold cellIn at h; refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem col_back (d : UInt16) (c : UInt16) (hc : c < 32) (w : d &&& (0xF : UInt16) = 0) (h : (6 - (d >>> (4 : UInt16))) &&& (0x1F : UInt16) = c) :
    (c <<< (4 : UInt16)).toUInt8 = lo (0xC60 - d) ∧ (c = 0 ↔ (0xC60 - d) &&& (0x1FF : UInt16) = 0) := by
  unfold lo; constructor <;> bv_decide

/-- **The column that the side check finds** is the pole's: 16 times its number is the low byte of the pole's pixel. -/
theorem col_any (w : d &&& (0xF : UInt16) = 0) (at_ : Ready (slide d r) ∨ (Above (slide d r) ∧ Straight (slide d r))) (h : Holds r) :
    selectedCol r <<< 4 = lo (0xC60 - d) ∧ (selectedCol r = 0 ↔ (0xC60 - d) &&& (0x1FF : UInt16) = 0) := by
  have f : Fair r := (fair_of (at_.imp id (·.1))).slide
  have c := Holds.column ((holds_slide w f).2 h) at_
  have s := side_slide w f
  have p := probe_slide w f
  unfold selectedCol Smb.Sim.SideClimb.column at c ⊢
  rw [s, p.1, slide_stays (i := 0xEB) (by decide)] at c
  generalize sideInput r 0xEB + sideHitProbe cart (sideInput r) = k at c ⊢
  have a := low_of (q := slide d (sideInput r)) k
  have b := low_of (q := sideInput r) k
  have c6 := (six_of _ _ (col_lt _ _ _) a).1 c
  rw [slide_page, slide_x] at c6
  have e := col_slide d (sideInput r 0x6D) (sideInput r 0x86) (bbXAdd cart k) w
  rw [c6] at e
  have z := six_of _ _ (col_lt _ _ _) b
  have y := col_back d _ (col_lt _ _ _) w e
  exact ⟨z.2.1.trans y.1, z.2.2.trans y.2⟩

/-! ## The place -/

theorem px_word (r : Ram) : Push.px r = (word (r 0x6D) (r 0x86)).toNat := by
  have := (r 0x6D).toNat_lt; have := (r 0x86).toNat_lt
  have e : word (r 0x6D) (r 0x86) = (r 0x6D).toUInt16 * 256 + (r 0x86).toUInt16 := by unfold word; bv_decide
  rw [e]; unfold Push.px
  simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt16.toNat_ofNat]; omega

/-- **What the ROM does**, whatever `P` is. -/
theorem place_raw {s v : Plain} (h : Held s v) (at_ : At P s.ram) (g : Holds s.ram) :
    v.ram 0x86 = lo (0xC60 - shift P) + (bif faceOf s.ram == 1 then 0xF9 else 7) ∧ ((0xC60 - shift P) &&& (0x1FF : UInt16) ≠ 0 → v.ram 0x6D = s.ram 0x6D) := by
  obtain ⟨a, b⟩ := col_any (shift_whole P) at_ g
  exact ⟨by rw [h.x, a], fun n => h.page fun z => n (b.1 z)⟩

/-- His pixel in front of the collision. -/
theorem span (x : UInt8) (x1 : 0x56 ≤ x) (x2 : x < 0x80) (n : (6 ≤ (x &&& 15) && (x &&& 15) < 10 : Bool) = true) (c : probeCol 0x0C x 2 = 6 ∨ probeCol 0x0C x 0x0D = 6) : x ≤ 0x69 := by
  unfold probeCol word at c; bv_decide
theorem holds_span (at_ : Ready r ∨ (Above r ∧ Straight r)) (h : Holds r) : 0x56 ≤ r 0x86 ∧ r 0x86 ≤ 0x69 := by
  have at' := at_.imp id (·.1)
  have lo_ := h.from56 at_
  have hi_ : r 0x86 < 0x80 := at'.elim (·.x2) (·.x2)
  have pg : r 0x6D = 0x0C := at'.elim (·.page) (·.page)
  obtain ⟨_, k, _⟩ := h.probe at'
  obtain ⟨x8, x6⟩ := side_x (on_imp h.1)
  have n := h.2
  unfold window at n
  rw [x8] at n
  have c := h.column at_
  unfold selectedCol Smb.Sim.SideClimb.column at c
  have six := (six_of _ _ (col_lt _ _ _) (low_of (q := sideInput r) _)).1 c
  have eb : sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r)) := sideRam_EB _ _
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem (fair_of at').posed.two))
  rw [x8, x6, pg, eb] at six
  refine ⟨lo_, span _ lo_ hi_ n ?_⟩
  rcases k with e | e <;> rw [e] at six
  · rw [ad.2.2.2.2.1.1] at six; exact .inl six
  · rw [ad.2.2.2.2.2.2.1] at six; exact .inr six

theorem page_of (g x : UInt8) (d : UInt16) (w : d &&& (0xF : UInt16) = 0) (p : hi (word g x + d) = 0x0C) (x1 : 0x56 ≤ lo (word g x + d)) (x2 : lo (word g x + d) ≤ 0x69)
    (n : (0xC60 - d) &&& (0xFF : UInt16) ≠ 0) : g = hi (0xC60 - d) ∧ 0xC60 - d - 10 ≤ word g x ∧ word g x ≤ 0xC60 - d + 9 := by
  have e : word g x = word (hi (word g x + d)) (lo (word g x + d)) - d := by rw [word_split]; generalize word g x = a; bv_decide
  rw [p] at e
  generalize lo (word g x + d) = l at e x1 x2
  have a : hi (word g x) = g := by unfold hi word; bv_decide
  rw [← a, e]; unfold word hi at *; refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem pole_px (lt : 16 * P < 65536) : 0xC60 - shift P = (16 * P).toUInt16 ∧ (0xC60 - shift P).toNat = 16 * P := by
  have e : 0xC60 - shift P = (16 * P).toUInt16 := by unfold shift; generalize (16 * P).toUInt16 = v; bv_decide
  refine ⟨e, by rw [e]; show (16 * P) % 65536 = _; exact Nat.mod_eq_of_lt lt⟩

/-- He is by the pole in front of it: from 10 pixels left of the pole's column to 9 right of its edge. -/
theorem from_at (at_ : At P r) (g : Holds r) (n : P % 16 ≠ 0) (lt : 16 * P < 65536) : 16 * P ≤ Push.px r + 10 ∧ Push.px r ≤ 16 * P + 9 ∧ r 0x6D = hi (0xC60 - shift P) := by
  have w := shift_whole P
  have f : Fair r := (fair_of at_.near).slide
  obtain ⟨x1, x2⟩ := holds_span at_ ((holds_slide w f).2 g)
  have pg : slide (shift P) r 0x6D = 0x0C := at_.near.elim (·.page) (·.page)
  obtain ⟨e, t⟩ := pole_px lt
  have nz : (0xC60 - shift P) &&& (0xFF : UInt16) ≠ 0 := fun z => n (by
    have z := congrArg UInt16.toNat z
    rw [UInt16.toNat_and, t] at z
    have : 16 * P &&& 255 = 16 * P % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
    have z : 16 * P &&& 255 = 0 := z
    omega)
  obtain ⟨a, b, c⟩ := page_of _ _ _ w pg x1 x2 nz
  have b := UInt16.le_iff_toNat_le.1 b
  have c := UInt16.le_iff_toNat_le.1 c
  have big : 16 ≤ 16 * P ∧ 16 * P ≤ 65520 := by omega
  rw [UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.2 (by rw [t]; show 10 ≤ _; omega)), t] at b
  rw [UInt16.toNat_add, t] at c
  simp only [UInt16.toNat_ofNat] at b c
  rw [px_word]
  exact ⟨by omega, by omega, a⟩

/-- **Where the ROM puts him**: 7 pixels left of the pole's column, looking right, or 7 pixels right of its left edge, looking left. -/
theorem place_at {s v : Plain} (h : Held s v) (at_ : At P s.ram) (g : Holds s.ram) (n : P % 16 ≠ 0) (lt : 16 * P < 65536) :
    (v.ram 0x33 = 1 ∧ Push.px v.ram + 7 = 16 * P) ∨ (v.ram 0x33 = 2 ∧ Push.px v.ram = 16 * P + 7) := by
  obtain ⟨a, b⟩ := place_raw h at_ g
  obtain ⟨_, _, pg⟩ := from_at at_ g n lt
  obtain ⟨e, t⟩ := pole_px lt
  have nz : (0xC60 - shift P) &&& (0xFF : UInt16) ≠ 0 := fun z => n (by
    have z := congrArg UInt16.toNat z
    rw [UInt16.toNat_and, t] at z
    have : 16 * P &&& 255 = 16 * P % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
    have z : 16 * P &&& 255 = 0 := z
    omega)
  have pv := (b fun z => nz (by revert z; generalize 0xC60 - shift P = u; bv_decide)).trans pg
  have low : (0xC60 - shift P) &&& (0xF : UInt16) = 0 := by have := shift_whole P; revert this; generalize shift P = u; bv_decide
  have f := h.facing
  have big : 16 ≤ 16 * P ∧ 16 * P ≤ 65520 := by omega
  rw [px_word, pv, a]
  unfold faceOf at f ⊢
  generalize 0xC60 - shift P = u at *
  have k (u : UInt16) (l : u &&& (0xF : UInt16) = 0) (z : u &&& (0xFF : UInt16) ≠ 0) : word (hi u) (lo u + 0xF9) = u - 7 ∧ word (hi u) (lo u + 7) = u + 7 := by unfold word hi lo; constructor <;> bv_decide
  cases c : (s.ram 0x86 - s.ram 0x71C < 16 : Bool) <;> rw [c] at f
  · refine .inl ⟨f, ?_⟩
    have := (k u low nz).1
    simp only [Bool.cond_false, BEq.rfl, Bool.cond_true]
    rw [this, UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.2 (by rw [t]; show 7 ≤ _; omega)), t]
    show 16 * P - 7 + 7 = _; omega
  · refine .inr ⟨f, ?_⟩
    have := (k u low nz).2
    simp only [Bool.cond_true, show ((2 : UInt8) == 1) = false by decide, Bool.cond_false]
    rw [this, UInt16.toNat_add, t]
    show (16 * P + 7) % 65536 = _; omega

/-- **`hold_run` by a pole in column `P`.** -/
theorem hold_at (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false)
    (ok : s.bad = false) (at_ : At P s.ram) (h : Holds s.ram) : Held s ((CPU.runTo 0xB15D 1210).run s).2 := hold_any (shift_whole P) s code pc sp irq ok at_.near h

/-- **At any grab the screen's left edge is at most 249 pixels left of the pole** (`Holds.rim`). -/
theorem rim_at (at_ : At P r) (g : Holds r) (n : P % 16 ≠ 0) (lt : 16 * P < 65536) (shown : Wide.dist r ≤ 239) : 16 * P ≤ (Smb.Bound.SpeedLink.hc r).L.toNat + 249 := by
  have := (from_at at_ g n lt).1
  unfold Wide.dist at shown; omega

/-! ## 1-1 -/

/-- `Held.place` of `PoleHold`. -/
theorem place_one {s v : Plain} (h : Held s v) (at_ : Ready s.ram ∨ (Above s.ram ∧ Straight s.ram)) (g : Holds s.ram) :
    v.ram 0x6D = 0x0C ∧ ((v.ram 0x33 = 1 ∧ v.ram 0x86 = 0x59) ∨ (v.ram 0x33 = 2 ∧ v.ram 0x86 = 0x67)) := by
  have x := place_at h (at_one.2 at_) g (by decide) (by decide)
  have a := (v.ram 0x6D).toNat_lt; have b := (v.ram 0x86).toNat_lt
  unfold Push.px at x
  have t (z : UInt8) (n : Nat) (hn : n < 256) (e : z.toNat = n) : z = n.toUInt8 := UInt8.toNat_inj.1 (by rw [e]; show n = n % 256; omega)
  rcases x with ⟨f, x⟩ | ⟨f, x⟩
  · exact ⟨t _ 12 (by decide) (by omega), .inl ⟨f, t _ 0x59 (by decide) (by omega)⟩⟩
  · exact ⟨t _ 12 (by decide) (by omega), .inr ⟨f, t _ 0x67 (by decide) (by omega)⟩⟩

#print axioms hold_at
#print axioms place_at
#print axioms place_one
end Smb.Level.Surface.Mast
