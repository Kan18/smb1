import Smb.Level.Surface.StrollSlipA00
import Smb.Level.Surface.StrollSlipA01
import Smb.Level.Surface.StrollSlipA02
import Smb.Level.Surface.StrollSlipA10
import Smb.Level.Surface.StrollSlipA11
import Smb.Level.Surface.StrollSlipA12
import Smb.Level.Surface.StrollSlipA20
import Smb.Level.Surface.StrollSlipA21
import Smb.Level.Surface.StrollSlipA22
import Smb.Level.Surface.StrollSlipB0
import Smb.Level.Surface.StrollSlipB1
import Smb.Level.Surface.StrollSlipB2
import Smb.Level.Surface.StrollRim0
import Smb.Level.Surface.StrollRim1
import Smb.Level.Surface.StrollRim2
import Smb.Level.Surface.StrollRim3
import Smb.Level.Surface.StrollPoleFrame
import Smb.Level.Surface.CastleSlidingFrame

/-!
# His routine while he slides, with the screen's left edge from `$B67` to `$C49`

`Slips`: what is between two frames of the slide, but for `$0E` and `$723`. `slipJoint`: one frame of his routine, `$B0E9` to `$B15D`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)

variable {r e x y : Ram}

/-- At rest at pixel `$C59`, facing right. -/
def slipHis : Cells := [(0x1D, .set [3]), (0x33, .set [1]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0C]), (0x86, .set [0x59]), (0xB5, .set [1]), (0x490, .set [0xFD, 0xFF]),
  (0x70B, .set [0]), (0x74E, .set [1])]

/-- He is on the pole, at a height from `$08` to `$A1`. -/
structure Slips (r : Ram) : Prop where
  body : Known slipHis r
  height : r 0xCE ∈ heights
  screen : ∃ sc ∈ slipScreens, Known sc r
  world : World r
  sky : Known clearSky r

/-- **What his routine does while he slides.** -/
structure SlipStep (x y : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges slideRanges a = false → y a = x a
  height : y 0xCE ∈ downTo (x 0xCE)
  post : Known (slipPost (x 0x723)) y

theorem broad_c (a : HC) (e : a.R = a.L + 255) (lo : 0xB6B ≤ a.L) (hi : a.L ≤ 0xC49) :
    (a.lp = 0x0B ∧ a.rp = 0x0C ∧ 0x6B ≤ a.lx ∧ 0x6A ≤ a.rx ∧ a.rx ≤ 0xFE) ∨ (a.lp = 0x0C ∧ a.rp = 0x0C ∧ a.lx = 0 ∧ a.rx = 0xFF) ∨
      (a.lp = 0x0C ∧ a.rp = 0x0D ∧ 1 ≤ a.lx ∧ a.lx ≤ 0x49 ∧ a.rx ≤ 0x48) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.R, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

theorem broad_of (e : (hc r).R = (hc r).L + 255) (h : 0xB6B ≤ (hc r).L ∧ (hc r).L ≤ 0xC49) : ∃ sc ∈ broad, Known sc r := by
  have top (v : UInt8) : v ≤ 0xFF := by bv_decide
  rcases broad_c _ e h.1 h.2 with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · refine ⟨_, List.mem_cons_self .., fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem h1
    · exact one_mem h2
    · exact up_fit (a := 0x6B) (b := 0xFF) h3 (top _)
    · exact up_fit (a := 0x6A) (b := 0xFE) h4 h5
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem h1
    · exact one_mem h2
    · exact one_mem h3
    · exact one_mem h4
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem h1
    · exact one_mem h2
    · exact up_fit (a := 1) (b := 0x49) h3 h4
    · exact up_fit (a := 0) (b := 0x48) (by bv_decide) h5

theorem rim_c (a : HC) (e : a.R = a.L + 255) (lo : 0xB67 ≤ a.L) (hi : a.L < 0xB6B) : a.lp = 0x0B ∧ a.rp = 0x0C ∧ 0x67 ≤ a.lx ∧ a.lx ≤ 0x6A ∧ 0x66 ≤ a.rx ∧ a.rx ≤ 0x69 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.R, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

/-- The screen's left edge from `$B67` to `$C49`, by its position. -/
theorem slip_screen (e : (hc r).R = (hc r).L + 255) (h : 0xB67 ≤ (hc r).L ∧ (hc r).L ≤ 0xC49) : ∃ sc ∈ slipScreens, Known sc r := by
  by_cases far : 0xB6B ≤ (hc r).L
  · obtain ⟨sc, hs, k⟩ := broad_of e ⟨far, h.2⟩; exact ⟨sc, List.mem_cons_of_mem _ hs, k⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rim_c _ e h.1 (UInt16.not_le.1 far)
    refine ⟨_, List.mem_cons_self .., fun d hd => ?_⟩
    simp only [rimScreen, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem h1
    · exact one_mem h2
    · exact up_fit (a := 0x67) (b := 0x6A) h3 h4
    · exact up_fit (a := 0x66) (b := 0x69) h5 h6

/-- The heights of `slipHeights`, with those above the block and on it apart. -/
def slipStages : List (UInt8 × List UInt8) := [slipHeights[0]!, (0, [0x9E, 0x9F]), (0, [0xA0, 0xA1])]

theorem slip_tables : ∀ g ∈ slipStages, ∀ sc ∈ slipScreens, slipOk (slipCases g sc) = true := by
  intro g hg sc hs
  have g' : g = slipHeights[0]! ∨ g = (0, [0x9E, 0x9F]) ∨ g = (0, [0xA0, 0xA1]) := by simpa [slipStages] using hg
  have s' : sc = rimScreen ∨ sc = broad[0]! ∨ sc = broad[1]! ∨ sc = broad[2]! := by simpa [slipScreens, broad] using hs
  rcases g' with rfl | rfl | rfl <;> rcases s' with rfl | rfl | rfl | rfl
  · exact rim_table0
  · exact slip_table00
  · exact slip_table01
  · exact slip_table02
  · exact rim_table1
  · exact slip_table10
  · exact slip_table11
  · exact slip_table12
  · exact rim_table2
  · exact slip_table20
  · exact slip_table21
  · exact slip_table22
theorem fall_tables : ∀ sc ∈ slipScreens, slipOk (fallCases sc) = true := by
  intro sc hs
  have s' : sc = rimScreen ∨ sc = broad[0]! ∨ sc = broad[1]! ∨ sc = broad[2]! := by simpa [slipScreens, broad] using hs
  rcases s' with rfl | rfl | rfl | rfl
  · exact rim_table3
  · exact fall_table0
  · exact fall_table1
  · exact fall_table2

/-- The rows of the pole's columns that `clearSky` does not have are in `way`. -/
theorem rows_way : ∀ d ∈ rowsFrom 0, (way.map (·.1)).contains d.1 = true → ∃ e ∈ way, e.1 = d.1 ∧ e.2.sub d.2 = true := by
  have h : ((rowsFrom 0).all fun d => !(way.map (·.1)).contains d.1 || way.any fun e => e.1 == d.1 && e.2.sub d.2) = true := by native_decide
  intro d hd c
  have := List.all_eq_true.1 h d hd
  rw [c] at this
  simpa using this

theorem slip_stage : ∀ y ∈ heights, ∃ g ∈ slipStages, y ∈ g.2 ∧ g.1 = button y := by native_decide

section
attribute [local irreducible] last clearSky way loaderCells highRows slidMap counts locks heights slideRanges rowsFrom

theorem Slips.rows (h : Slips r) : Known (rowsFrom 0) r := fun d hd => by
  by_cases c : (way.map (·.1)).contains d.1 = true
  · obtain ⟨e, he, a, b⟩ := rows_way d hd c
    rw [← a]; exact VS.sub_sound b (h.world.way e he)
  · refine h.sky d ?_
    unfold clearSky highRows
    exact List.mem_append_left _ (List.mem_filter.2 ⟨hd, by simpa using c⟩)

theorem slip_pre {sc : Cells} {ys ls : List UInt8} (h : Slips r) (m : last.Mem r) (s : Known sc r) (hy : r 0xCE ∈ ys) (hl : r 0x723 ∈ ls)
    {b : UInt8} (auto : Known (autoCells 4 b) r) : Known (slipPre sc b ys ls) r := by
  obtain ⟨g1, g2, g3, -⟩ := glob0 m
  obtain ⟨z1, z2, -⟩ := last_size m
  have o {a : UInt16} {v : VS} (hd : (a, v) ∈ slipHis) : v.mem (r a) = true := h.body _ hd
  unfold slipPre
  refine fit_setAll fun d hd => ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with ((hd | hd) | hd) | hd
  · rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact o (by simp [slipHis])
    · exact o (by simp [slipHis])
    · exact o (by simp [slipHis])
    · exact o (by simp [slipHis])
    · exact o (by simp [slipHis])
    · exact o (by simp [slipHis])
    · simpa [VS.mem] using hy
    · exact o (by simp [slipHis])
    · exact o (by simp [slipHis])
    · exact o (by simp [slipHis])
    · simpa [VS.mem] using hl
    · exact o (by simp [slipHis])
    · exact z1
    · exact z2
    · exact one_mem g1
    · exact one_mem g2
    · exact one_mem g3
  · exact s d hd
  · exact h.rows d hd
  · exact auto d hd

section
attribute [local irreducible] slipPre holdHints downTo button slipScreens slipStages

theorem slip_run {c : Plan.Core} (at_ : At 0xB0E9 0xF7 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (h : Slips c.p.ram) (lock : c.p.ram 0x723 ∈ counts)
    (auto : Known (autoCells 4 (button (c.p.ram 0xCE))) c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF7 slideRanges c.p.ram c' ∧ SlipStep c.p.ram c'.p.ram := by
  obtain ⟨sc, hs, k⟩ := h.screen
  obtain ⟨g, hg, yg, bg⟩ := slip_stage _ h.height
  have t1 : last.casesOk holdHints 0xB0E9 0xB15D 0xF7 slideRanges (slipCases g sc) = true := slip_tables g hg sc hs
  have t2 : last.casesOk holdHints 0xB0E9 0xB15D 0xF7 slideRanges (fallCases sc) = true := fall_tables sc hs
  have q1 := Area.casesAt t1 (q := (slipPre sc g.1 g.2 [c.p.ram 0x723], slipPost (c.p.ram 0x723))) (List.mem_map.2 ⟨_, lock, rfl⟩) at_ fl
    (slip_pre h m k yg (List.mem_singleton.2 rfl) (by rw [bg]; exact auto)) m
  have q2 := Area.casesAt t2 (q := (slipPre sc (button (c.p.ram 0xCE)) [c.p.ram 0xCE] counts, [(0xCE, .set (downTo (c.p.ram 0xCE)))])) (List.mem_map.2 ⟨_, h.height, rfl⟩) at_ fl
    (slip_pre h m k (List.mem_singleton.2 rfl) lock auto) m
  refine ((q1.both q2 List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨a, p⟩, _, p'⟩
  exact ⟨a, a.same, by simpa [VS.mem] using p' (0xCE, .set (downTo (c.p.ram 0xCE))) List.mem_cons_self, p⟩
end

def slipJoint (b : UInt8) : Joint last where
  cut := slidCut last b
  eff := SlipStep
  need r := Slips r ∧ r 0x723 ∈ counts ∧ button (r 0xCE) = b
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [slidCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB0E9 0xF7 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 4 b) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    obtain ⟨on, lock, rfl⟩ := n
    refine (slip_run at_ fl f.mem on lock auto).mono fun c' ⟨a, s⟩ => ?_
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, s, fun i hi => a.same i (by revert i; decide) (by unfold slideRanges; revert i; decide)⟩
    simp only [slidNew, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact s.post _ (by simp [slipPost])
    · exact s.post _ (by simp [slipPost])
    · exact s.post _ (by simp [slipPost])
    · simpa [VS.mem] using downTo_low _ on.height _ s.height
    · exact s.post _ (by simp [slipPost])
end

#print axioms slipJoint
end Smb.Level.Surface.Home
