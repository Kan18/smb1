import Smb.Level.Surface.CastleSlidingStep
import Smb.Level.Surface.CastleStrideState
import Smb.Level.Surface.CastleDownA0
import Smb.Level.Surface.CastleDownA1
import Smb.Level.Surface.CastleDownA2
import Smb.Level.Surface.CastleDownB0
import Smb.Level.Surface.CastleDownB1
import Smb.Level.Surface.CastleDownB2
import Smb.Level.Surface.CastleDownC0
import Smb.Level.Surface.CastleDownC1
import Smb.Level.Surface.CastleDownC2
import Smb.Level.Surface.CastleFlag

/-!
# His routine and the flag while he slides, for any pole

`Shaft.Tables`: the two tables a level needs for its pole `P` in its area `A`; `surface_tables` are those of 1-1. `slideJoint` and `flagJoint` are for any `A` and `P`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)

variable {A : Area} {P : Shaft} {r r' : Ram}

/-- He is on the pole `P`, at rest, at a height from `$08` to `$A1`. -/
structure Shaft.On (P : Shaft) (r : Ram) : Prop where
  y : r 0xCE ∈ heights
  here : ∃ sc ∈ P.screens, ∃ z ∈ sizes, Known (P.cells sc z [r 0xCE]) r
  map : Known P.all r

/-- **What his routine does while he slides.** -/
structure Shaft.Step (P : Shaft) (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges slideRanges a = false → r' a = r a
  engine : r' 0x0E = 4
  y : r' 0xCE ∈ downTo (r 0xCE)
  lock : r' 0x723 = r 0x723 + 1
  side : r' 0x789 = 0
  here : ∃ z ∈ sizes, r 0x754 = z.1 ∧ r 0x714 = z.2 ∧ Known (P.post z [r' 0xCE]) r'

/-- **What `FlagpoleRoutine` does**: the flag goes down, or it is down and the walk begins. -/
def Flagged (r r' : Ram) : Prop :=
  (r 0xD4 < 0xAA ∧ r' 0x0E = 4 ∧ (r' 0xD4 = r 0xD4 + 1 ∨ r' 0xD4 = r 0xD4 + 2)) ∨ (0xAA ≤ r 0xD4 ∧ r' 0x0E = 5 ∧ r' 0xD4 = r 0xD4)
structure FlagStep (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges flagRanges a = false → r' a = r a
  flag : Flagged r r'

structure Shaft.Tables (A : Area) (P : Shaft) : Prop where
  slide : ∀ g ∈ stages, ∀ sc ∈ P.screens, ∃ h, A.casesOk h 0xB0E9 0xB15D 0xF7 slideRanges (P.slideCases g sc) = true
  step : ∀ sc ∈ P.screens, ∃ h, A.casesOk h 0xB0E9 0xB15D 0xF7 slideRanges (P.stepCases sc) = true

theorem surface_tables : surfaceShaft.Tables last where
  slide := by
    intro g hg sc h
    simp only [surfaceShaft, screens, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [stages, List.mem_cons, List.not_mem_nil, or_false] at hg
    refine ⟨holdHints, ?_⟩
    rw [shaft_slide]
    rcases h with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl
    · exact slide_table00
    · exact slide_table01
    · exact slide_table02
    · exact slide_table10
    · exact slide_table11
    · exact slide_table12
    · exact slide_table20
    · exact slide_table21
    · exact slide_table22
  step sc h := ⟨_, List.all_eq_true.1 step_table sc h⟩

theorem stage_of : ∀ y ∈ heights, ∃ g ∈ stages, y ∈ g.2.1 ∧ g.1 = button y := by native_decide
theorem downTo_low : ∀ y ∈ heights, ∀ y' ∈ downTo y, y' ∈ heights := by native_decide

section
attribute [local irreducible] sizes counts locks

theorem Shaft.widen {sc : Cells} {z : UInt8 × UInt8} {y : UInt8} {ys : List UInt8} (k : Known (P.cells sc z [y]) r) (h : y ∈ ys) : Known (P.cells sc z ys) r := by
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · have k' (e : d ∈ P.cells sc z [y]) := k d e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      have ce : r 0xCE = y := one_of k (by simp [Shaft.cells])
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (show (VS.set ys).mem (r 0xCE) = true; rw [ce]; simpa [VS.mem] using h) | (apply k'; simp [Shaft.cells]; done)
    · exact k d (List.mem_append_left _ (List.mem_append_right _ hd))
  · exact k d (List.mem_append_right _ hd)

theorem Shaft.step_pre {sc : Cells} {z : UInt8 × UInt8} (hz : z ∈ sizes) (k : Known (P.cells sc z [r 0xCE]) r) (auto : Known (autoCells 4 (button (r 0xCE))) r)
    (all : Known P.all r) (lock : r 0x723 ∈ counts) : Known (P.stepCase sc (r 0xCE)).1 r := by
  have two : (VS.set [0, 1]).mem (r 0x754) = true ∧ (VS.set [0, 4]).mem (r 0x714) = true := by
    have a1 : r 0x754 = z.1 := one_of k (by simp [Shaft.cells])
    have a2 : r 0x714 = z.2 := one_of k (by simp [Shaft.cells])
    have : ∀ z ∈ sizes, (VS.set [0, 1]).mem z.1 = true ∧ (VS.set [0, 4]).mem z.2 = true := by unfold sizes; decide
    rw [a1, a2]; exact this z hz
  refine fit_setAll fun d hd => ?_
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨hd, n⟩ := List.mem_filter.1 hd
        refine k d ?_
        rcases List.mem_append.1 hd with hd | hd
        · rcases List.mem_append.1 hd with hd | hd
          · refine List.mem_append_left _ (List.mem_append_left _ ?_)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd n (by dsimp only; decide) | simp
          · exact List.mem_append_left _ (List.mem_append_right _ hd)
        · exact List.mem_append_right _ hd
      · exact auto d hd
    · exact all d hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simpa [VS.mem] using lock
    · exact two.1
    · exact two.2

attribute [local irreducible] setAll in
theorem Shaft.slide_pre {g : UInt8 × List UInt8 × List UInt8} {sc : Cells} {z : UInt8 × UInt8} {v : UInt8} (k : Known (P.cells sc z g.2.1) r) (auto : Known (autoCells 4 g.1) r)
    (all : Known P.all r) (e : r 0x723 = v) : Known (P.slideCase g sc z v).1 r := by
  refine (fun h => ?_) (fit_setAll (l := P.cells sc z g.2.1 ++ autoCells 4 g.1 ++ P.all ++ [(0x723, .set [v])]) (r := r) fun d hd => ?_)
  · unfold Shaft.slideCase; dsimp only; exact h
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with ((hd | hd) | hd) | hd
  · exact k d hd
  · exact auto d hd
  · exact all d hd
  · subst hd; exact one_mem e

/-- **His routine, in any area with the tables.** -/
theorem Shaft.Tables.run (T : P.Tables A) {c : Plan.Core} (h : At 0xB0E9 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) (on : P.On c.p.ram)
    (lock : c.p.ram 0x723 ∈ counts) (auto : Known (autoCells 4 (button (c.p.ram 0xCE))) c.p.ram) :
    Thru A.spec V c fun c' => A.Across 0xB15D 0xF7 slideRanges c.p.ram c' ∧ P.Step c.p.ram c'.p.ram := by
  obtain ⟨sc, hs, z, hz, k⟩ := on.here
  obtain ⟨g, hg, yg, bg⟩ := stage_of _ on.y
  obtain ⟨h1, t1⟩ := T.slide g hg sc hs
  obtain ⟨h2, t2⟩ := T.step sc hs
  have q1 := Area.casesAt t1 (List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, lock, rfl⟩⟩) h hf (P.slide_pre (P.widen k yg) (by rw [bg]; exact auto) on.map rfl) m
  have q2 := Area.casesAt t2 (List.mem_map.2 ⟨_, on.y, rfl⟩) h hf (P.step_pre hz k auto on.map lock) m
  have all := q1.both q2 List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc
  refine (all.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨a, p⟩, _, p'⟩
  have p : Known ((0x0E, .set [4]) :: (0x723, .set [c.p.ram 0x723 + 1]) :: (0x789, .set [0]) :: P.post z g.2.2) c'.p.ram := p
  have ce : c'.p.ram 0xCE ∈ downTo (c.p.ram 0xCE) := by simpa [VS.mem] using p' (0xCE, .set (downTo (c.p.ram 0xCE))) (by simp [Shaft.stepCase])
  refine ⟨a, a.same, one_of p (by simp), ce, one_of p (by simp), one_of p (by simp), z, hz, one_of k (by simp [Shaft.cells]), one_of k (by simp [Shaft.cells]), fun d hd => ?_⟩
  have p (h : d ∈ P.post z g.2.2) := p d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  simp only [Shaft.post, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact one_mem rfl | (apply p; simp [Shaft.post]; done)
end

section
attribute [local irreducible] sizes counts locks heights slideRanges

def slideJoint (T : P.Tables A) (b : UInt8) : Joint A where
  cut := slidCut A b
  eff := P.Step
  need r := P.On r ∧ r 0x723 ∈ counts ∧ button (r 0xCE) = b
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [slidCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB0E9 0xF7 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 4 b) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    obtain ⟨on, lock, rfl⟩ := n
    refine (T.run at_ fl f.mem on lock auto).mono fun c' ⟨a, s⟩ => ?_
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, s, fun i hi => a.same i (by revert i; decide) (by unfold slideRanges; revert i; decide)⟩
    obtain ⟨z, _, _, _, p⟩ := s.here
    simp only [slidNew, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_mem s.engine
    · exact p _ (by simp [Shaft.post])
    · exact p _ (by simp [Shaft.post])
    · simpa [VS.mem] using downTo_low _ on.y _ s.y
    · exact p _ (by simp [Shaft.post])
end

theorem flag_mem {v : UInt8} (lo : 0x30 ≤ v) (hi : v ≤ 0xAB) : flagCase v ∈ flagCases := by
  have lo := UInt8.le_iff_toNat_le.1 lo
  have hi := UInt8.le_iff_toNat_le.1 hi
  rw [show (0x30 : UInt8).toNat = 48 from rfl] at lo
  rw [show (0xAB : UInt8).toNat = 171 from rfl] at hi
  refine List.mem_map.2 ⟨v, List.mem_map.2 ⟨v.toNat - 0x30, List.mem_range.2 (by omega), ?_⟩, rfl⟩
  rw [show 0x30 + (v.toNat - 0x30) = v.toNat by omega]; exact UInt8.ofNat_toNat

def flagJoint {hints : String} (T : A.casesOk hints 0xAF32 0xAF35 0xF9 flagRanges flagCases = true) : Joint A where
  cut := flagCut A
  eff := FlagStep
  need r := 0x30 ≤ r 0xD4 ∧ r 0xD4 ≤ 0xAB
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [flagCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF32 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have box : Known flagPre c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    refine (Area.cases T (flag_mem n.1 n.2) at_ fl (fun d hd => ?_) f.mem).mono fun c' ⟨a, p⟩ => ?_
    · simp only [flagCase, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact box _ (by simp [flagPre])
      · exact box _ (by simp [flagPre])
      · exact box _ (by simp [flagPre])
      · exact box (0xCE, .set heights) (by simp [flagPre])
      · exact one_mem rfl
    · have e : FlagStep c.p.ram c'.p.ram := by
        refine ⟨a.same, ?_⟩
        by_cases v : c.p.ram 0xD4 < 0xAA
        · have p : Known [(0x0E, .set [4]), (0xD4, .set [c.p.ram 0xD4 + 1, c.p.ram 0xD4 + 2])] c'.p.ram := by
            simp only [flagCase, v, ite_true] at p; exact p
          exact .inl ⟨v, one_of p (by simp), by simpa [VS.mem] using p (0xD4, _) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        · have p : Known [(0x0E, .set [5]), (0xD4, .set [c.p.ram 0xD4])] c'.p.ram := by
            simp only [flagCase, v, ite_false] at p; exact p
          exact .inr ⟨UInt8.not_lt.1 v, one_of p (by simp), one_of p (by simp)⟩
      refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, e, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
      rw [List.mem_singleton.1 hd]
      rcases e.flag with ⟨_, q, _⟩ | ⟨_, q, _⟩ <;> simp [VS.mem, q]

#print axioms slideJoint
#print axioms flagJoint
end Smb.Level.Surface.Home
