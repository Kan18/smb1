import Smb.Level.Room.PlungeHead
import Smb.Level.Room.PlungeTail
import Smb.Level.Room.PlungeStep

/-!
# A handler run of the fall into the bonus room

`plunge_frame`: from `Plunged i`, `i < 33`, not left of `plungeBrink i`, a run leaves the state of the fall as it is (a pause) or takes it to `i + 1`, and
the area `plunge` holds again. `wide_frame` says the rest of the same run.
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc pos16)

/-! ## `plunge` in `roomWide` -/
private theorem plunge_in_wide : ((List.range 0x800).all fun a => (gAt plunge.G a.toUInt16).sub (gAt roomWide.G a.toUInt16)) = true := by native_decide
private theorem wide_size : roomWide.G.size ≤ 0x800 := by native_decide

section
attribute [local irreducible] roomWide Smb.Bound.Sweep.paint plungeCells
theorem plunge_glob {r : Ram} (g : ∀ a, (gAt plunge.G a).mem (r a) = true) (a : UInt16) : (gAt roomWide.G a).mem (r a) = true := by
  by_cases h : a < 0x800
  · have k := List.all_eq_true.1 plunge_in_wide a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 h))
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
    exact VS.sub_sound k (g a)
  · rw [gAt_out wide_size h]; rfl

theorem plunge_wide {r : Ram} (m : plunge.Mem r) : roomWide.Mem r := unpainted (A := roomWide) (l := plungeCells) m (plunge_glob m.glob)

theorem plunge_wide_entry {c : Plan.Core} (e : Entry plunge.Between c) : Entry roomWide.Between c :=
  { e with ram := ⟨plunge_wide e.ram.mem, e.ram.two, e.ram.decimal⟩ }
end

/-! ## The parts of the frame -/

private theorem sees_fallen : ∀ a ∈ plungeSees, a ∈ plungeHeld := by decide
private theorem fallen_clock : ∀ i ∈ plungeHeld, i < 0x800 ∧ inRanges clockRanges i = false := by decide
private theorem fallen_held : ∀ i ∈ plungeHeld, i ∈ plungeDown.held := by decide
private theorem fallen_apart : ∀ a ∈ plungeHeld, a < 0x800 ∧ inRanges (digitWrites 0xF7) a = false ∧ a ≠ 0x787 := by decide

theorem plunge_waits {r x : Ram} (h : plungeWait.Still r x) : wideWait.Still r x :=
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha), fun c hc => absurd hc List.not_mem_nil⟩
theorem plunge_downs {r x : Ram} (h : plungeDown.Still r x) : wideDown.Still r x :=
  ⟨fun a ha => h.1 a (by revert ha; revert a; decide), fun c hc => absurd hc List.not_mem_nil⟩

theorem plunge_tail_needs (r : Ram) : Needs2 plungeTailed plungeTail r := by
  refine Needs2.trivial (fun j hj r => ?_) r
  simp only [plungeTail, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> trivial

/-- The second half leaves the cells of the fall alone. -/
theorem plunge_tail_keeps {r r' : Ram} (t : Trip true true plungeTailed (effs2 plungeTail) r r') : ∀ a ∈ plungeHeld, r' a = r a := by
  have same {x y : Ram} (h : plungeTailed.Still x y) : ∀ a ∈ plungeHeld, y a = x a := fun a ha => h.1 a (List.mem_append_right _ ha)
  have last {x y : Ram} (t : Trip true true plungeTailed (effs2 [((.must : Play.Kind), markJointAt plunge plunge_limits 0xAF38, plungeTailed)]) x y) :
      ∀ a ∈ plungeHeld, y a = x a := by
    rcases t with t | t | ⟨a, b, s, k, t⟩
    · cases t.1
    · cases t.1
    have k : b = a := k
    subst k
    exact same (s.trans t.2)
  have mid {x y : Ram} (t : Trip true true plungeTailed (effs2 [((.opt : Play.Kind), takePlunge, plungeTailed),
        (.must, markJointAt plunge plunge_limits 0xAF38, plungeTailed)]) x y) : ∀ a ∈ plungeHeld, y a = x a := by
    rcases t with t | t | ⟨a, b, s, k, t⟩
    · exact last t.2
    · cases t.1
    obtain ⟨m, e, l⟩ : ∃ m, Reset a m ∧ Less 0xF7 m b := k
    intro i hi
    obtain ⟨h1, h2, h3⟩ := fallen_apart i hi
    exact (last t i hi).trans ((l.same i h1 h2).trans ((e.2.2 i h1 h3).trans (same s i hi)))
  rcases t with t | t | ⟨a, b, s, k, t⟩
  · exact mid t.2
  · cases t.1
  have k : b = a := k
  subst k
  exact fun i hi => (mid t i hi).trans (same s i hi)

theorem plunge_kinds : plunge.Kinds plungeWait.held plungeState (0xAEF6, lastPlunge) plungeWait plungeHead plungeTailed plungeTail where
  start := plunge_start
  gate := ⟨_, plunge_gate⟩
  head := ⟨_, plunge_head_ok⟩
  tail := ⟨_, plunge_tail_ok⟩
  within := by native_decide
  ext := fun i hi => absurd hi (by rw [plunge_ext]; omega)
  low := by native_decide

theorem plunge_span {a n : Nat} {u : UInt8} (h1 : a ≤ u.toNat) (h2 : u.toNat < a + n) : (spanSet a n).mem u = true := by
  simp only [spanSet, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩

section
attribute [local irreducible] roomWide plunge

/-- What a frame needs. -/
structure Plunging (i : Nat) (r : Ram) : Prop where
  early : i < 33
  far : plungeBrink i ≤ pace r
  fall : Plunged i r

theorem Plunging.state {i : Nat} {r : Ram} (h : Plunging i r) (m : roomWide.Mem r) (R : Roams r) (n : nine.mem (r 0x7F8) = true) :
    ∀ d ∈ plungeState, d.2.mem (r d.1) = true := by
  obtain ⟨s1, s2⟩ := wide_screen m
  have b15 : 15 * 256 ≤ pace r := by have := h.far; unfold plungeBrink at this; split at this <;> omega
  obtain ⟨z1, z2, z3, _⟩ := pixel_of s1 s2 (n := 15) (by decide) (by decide) b15 (h.fall.place.below (by have := h.early; omega))
  obtain ⟨y1, y2⟩ := plungeAir_high h.fall.height (by have := h.early; omega)
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · exact R.state n d hd
    · simp only [xSpan, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp [VS.mem, z1]
      · exact plunge_span z2 (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, h.fall.page]
    · simp [VS.mem, h.fall.state]
    · exact plunge_span y1 (by omega)

/-- At his routine, everything of his is as at the start of the run. -/
theorem fallen_down {r x y a : Ram} (s : plungeWait.Still r x) (l : Lowered x y) (s' : plungeDown.Still y a) : ∀ i ∈ plungeHeld, a i = r i := by
  intro i hi
  obtain ⟨h1, h2⟩ := fallen_clock i hi
  exact (s'.1 i (fallen_held i hi)).trans ((l.same i h1 h2).trans (s.1 i (List.mem_append_right _ hi)))

theorem Plunging.moved {i : Nat} {r x y a b : Ram} (h : Plunging i r) (m : roomWide.Mem r) (R : Roams r) (s : plungeWait.Still r x) (l : Lowered x y)
    (s' : plungeDown.Still y a) (st : Stepped a b) (sb : b 0x71A = 0 ∧ b 0x71C = 0) :
    Plunged (i + 1) b ∧ b 0x6D = 0 ∧ 14 ≤ (b 0x86).toNat ∧ (b 0x86).toNat < 48 := by
  have w := waited_of (plunge_waits s) l (plunge_downs s')
  have k := fallen_down s l s'
  have f := h.fall.congr fun a ha => k a (sees_fallen a ha)
  have p : pace a = pace r := w.drift.pace
  obtain ⟨s1, s2⟩ := wide_screen m
  exact f.moved h.early (by rw [p]; exact h.far) ((w.keep (by simp)).trans R.eight) (by rw [w.keep (i := 0x74E) (by simp)]; exact wide_dry m)
    (w.steer R) ⟨(k _ (by decide)).trans s1, (k _ (by decide)).trans s2⟩ st sb

theorem plunge_head_needs {i : Nat} {r : Ram} (h : Plunging i r) (R : Roams r) (m : roomWide.Mem r) : Needs2 plungeWait plungeHead r := by
  refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
  have e : b = a := e
  subst e
  refine ⟨fun e => (by cases e), fun x s' => ⟨trivial, fun y l => ?_⟩⟩
  refine ⟨fun e => (by cases e), fun a s'' => ⟨⟨trivial, fun q mq st => ⟨_, List.mem_singleton.2 rfl, ?_⟩⟩, fun q _ => trivial⟩⟩
  obtain ⟨f, z1, z2, z3⟩ := h.moved m R (s.trans s') l s'' st (wide_screen (plunge_wide mq))
  obtain ⟨y1, y2⟩ := plungeAir_high f.height (by have := h.early; omega)
  intro d hd
  simp only [plungeAlt, xSpan, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · simp [VS.mem, z1]
  · exact plunge_span z2 (by omega)
  · simp [VS.mem, f.page]
  · simp [VS.mem, f.state]
  · exact plunge_span y1 (by omega)

theorem drops_of {i : Nat} {r r' : Ram} (h : Plunging i r) (R : Roams r) (m : roomWide.Mem r) (m' : roomWide.Mem r')
    (hv : Halves lastPlunge plungeWait (effs2 plungeHead) plungeTailed (effs2 plungeTail) r r') :
    r' 0x0E = 8 ∧ (Plunged i r' ∨ Plunged (i + 1) r') := by
  rcases hv with t | ⟨s, _, t, t'⟩
  · -- a paused frame
    obtain ⟨a, b, s1, k, t⟩ := Trip.must t
    have k : b = a := k
    subst k
    rcases Trip.gate t with s2 | ⟨x, y, _, _, t⟩
    · have e : ∀ i ∈ plungeHeld, r' i = r i := fun i hi => (s1.trans s2).1 i (List.mem_append_right _ hi)
      exact ⟨(e _ (by decide)).trans R.eight, .inl (h.fall.congr fun a ha => e a (sees_fallen a ha))⟩
    · exact absurd t fun t => Trip.not_whole t (by decide)
  · obtain ⟨a0, a1, s1, k, t⟩ := Trip.must t
    have k : a1 = a0 := k
    subst k
    obtain ⟨x, y, s2, l, t⟩ := Trip.goes t
    obtain ⟨a, b, s3, st, t⟩ := Trip.each t
    have st : Stepped a b := st
    have t : plungeMove.Still b s := t.2
    have e : ∀ i ∈ plungeHeld, r' i = b i := fun i hi => (plunge_tail_keeps t' i hi).trans (t.1 i (List.mem_append_left _ hi))
    obtain ⟨z1, z2⟩ := wide_screen m'
    obtain ⟨f, _⟩ := h.moved m R (s1.trans s2) l s3 st ⟨(e _ (by decide)).symm.trans z1, (e _ (by decide)).symm.trans z2⟩
    have k := fallen_down (s1.trans s2) l s3
    exact ⟨(e _ (by decide)).trans ((st.same _ (by decide) (by decide)).trans ((k _ (by decide)).trans R.eight)),
      .inr (f.congr fun a ha => e a (sees_fallen a ha))⟩

/-- **A handler run of the fall**, for any size and either player. -/
theorem plunge_frame {i : Nat} {c : Plan.Core} (e : Entry plunge.Between c) (R : Roams c.p.ram) (n : nine.mem (c.p.ram 0x7F8) = true)
    (h : Plunging i c.p.ram) {k : Nat} {c' : Plan.Core} (t : Tick oneOne c k c') :
    Entry plunge.Between c' ∧ c'.p.ram 0x0E = 8 ∧ (Plunged i c'.p.ram ∨ Plunged (i + 1) c'.p.ram) := by
  have m := plunge_wide e.ram.mem
  have g := plunge_kinds.route e (h.state m R n) (plunge_head_needs h R m) fun s _ _ _ => plunge_tail_needs s
  rw [plunge_spec] at g
  obtain ⟨_, e'⟩ := g.2 k c' t
  exact ⟨{ e' with ram := e'.ram.1 }, drops_of h R m (plunge_wide e'.ram.1.mem) e'.ram.2⟩
end

#print axioms plunge_frame
end Smb.Level.Room
