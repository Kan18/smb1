import Smb.Level.Surface.StoneStep
import Smb.Level.Surface.StoneTail
import Smb.Level.Surface.VoidSet

/-!
# A frame keeps the stairs' stones

`stone_tick`: the first half in an area `A` with the cells `more` held, up to the enemies; there `A.Mem` gives `void.Mem`, and `stone_tail` does the rest. As `VoidWayRun`, with `Stoned` in place of the memory condition.
-/
namespace Smb.Level.Surface.Stone
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Void
open Map (Known)
open Home (stairsAt loaderCells)
open Tend (lastCall)

variable {A : Area} {r s x y : Ram} {m : Follow} {js : List (Station A)} {st : Cells} {c : Plan.Core}

/-! ## What is held -/

/-- A station with the cells `more` held behind it. -/
def lift (j : Station A) : Station A := (j.1, j.2.1, with_ j.2.2)
def Same (r s : Ram) : Prop := ∀ a ∈ more, s a = r a
theorem still_same (h : (with_ m).Still x y) : Same x y := fun a ha => h.1 a (List.mem_append_left _ ha)
theorem still_less (h : (with_ m).Still x y) : m.Still x y := ⟨fun a ha => h.1 a (List.mem_append_right _ ha), h.2⟩

theorem own_cells : ((List.range (lastCall + 1)).all fun i => ((Map.own i).all fun d => more.contains d.1) && (stones i).all fun d => more.contains d.1) = true := by native_decide
theorem Stoned.same (h : Stoned r) (k : Same r s) : Stoned s := fun i hi o => by
  have t := List.all_eq_true.1 own_cells i (List.mem_range.2 (Nat.lt_succ_of_le hi))
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at t
  exact fun d hd => by rw [k _ (t.2 d hd)]; exact h i hi (fun d hd => by rw [← k _ (t.1 d hd)]; exact o d hd) d hd
theorem Past.same {u v : Ram} (h : Past x y) (k1 : Same u x) (k2 : Same y v) : Past u v := fun i hi o => by
  have t (i : Nat) (hi : i ≤ lastCall) : ∀ d ∈ Map.own i, d.1 ∈ more := by
    have t := List.all_eq_true.1 own_cells i (List.mem_range.2 (Nat.lt_succ_of_le hi))
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at t
    exact t.1
  obtain ⟨j, a, b, k⟩ := h i hi fun d hd => by rw [k1 _ (t i hi d hd)]; exact o d hd
  exact ⟨j, a, b, fun d hd => by rw [k2 _ (t j b d hd)]; exact k d hd⟩
theorem Past.still (k : Same x y) : Past x y := Past.same (x := x) (fun i hi o => ⟨i, Nat.le_refl i, hi, o⟩) (fun _ _ => rfl) k
theorem Keeps.same {u v : Ram} (h : Keeps x y) (k1 : Same u x) (k2 : Same y v) : Keeps u v := ⟨fun S => (h.1 (S.same k1)).same k2, h.2.same k1 k2⟩
theorem Keeps.still (k : Same x y) : Keeps x y := ⟨fun S => S.same k, .still k⟩
theorem Same.trans {z : Ram} (h : Same x y) (k : Same y z) : Same x z := fun a ha => (k a ha).trans (h a ha)
theorem Same.tail (k : Same r s) (t : Bed.Tail r) : Bed.Tail s := by
  have m : (0x725 : UInt16) ∈ more ∧ (0x726 : UInt16) ∈ more := by native_decide
  unfold Bed.Tail at *; rw [k _ m.1, k _ m.2]; exact t

theorem needs_lift : ∀ {m : Follow} {js : List (Station A)} {r : Ram}, Needs2 m js r → Needs2 (with_ m) (js.map lift) r
  | _, [], _, _ => trivial
  | _, _ :: _, _, ⟨n, k⟩ => ⟨fun e => needs_lift (n e), fun a h => ⟨(k a (still_less h)).1, fun b e => needs_lift ((k a (still_less h)).2 b e)⟩⟩

/-- No cut of the first half writes them. -/
theorem trip_same {g e : Bool} (hj : ∀ j ∈ js, ∀ x y, j.2.1.eff x y → Same x y) (t : Trip g e (with_ m) (effs2 (js.map lift)) r s) : Same r s := by
  refine Trip.inv (Same r) (fun m' h x y k q a ha => ?_) (fun j h x y ef q a ha => ?_) t fun _ _ => rfl
  · have : ∃ m0, m' = with_ m0 := by
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, rfl⟩
      · simp only [effs2, List.map_map, List.mem_map, Function.comp] at h
        obtain ⟨j, _, rfl⟩ := h
        exact ⟨_, rfl⟩
    obtain ⟨m0, rfl⟩ := this
    exact (still_same k a ha).trans (q a ha)
  · simp only [effs2, List.map_map, List.mem_map, Function.comp] at h
    obtain ⟨j', hj', rfl⟩ := h
    exact (hj j' hj' x y ef a ha).trans (q a ha)

/-! ## The second half -/

def tail : List (Station void) := [(.must, stoneJ, with_ Void.way)]

theorem stone_rest {y : Box} (hy : y ∈ lastRoam) (f : void.Fit y c) (T : Bed.Tail c.p.ram) :
    Thru oneOne [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ void.Mem c'.p.ram ∧ (c'.p.ram 0x340 = 0 ∨ c'.p.ram 0x773 = 6) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      Keeps c.p.ram c'.p.ram := by
  have t := Thru.drop (Area.trip limits void_ext tail none (with_ Void.way) lastRoam [] stone_tail (.inl ⟨hy, rfl⟩) f
    (Needs2.cons (fun h => nomatch h) fun a h => ⟨(still_same h).tail T, fun _ _ => trivial⟩))
  rw [void_spec] at t
  refine t.mono fun c' t => ?_
  cases t with
  | done a b d e s t =>
    refine ⟨a, b, d, e, s, ?_⟩
    obtain ⟨u, v, h1, h2, t⟩ := t.must
    have h2 : Keeps u v := h2
    exact h2.same (still_same h1) (still_same t.2)
  | fit l e => cases e

/-! ## The frame -/

/-- **The handler run.** -/
theorem stone_body (C : A.Heads firsts st (0xAEF6, lastRoam) (with_ m) (js.map lift)) (start : A.startOk firsts = true) (sp : A.spec = oneOne) (toV : ∀ {r}, A.Mem r → void.Mem r) (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : A.Mem c.p.ram) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : Needs2 m js c.p.ram)
    (hj : ∀ j ∈ js, ∀ x y, j.2.1.eff x y → Same x y) (T : Bed.Tail c.p.ram) :
    Thru oneOne [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ void.Mem c'.p.ram ∧ (c'.p.ram 0x340 = 0 ∨ c'.p.ram 0x773 = 6) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      Keeps c.p.ram c'.p.ram := by
  have wi := C.within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  have s1 := A.start start h hf h2 mm
  rw [sp] at s1
  refine s1.bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ firsts) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have w0 {a : UInt16} (ha : a ∈ saved) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_left _ ha)
  have k : Same c.p.ram c1.p.ram := fun a ha => w1 (List.mem_append_right _ ha)
  have s2 := C.run R.here R.flags R.mem R.empty R.first (fun d hd => by rw [w1 (wi _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))]; exact hst d hd)
    ((needs_lift n).after (.of_same fun a ha => w1 (wi a (List.mem_append_left _ ha))))
  rw [sp] at s2
  refine s2.bind fun c2 H => ?_
  cases H with
  | halted t =>
    exact Thru.here t.here.bad (by have := t.mem.quiet C.limits; rwa [sp] at this)
      ⟨t.here, t.flags, toV t.mem, t.two, fun a ha => (t.same a ha).trans (w0 ha), .still (k.trans (trip_same hj t.rel))⟩
  | there box same t =>
    obtain ⟨y, hy, f⟩ := box
    have k2 := trip_same hj t
    exact (stone_rest hy (fit_void f (toV f.mem)) (k2.tail (k.tail T))).mono fun c' ⟨a, b, d, e, s, w⟩ =>
      ⟨a, b, d, e, fun i hi => (s i hi).trans ((same i hi).trans (w0 hi)), w.same (k.trans k2) fun _ _ => rfl⟩

/-- **The tick.** -/
theorem stone_tick (C : A.Heads firsts st (0xAEF6, lastRoam) (with_ m) (js.map lift)) (start : A.startOk firsts = true) (sp : A.spec = oneOne) (toV : ∀ {r}, A.Mem r → void.Mem r)
    (he : Entry last.Between c) (mm : A.Mem c.p.ram) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : Needs2 m js c.p.ram)
    (hj : ∀ j ∈ js, ∀ x y, j.2.1.eff x y → Same x y) (T : Bed.Tail c.p.ram) (S : Stoned c.p.ram) :
    ∀ k c', Tick oneOne c k c' → k = 1 ∧ Stoned c'.p.ram ∧ Past c.p.ram c'.p.ram := by
  have quiet : oneOne.out c.p.ram = false := by have := mm.quiet C.limits; rwa [sp] at this
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  have x : Safe oneOne c ∧ ∀ k c', Tick oneOne c k c' → k = 1 ∧ Entry (fun r => void.Between r ∧ Keeps c.p.ram r) c' := by
    refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
    subst ht
    have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
      (fun _ _ => rfl) trivial
    have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
    have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
    have body := stone_body C start sp toV (c := (Mach.run 5 t).core) head.here q5 (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact mm) (by rw [ram5]; exact hst) (by rw [ram5]; exact n)
      hj (by rw [ram5]; exact T)
    rw [ram5] at body
    intro j hcl
    rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨i, hi, s, a, _, mem, two, same, w⟩
    · exact Or.inl stop
    · refine Or.inr ⟨i, hi, s, a, ⟨⟨mem, two, by rw [same _ (by decide)]; exact he.ram.decimal⟩, w⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [same _ (by decide)]; exact he.frame.saved.1
      · rw [same _ (by decide)]; exact he.frame.saved.2.1
      · rw [same _ (by decide)]; exact he.frame.saved.2.2
      · have := VS.sub_sound low (mem.glob 0x778)
        simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
        obtain ⟨i, hi, e⟩ := this
        rw [← e, UInt8.lt_iff_toNat_lt]
        simp; omega
  exact fun k c' t => ⟨(x.2 k c' t).1, (x.2 k c' t).2.ram.2.1 S, (x.2 k c' t).2.ram.2.2⟩

#print axioms stone_tick
end Smb.Level.Surface.Stone
