import Smb.Level.Play.Drawing
import Smb.Level.Play.Sinks
import Smb.Level.Play.Steps

/-!
# A frame keeps the cells that the loader has drawn

`Drawing.Frame`: the second half of a frame, from the enemies on, checked in `W` with the cells followed (one run of the solver). `Drawing.Frame.tick`: with the check of a first half in an area `A` (`Area.Heads`), a tick from `$8082`
has `Keeps`, and `W`'s memory condition holds behind it. `quiet`: cells that have to have given values in front of the frame, which it keeps up to the loader's turn (that no block bounces, say).
Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level

namespace Drawing
variable (D : Drawing)

/-- What is followed besides. -/
def with_ (quiet : Cells) (m : Follow) : Follow := { held := D.held ++ m.held, loose := (quiet ++ D.soft) ++ m.loose }

/-- **The second half of a frame.** -/
structure Frame (W : Area) where
  quiet : Cells
  /-- What the first half knows of the start besides. -/
  base : List UInt16
  /-- What the second half follows besides. -/
  way : Follow
  /-- The states at the enemies. -/
  mids : List Box
  turn : D.Turn W
  lim : W.limitsOk = true
  ext : ∀ i, i < W.ext.size → ProcSpec W.spec V W.rels W.G W.Base W.ext[i]!
  low : (gAt W.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true
  hint : String
  check : W.tripOk hint none none (D.with_ quiet way) [(.must, D.cut W, D.with_ quiet way)] mids [] = true

variable {D}
namespace Frame
variable {W A : Area} (F : D.Frame W) {r s x y : Ram} {m : Follow} {js : List (Station A)} {st : Cells} {c : Plan.Core}

def lift (j : Station A) : Station A := (j.1, j.2.1, D.with_ F.quiet j.2.2)
def cells : List UInt16 := D.held ++ (F.quiet ++ D.soft).map (·.1)
/-- The cells known at the start. -/
def firsts : List UInt16 := F.base ++ F.cells
def tail : List (Station W) := [(.must, D.turnJ F.turn, D.with_ F.quiet F.way)]

variable {F}
theorem _root_.Smb.Level.Play.Drawing.Same.trans {z : Ram} (h : D.Same x y) (k : D.Same y z) : D.Same x z :=
  ⟨fun a ha => (k.1 a ha).trans (h.1 a ha), fun d hd => (k.2 d hd).elim (fun e => by rw [e]; exact h.2 d hd) .inr⟩
variable (F) in
theorem same_of (h : ∀ a ∈ F.cells, s a = r a) : D.Same r s :=
  ⟨fun a ha => h a (List.mem_append_left _ ha), fun d hd => .inl (h _ (List.mem_append_right _ (List.mem_map.2 ⟨d, List.mem_append_right _ hd, rfl⟩)))⟩
theorem still_same {quiet : Cells} (h : (D.with_ quiet m).Still x y) : D.Same x y :=
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha), fun d hd => h.2 d (List.mem_append_left _ (List.mem_append_right _ hd))⟩
theorem still_less {quiet : Cells} (h : (D.with_ quiet m).Still x y) : m.Still x y := ⟨fun a ha => h.1 a (List.mem_append_right _ ha), fun d hd => h.2 d (List.mem_append_right _ hd)⟩

variable (F) in
theorem needs_lift : ∀ {m : Follow} {js : List (Station A)} {r : Ram}, Needs2 m js r → Needs2 (D.with_ F.quiet m) (js.map F.lift) r
  | _, [], _, _ => trivial
  | _, _ :: _, _, ⟨n, k⟩ => ⟨fun e => needs_lift (n e), fun a h => ⟨(k a (still_less h)).1, fun b e => needs_lift ((k a (still_less h)).2 b e)⟩⟩

/-- No cut of the first half writes them. -/
theorem trip_same {g e : Bool} (hj : ∀ j ∈ js, ∀ x y, j.2.1.eff x y → D.Same x y) (t : Trip g e (D.with_ F.quiet m) (effs2 (js.map F.lift)) r s) : D.Same r s := by
  refine Trip.inv (D.Same r) (fun m' h x y k q => ?_) (fun j h x y ef q => ?_) t (F.same_of fun _ _ => rfl)
  · have : ∃ m0, m' = D.with_ F.quiet m0 := by
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, rfl⟩
      · simp only [effs2, List.map_map, List.mem_map, Function.comp] at h
        obtain ⟨j, _, rfl⟩ := h
        exact ⟨_, rfl⟩
    obtain ⟨m0, rfl⟩ := this
    exact q.trans (still_same k)
  · simp only [effs2, List.map_map, List.mem_map, Function.comp] at h
    obtain ⟨j', hj', rfl⟩ := h
    exact q.trans (hj j' hj' x y ef)

/-- A state of `A` is one of `W`, if the memory is. -/
theorem fit_in {b : Box} (f : A.Fit b c) (m : W.Mem c.p.ram) : W.Fit b c := ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩

variable (F) in
theorem rest {b : Box} (hb : b ∈ F.mids) (f : W.Fit b c) (n : ¬ D.AtEnd c.p.ram) :
    Thru W.spec [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ W.Mem c'.p.ram ∧ (c'.p.ram 0x340 = 0 ∨ c'.p.ram 0x773 = 6) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      D.Keeps c.p.ram c'.p.ram := by
  have t := Thru.drop (Area.trip F.lim F.ext F.tail none (D.with_ F.quiet F.way) F.mids [] F.check (.inl ⟨hb, rfl⟩) f
    (Needs2.cons (fun h => nomatch h) fun a h => ⟨F.turn.end_same (still_same h) n, fun _ _ => trivial⟩))
  refine t.mono fun c' t => ?_
  cases t with
  | done a b d e s t =>
    refine ⟨a, b, d, e, s, ?_⟩
    obtain ⟨u, v, h1, h2, t⟩ := t.must
    exact F.turn.keeps_same h2 (still_same h1) (still_same t.2)
  | fit l e => cases e

variable (F) in
/-- **The handler run.** -/
theorem body (C : A.Heads F.firsts st (0xAEF6, F.mids) (D.with_ F.quiet m) (js.map F.lift)) (start : A.startOk F.firsts = true) (sp : A.spec = W.spec) (toW : ∀ {r}, A.Mem r → W.Mem r) (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : A.Mem c.p.ram) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : Needs2 m js c.p.ram)
    (hj : ∀ j ∈ js, ∀ x y, j.2.1.eff x y → D.Same x y) (more : ¬ D.AtEnd c.p.ram) :
    Thru W.spec [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ W.Mem c'.p.ram ∧ (c'.p.ram 0x340 = 0 ∨ c'.p.ram 0x773 = 6) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      D.Keeps c.p.ram c'.p.ram := by
  have wi := C.within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  have s1 := A.start start h hf h2 mm
  rw [sp] at s1
  refine s1.bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ F.firsts) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have w0 {a : UInt16} (ha : a ∈ saved) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_left _ ha)
  have k : D.Same c.p.ram c1.p.ram := F.same_of fun a ha => w1 (List.mem_append_right _ ha)
  have s2 := C.run R.here R.flags R.mem R.empty R.first (fun d hd => by rw [w1 (wi _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))]; exact hst d hd)
    ((F.needs_lift n).after (.of_same fun a ha => w1 (wi a (List.mem_append_left _ ha))))
  rw [sp] at s2
  refine s2.bind fun c2 X => ?_
  cases X with
  | halted t =>
    exact Thru.here t.here.bad (by have := t.mem.quiet C.limits; rwa [sp] at this)
      ⟨t.here, t.flags, toW t.mem, t.two, fun a ha => (t.same a ha).trans (w0 ha), F.turn.still (k.trans (trip_same hj t.rel))⟩
  | there box same t =>
    obtain ⟨b, hb, f⟩ := box
    have k2 := k.trans (trip_same hj t)
    exact (F.rest hb (fit_in f (toW f.mem)) (F.turn.end_same k2 more)).mono fun c' ⟨a, b, d, e, s, w⟩ =>
      ⟨a, b, d, e, fun i hi => (s i hi).trans ((same i hi).trans (w0 hi)), F.turn.keeps_same w k2 (F.same_of fun _ _ => rfl)⟩

variable (F) in
/-- **The tick.** -/
theorem tick (C : A.Heads F.firsts st (0xAEF6, F.mids) (D.with_ F.quiet m) (js.map F.lift)) (start : A.startOk F.firsts = true) (sp : A.spec = W.spec) (toW : ∀ {r}, A.Mem r → W.Mem r)
    (he : Entry A.Between c) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : Needs2 m js c.p.ram)
    (hj : ∀ j ∈ js, ∀ x y, j.2.1.eff x y → D.Same x y) (more : ¬ D.AtEnd c.p.ram) :
    ∀ k c', Tick W.spec c k c' → k = 1 ∧ D.Keeps c.p.ram c'.p.ram ∧ W.Mem c'.p.ram := by
  have quiet : W.spec.out c.p.ram = false := by have := he.ram.mem.quiet C.limits; rwa [sp] at this
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  have x : Safe W.spec c ∧ ∀ k c', Tick W.spec c k c' → k = 1 ∧ Entry (fun r => W.Between r ∧ D.Keeps c.p.ram r) c' := by
    refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
    subst ht
    have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
      (fun _ _ => rfl) trivial
    have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
    have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
    have body := F.body C start sp toW (c := (Mach.run 5 t).core) head.here q5 (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact he.ram.mem) (by rw [ram5]; exact hst) (by rw [ram5]; exact n)
      hj (by rw [ram5]; exact more)
    rw [ram5] at body
    intro j hcl
    rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨i, hi, s, a, _, mem, two, same, w⟩
    · exact Or.inl stop
    · refine Or.inr ⟨i, hi, s, a, ⟨⟨mem, two, by rw [same _ (by decide)]; exact he.ram.decimal⟩, w⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [same _ (by decide)]; exact he.frame.saved.1
      · rw [same _ (by decide)]; exact he.frame.saved.2.1
      · rw [same _ (by decide)]; exact he.frame.saved.2.2
      · have := VS.sub_sound F.low (mem.glob 0x778)
        simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
        obtain ⟨i, hi, e⟩ := this
        rw [← e, UInt8.lt_iff_toNat_lt]
        simp; omega
  exact fun k c' t => ⟨(x.2 k c' t).1, (x.2 k c' t).2.ram.2, (x.2 k c' t).2.ram.1.mem⟩
end Frame
end Drawing

#print axioms Drawing.Frame.tick
end Smb.Level.Play
