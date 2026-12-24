import Smb.Level.Surface.SweepStep
import Smb.Level.Surface.SweepTail
import Smb.Level.Surface.VoidWayRun

/-!
# A frame keeps the four cells

`Hold`: which cells a frame check holds (`more`), what it keeps true (`soft`), and what is said of the whole (`eff`); `Hold.tick`: with the check of the first half in an area `A`, that of the second half in `void` and the
loader's turn, a tick has `eff`. It is `StoneRun` for any such list. `sweeps`: the four cells, with no tile waiting.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Void

structure Hold where
  more : List UInt16
  soft : Cells
  eff : Ram → Ram → Prop
  mids : List Box
  joint : Joint void
  hint : String

namespace Hold
variable (H : Hold) {A : Area} {r s x y : Ram} {m : Follow} {js : List (Station A)} {st : Cells} {c : Plan.Core}

def with_ (m : Follow) : Follow := { held := H.more ++ m.held, loose := H.soft ++ m.loose }
def lift (j : Station A) : Station A := (j.1, j.2.1, H.with_ j.2.2)
def firsts : List UInt16 := Void.firsts ++ (H.more ++ H.soft.map (·.1))
def tail : List (Station void) := [(.must, H.joint, H.with_ Void.way)]
/-- What a part of a frame does to them: `more` stays, `soft` stays or gets one of its values. -/
def Same (r s : Ram) : Prop := (∀ a ∈ H.more, s a = r a) ∧ ∀ d ∈ H.soft, s d.1 = r d.1 ∨ d.2.mem (s d.1) = true
/-- The cells of both. -/
def all : List UInt16 := H.more ++ H.soft.map (·.1)

/-- What the list and the checks of the second half have to satisfy. -/
structure Good : Prop where
  col : (0x725 : UInt16) ∈ H.more ∧ (0x726 : UInt16) ∈ H.more
  need : ∀ r, Bed.Tail r → H.joint.need r
  turn : ∀ r r', H.joint.eff r r' → H.eff r r'
  still : ∀ r r', H.Same r r' → H.eff r r'
  same : ∀ u x y v, H.eff x y → H.Same u x → H.Same y v → H.eff u v
  check : void.tripOk H.hint none none (H.with_ Void.way) (cuts2 H.tail) H.mids [] = true

variable {H}
theorem Same.of (h : ∀ a ∈ H.all, s a = r a) : H.Same r s := ⟨fun a ha => h a (List.mem_append_left _ ha), fun d hd => .inl (h _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))⟩
theorem still_same (h : (H.with_ m).Still x y) : H.Same x y := ⟨fun a ha => h.1 a (List.mem_append_left _ ha), fun d hd => h.2 d (List.mem_append_left _ hd)⟩
theorem still_less (h : (H.with_ m).Still x y) : m.Still x y := ⟨fun a ha => h.1 a (List.mem_append_right _ ha), fun d hd => h.2 d (List.mem_append_right _ hd)⟩
theorem Same.trans {z : Ram} (h : H.Same x y) (k : H.Same y z) : H.Same x z :=
  ⟨fun a ha => (k.1 a ha).trans (h.1 a ha), fun d hd => (k.2 d hd).elim (fun e => by rw [e]; exact h.2 d hd) .inr⟩
theorem Good.tail (G : H.Good) (k : H.Same r s) (t : Bed.Tail r) : Bed.Tail s := by unfold Bed.Tail at *; rw [k.1 _ G.col.1, k.1 _ G.col.2]; exact t

theorem needs_lift : ∀ {m : Follow} {js : List (Station A)} {r : Ram}, Needs2 m js r → Needs2 (H.with_ m) (js.map H.lift) r
  | _, [], _, _ => trivial
  | _, _ :: _, _, ⟨n, k⟩ => ⟨fun e => needs_lift (n e), fun a h => ⟨(k a (still_less h)).1, fun b e => needs_lift ((k a (still_less h)).2 b e)⟩⟩

theorem trip_same {g e : Bool} (hj : ∀ j ∈ js, ∀ x y, j.2.1.eff x y → H.Same x y) (t : Trip g e (H.with_ m) (effs2 (js.map H.lift)) r s) : H.Same r s := by
  refine Trip.inv (H.Same r) (fun m' h x y k q => ?_) (fun j h x y ef q => ?_) t (.of fun _ _ => rfl)
  · have : ∃ m0, m' = H.with_ m0 := by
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

theorem rest (G : H.Good) {y : Box} (hy : y ∈ H.mids) (f : void.Fit y c) (T : Bed.Tail c.p.ram) :
    Thru oneOne [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ void.Mem c'.p.ram ∧ (c'.p.ram 0x340 = 0 ∨ c'.p.ram 0x773 = 6) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      H.eff c.p.ram c'.p.ram := by
  have t := Thru.drop (Area.trip limits void_ext H.tail none (H.with_ Void.way) H.mids [] G.check (.inl ⟨hy, rfl⟩) f
    (Needs2.cons (fun h => nomatch h) fun a h => ⟨G.need _ (G.tail (still_same h) T), fun _ _ => trivial⟩))
  rw [void_spec] at t
  refine t.mono fun c' t => ?_
  cases t with
  | done a b d e s t =>
    refine ⟨a, b, d, e, s, ?_⟩
    obtain ⟨u, v, h1, h2, t⟩ := t.must
    exact G.same _ _ _ _ (G.turn _ _ h2) (still_same h1) (still_same t.2)
  | fit l e => cases e

/-- **The handler run.** -/
theorem body (G : H.Good) (C : A.Heads H.firsts st (0xAEF6, H.mids) (H.with_ m) (js.map H.lift)) (start : A.startOk H.firsts = true) (sp : A.spec = oneOne) (toV : ∀ {r}, A.Mem r → void.Mem r) (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : A.Mem c.p.ram) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : Needs2 m js c.p.ram)
    (hj : ∀ j ∈ js, ∀ x y, j.2.1.eff x y → H.Same x y) (T : Bed.Tail c.p.ram) :
    Thru oneOne [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ void.Mem c'.p.ram ∧ (c'.p.ram 0x340 = 0 ∨ c'.p.ram 0x773 = 6) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      H.eff c.p.ram c'.p.ram := by
  have wi := C.within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  have s1 := A.start start h hf h2 mm
  rw [sp] at s1
  refine s1.bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ H.firsts) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have w0 {a : UInt16} (ha : a ∈ saved) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_left _ ha)
  have k : H.Same c.p.ram c1.p.ram := Same.of fun a ha => w1 (List.mem_append_right _ ha)
  have s2 := C.run R.here R.flags R.mem R.empty R.first (fun d hd => by rw [w1 (wi _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))]; exact hst d hd)
    ((needs_lift n).after (.of_same fun a ha => w1 (wi a (List.mem_append_left _ ha))))
  rw [sp] at s2
  refine s2.bind fun c2 X => ?_
  cases X with
  | halted t =>
    exact Thru.here t.here.bad (by have := t.mem.quiet C.limits; rwa [sp] at this)
      ⟨t.here, t.flags, toV t.mem, t.two, fun a ha => (t.same a ha).trans (w0 ha), G.still _ _ (k.trans (trip_same hj t.rel))⟩
  | there box same t =>
    obtain ⟨y, hy, f⟩ := box
    have k2 := trip_same hj t
    exact (rest G hy (fit_void f (toV f.mem)) (G.tail k2 (G.tail k T))).mono fun c' ⟨a, b, d, e, s, w⟩ =>
      ⟨a, b, d, e, fun i hi => (s i hi).trans ((same i hi).trans (w0 hi)), G.same _ _ _ _ w (k.trans k2) (.of fun _ _ => rfl)⟩

/-- **The tick.** -/
theorem tick (G : H.Good) (C : A.Heads H.firsts st (0xAEF6, H.mids) (H.with_ m) (js.map H.lift)) (start : A.startOk H.firsts = true) (sp : A.spec = oneOne) (toV : ∀ {r}, A.Mem r → void.Mem r)
    (he : Entry last.Between c) (mm : A.Mem c.p.ram) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : Needs2 m js c.p.ram)
    (hj : ∀ j ∈ js, ∀ x y, j.2.1.eff x y → H.Same x y) (T : Bed.Tail c.p.ram) :
    ∀ k c', Tick oneOne c k c' → k = 1 ∧ H.eff c.p.ram c'.p.ram := by
  have quiet : oneOne.out c.p.ram = false := by have := mm.quiet C.limits; rwa [sp] at this
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  have x : Safe oneOne c ∧ ∀ k c', Tick oneOne c k c' → k = 1 ∧ Entry (fun r => void.Between r ∧ H.eff c.p.ram r) c' := by
    refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
    subst ht
    have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
      (fun _ _ => rfl) trivial
    have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
    have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
    have body := body G C start sp toV (c := (Mach.run 5 t).core) head.here q5 (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact mm) (by rw [ram5]; exact hst) (by rw [ram5]; exact n)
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
  exact fun k c' t => ⟨(x.2 k c' t).1, (x.2 k c' t).2.ram.2⟩
end Hold

/-! ## The four cells -/

namespace Sweep
open Map (Known)
open Tend (lastCall)
variable {r s x y : Ram}

def sweeps : Hold := ⟨more, soft, Keeps, mids, sweepJ, tailH⟩
theorem own_cells : ((List.range (lastCall + 1)).all fun i => ((Map.own i).all fun d => more.contains d.1) && (skies i).all fun d => swept.contains d.1) = true := by native_decide
theorem own_in {i : Nat} (hi : i ≤ lastCall) : (∀ d ∈ Map.own i, d.1 ∈ more) ∧ ∀ d ∈ skies i, d.1 ∈ swept := by
  have t := List.all_eq_true.1 own_cells i (List.mem_range.2 (Nat.lt_succ_of_le hi))
  simpa only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] using t
theorem Swept.same (h : Swept r) (k : sweeps.Same r s) : Swept s := fun i hi o d hd => by
  have m := (own_in hi).2 d hd
  have v := h i hi (fun d hd => by rw [← k.1 _ ((own_in hi).1 d hd)]; exact o d hd) d hd
  have e : d.2 = .set [0] := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hd
    rfl
  rcases k.2 (d.1, .set [0]) (List.mem_append_right _ (List.mem_map.2 ⟨d.1, m, rfl⟩)) with q | q
  · have q : s d.1 = r d.1 := q
    rw [q]; exact v
  · rw [e]; exact q

theorem sweeps_good : sweeps.Good where
  col := by native_decide
  need _ h := h
  turn _ _ h := h
  still _ _ k := fun S => S.same k
  same _ _ _ _ h k1 k2 := fun S => (h (S.same k1)).same k2
  check := sweep_tail
end Sweep

#print axioms Hold.tick
#print axioms Sweep.sweeps_good
end Smb.Level.Surface
