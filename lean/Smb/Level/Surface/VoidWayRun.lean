import Smb.Level.Play.HeadRun
import Smb.Level.Surface.VoidWayHolds
import Smb.Level.Surface.VoidLoad
import Smb.Level.Surface.VoidTail

/-!
# A frame whose first half is checked in one area and whose second half is that of `void`

`Ways.ticks`: the first half in `A`, up to the enemies; there `A.Mem` gives `void.Mem`, and `void_tail` does the rest. The frame keeps `Voided`.
-/
namespace Smb.Level.Surface.Void
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed

theorem no_more : void.loadKeeps [] = true := by native_decide
def loadV : Joint void := loadJointIn void limits Bed.Tail need loads [] no_more
def tail : List (Station void) := [(.must, loadV, way)]
theorem void_ext : ∀ i, i < void.ext.size → ProcSpec void.spec V void.rels void.G void.Base void.ext[i]! := Loads.spec loads one_ext

/-- The loader's column does not move before its turn. -/
def Stays (r s : Ram) : Prop := s 0x725 = r 0x725 ∧ s 0x726 = r 0x726
theorem Stays.tail {r s : Ram} (h : Stays r s) (t : Bed.Tail r) : Bed.Tail s := by unfold Bed.Tail; rw [h.1, h.2]; exact t

/-- **The second half**, from the enemies to the end of the handler. -/
theorem void_rest {c : Plan.Core} {y : Box} (hy : y ∈ lastRoam) (f : void.Fit y c) (T : Bed.Tail c.p.ram) :
    Thru oneOne [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ void.Mem c'.p.ram ∧ (c'.p.ram 0x340 = 0 ∨ c'.p.ram 0x773 = 6) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  have t := Thru.drop (Area.trip limits void_ext tail none way lastRoam [] void_tail (.inl ⟨hy, rfl⟩) f
    (Needs2.cons (fun h => nomatch h) fun a h => ⟨Stays.tail ⟨h.1 _ (by simp [way, column]), h.1 _ (by simp [way, column])⟩ T, fun _ _ => trivial⟩))
  rw [void_spec] at t
  refine t.mono fun c' t => ?_
  cases t with
  | done a b d e s _ => exact ⟨a, b, d, e, s⟩
  | fit l e => cases e

/-- A state of `A` is one of `void`, if the memory is. -/
theorem fit_void {A : Area} {y : Box} {c : Plan.Core} (f : A.Fit y c) (m : void.Mem c.p.ram) : void.Fit y c :=
  ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩

variable {A : Area} {m : Follow} {js : List (Station A)} {st : Cells} {c : Plan.Core}

/-- **The handler run.** -/
theorem ways_body (C : A.Heads firsts st (0xAEF6, lastRoam) m js) (start : A.startOk firsts = true) (sp : A.spec = oneOne) (toV : ∀ {r}, A.Mem r → void.Mem r) (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : A.Mem c.p.ram) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : Needs2 m js c.p.ram)
    (col : ∀ {x s}, Trip false true m (effs2 js) x s → Stays x s) (T : Bed.Tail c.p.ram) :
    Thru oneOne [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ void.Mem c'.p.ram ∧ (c'.p.ram 0x340 = 0 ∨ c'.p.ram 0x773 = 6) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  have wi := C.within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  have s1 := A.start start h hf h2 mm
  rw [sp] at s1
  refine s1.bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ firsts) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have w0 {a : UInt16} (ha : a ∈ saved) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_left _ ha)
  have s2 := C.run R.here R.flags R.mem R.empty R.first (fun d hd => by rw [w1 (wi _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))]; exact hst d hd)
    (n.after (.of_same fun a ha => w1 (wi a (List.mem_append_left _ ha))))
  rw [sp] at s2
  refine s2.bind fun c2 H => ?_
  cases H with
  | halted t =>
    exact Thru.here t.here.bad (by have := t.mem.quiet C.limits; rwa [sp] at this) ⟨t.here, t.flags, toV t.mem, t.two, fun a ha => (t.same a ha).trans (w0 ha)⟩
  | there box same t =>
    obtain ⟨y, hy, f⟩ := box
    have k : Stays c.p.ram c1.p.ram := ⟨w1 (by decide), w1 (by decide)⟩
    exact (void_rest hy (fit_void f (toV f.mem)) ((col t).tail (k.tail T))).mono fun c' ⟨a, b, d, e, s⟩ => ⟨a, b, d, e, fun i hi => (s i hi).trans ((same i hi).trans (w0 hi))⟩

/-- **The tick.** -/
theorem ways_tick (C : A.Heads firsts st (0xAEF6, lastRoam) m js) (start : A.startOk firsts = true) (sp : A.spec = oneOne) (toV : ∀ {r}, A.Mem r → void.Mem r) (he : Entry last.Between c)
    (mm : A.Mem c.p.ram) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : Needs2 m js c.p.ram)
    (col : ∀ {x s}, Trip false true m (effs2 js) x s → Stays x s) (T : Bed.Tail c.p.ram) :
    ∀ k c', Tick oneOne c k c' → k = 1 ∧ Voided c'.p.ram := by
  have quiet : oneOne.out c.p.ram = false := by have := mm.quiet C.limits; rwa [sp] at this
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  have x : Safe oneOne c ∧ ∀ k c', Tick oneOne c k c' → k = 1 ∧ Entry void.Between c' := by
    refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
    subst ht
    have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
      (fun _ _ => rfl) trivial
    have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
    have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
    have body := ways_body C start sp toV (c := (Mach.run 5 t).core) head.here q5 (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact mm) (by rw [ram5]; exact hst) (by rw [ram5]; exact n)
      col (by rw [ram5]; exact T)
    rw [ram5] at body
    intro j hcl
    rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨i, hi, s, a, _, mem, two, same⟩
    · exact Or.inl stop
    · refine Or.inr ⟨i, hi, s, a, ⟨mem, two, by rw [same _ (by decide)]; exact he.ram.decimal⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [same _ (by decide)]; exact he.frame.saved.1
      · rw [same _ (by decide)]; exact he.frame.saved.2.1
      · rw [same _ (by decide)]; exact he.frame.saved.2.2
      · have := VS.sub_sound low (mem.glob 0x778)
        simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
        obtain ⟨i, hi, e⟩ := this
        rw [← e, UInt8.lt_iff_toNat_lt]
        simp; omega
  exact fun k c' t => ⟨(x.2 k c' t).1, (void_mem.1 (x.2 k c' t).2.ram.mem).2⟩

#print axioms ways_tick
end Smb.Level.Surface.Void
