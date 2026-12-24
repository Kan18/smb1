import Smb.Level.Play.Route

/-!
# From the start of a handler run to the enemies

`Area.Heads`: the first two checks of `Area.Kinds`, to the pause test and to the boxes `last`. `Area.Heads.run`: from `$80E4`, behind the interrupt's uploads, a run ends paused, or it is at one of those boxes. So the
second half can be proved in another area, or by other means, and bound behind it.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

structure Area.Heads (A : Area) (w : List UInt16) (st : Cells) (last : UInt16 × List Box) (m : Follow) (js : List (Station A)) : Prop where
  limits : A.limitsOk = true
  gate : ∃ h, A.gateOk h w = true
  head : ∃ h, A.tripOk h (some last) none m (cuts2 js) [gateBox st] [] = true
  within : (m.cells ++ st.map (·.1)).all w.contains = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!

/-- How such a run ends. -/
inductive Area.Headed (A : Area) (last : List Box) (m : Follow) (es : List (Kind × (Ram → Ram → Prop) × Follow)) (r : Ram) (c : Plan.Core) : Prop
  | halted (ran : A.Ran (Trip true false m es) r c)
  | there (box : ∃ y ∈ last, A.Fit y c) (same : ∀ a ∈ saved, c.p.ram a = r a) (trip : Trip false true m es r c.p.ram)

variable {A : Area} {w : List UInt16} {st : Cells} {last : UInt16 × List Box} {m : Follow} {js : List (Station A)}

theorem Area.Heads.run (k : A.Heads w st last m js) {c : Plan.Core} (R : At 0x80E4 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (mem : A.Mem c.p.ram) (h1 : c.p.ram 0x340 = 0)
    (h2 : c.p.ram 0x773 = 0) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n : Needs2 m js c.p.ram) : Thru A.spec [] c (A.Headed last.2 m (effs2 js) c.p.ram) := by
  have hl := k.limits
  obtain ⟨g, hg⟩ := k.gate
  obtain ⟨h1', hh⟩ := k.head
  have wi := k.within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  have f1 : A.Fit (startBox []) c := by
    refine ⟨R.code, R.nmiOff, ⟨R.pc, R.sp, rfl, rfl, rfl, flags_mem _ hf, R.i, R.bad, fun d hd => ?_, mem.glob, fun _ _ => rfl⟩, mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · simp [VS.mem, h2]
  refine (Thru.drop (Area.trip (js := []) hl k.ext _ _ _ _ hg (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ w) : c2.p.ram a = c.p.ram a := t.2.1 a ha
  have still : m.Still c.p.ram c2.p.ram := .of_same fun a ha => w2 (wi a (List.mem_append_left _ ha))
  have f2' : A.Fit (gateBox st) c2 := by
    refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
    · rw [w2 (wi _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))]; exact hst d hd
  refine (Thru.drop (Area.trip hl k.ext _ _ _ _ _ hh (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (n.after still))).mono fun c3 T => ?_
  replace T := T.after same still
  cases T with
  | done a b d e s t => exact .halted ⟨a, b, d, e, s, t⟩
  | fit l e box s t =>
  obtain rfl := Option.some.inj e
  exact .there box s t

#print axioms Area.Heads.run
end Smb.Level.Play
