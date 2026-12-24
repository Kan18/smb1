import Smb.Level.Surface.CastleStrideState
import Smb.Level.Surface.CastlePace0
import Smb.Level.Surface.CastlePace1
import Smb.Level.Surface.CastlePace2
import Smb.Level.Surface.CastlePace3
import Smb.Level.Surface.CastlePace4
import Smb.Level.Surface.CastlePace5
import Smb.Level.Surface.CastlePace6
import Smb.Level.Surface.CastlePace7
import Smb.Level.Surface.CastleFeet0
import Smb.Level.Surface.CastleFeet1
import Smb.Level.Surface.CastleFeet2
import Smb.Level.Surface.CastleFeet3
import Smb.Level.Surface.CastleFeet4
import Smb.Level.Surface.CastleFeet5
import Smb.Level.Surface.CastleFeet6
import Smb.Level.Surface.CastleFeet7
import Smb.Level.Surface.CastleShift
import Smb.Level.Surface.CastleRest
import Smb.Level.Surface.CastleCount0
import Smb.Level.Surface.CastleCount1
import Smb.Level.Surface.CastleCount2
import Smb.Level.Surface.CastleCount3

/-! # His routine on the walk, `$B0E9` to `$B15D`: the tables put together -/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Map (Known)

/-! ## Speed and place -/

section
attribute [local irreducible] last way falls beside walkList startList

theorem pace_pre (s : Pacer) : (paceCase s).1 = noLock (setAll (s.cells [s.xa] ++ upright s.st ++ autoCells 5 1)) := by simp only [paceCase, walkCase, Bool.false_eq_true, ite_false]
theorem pace_post (s : Pacer) : (paceCase s).2 = (0x6FF, .set [s.gone]) :: (s.moved.cells [s.moved.xa] ++ upright' s.st) := by simp only [paceCase, walkCase]
theorem start_pre (s : Pacer × List UInt8) : (paceStart s).1 = noLock (setAll (s.1.cells s.2 ++ upright 0 ++ autoCells 5 1)) := by simp only [paceStart, startCase]
theorem start_post (s : Pacer × List UInt8) : (paceStart s).2 = (0x6FF, .set [s.1.gone]) :: (s.1.moved.cells [s.1.moved.xa] ++ upright' 0) := by simp only [paceStart, startCase]

attribute [local irreducible] paceCase paceStart Pacer.moved Pacer.cells upright upright' setAll noLock in
theorem pace_run {s : Pacer} {xs : List UInt8} {c : Plan.Core} (h : At 0xB0E9 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram)
    (st : (s, xs) ∈ paces) (pre : ∀ d ∈ s.cells xs ++ upright s.st ++ autoCells 5 1, d.1 ≠ 0x723 → d.2.mem (c.p.ram d.1) = true) :
    Thru last.spec (0xB14C :: V) c fun c' => last.Across 0xB14C 0xF5 walkRanges c.p.ram c' ∧ Known ((0x6FF, .set [s.gone]) :: (s.moved.cells [s.moved.xa] ++ upright' s.st)) c'.p.ram := by
  rcases List.mem_append.1 st with st | st
  · obtain ⟨s', hs, e⟩ := List.mem_map.1 st
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨k, hk, hm⟩ := part_mem hs 8 (by decide)
    have go (ok : paceOk ((walkPart k).map paceCase) = true) := Area.casesAt ok (List.mem_map.2 ⟨s', hm, rfl⟩) h fl
      (by rw [pace_pre]; exact fit_noLock pre) m
    rw [pace_post] at go
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact go pace_table0
    · exact go pace_table1
    · exact go pace_table2
    · exact go pace_table3
    · exact go pace_table4
    · exact go pace_table5
    · exact go pace_table6
    · exact go pace_table7
  · have z : s.st = 0 := by
      have := List.all_eq_true.1 startFace_ok _ st
      simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
    have go := Area.casesAt start_pace (List.mem_map.2 ⟨(s, xs), st, rfl⟩) h fl (by rw [start_pre]; rw [z] at pre; exact fit_noLock pre) m
    rw [start_post] at go
    rw [z]; exact go

/-! ## The first stretch: speed, place and height -/

theorem ups_mem {a b : Nat} {v : UInt8} (h1 : a ≤ v.toNat) (h2 : v.toNat ≤ b) : v ∈ ups a b :=
  List.mem_map.2 ⟨v.toNat - a, List.mem_range.2 (by omega), by rw [show a + (v.toNat - a) = v.toNat by omega]; exact UInt8.ofNat_toNat⟩
theorem ups_fit {a b : Nat} {v : UInt8} (h1 : a ≤ v.toNat) (h2 : v.toNat ≤ b) : (VS.set (ups a b)).mem v = true := by
  simpa [VS.mem] using ups_mem h1 h2

theorem fall_fact {f : Fall} (h : f ∈ falls) : f.y < 0xB0 ∧ 0xA0 ≤ f.y ∧ f.w ≤ 4 ∧ ∀ t ∈ f.next, t ∈ falls ∨ (0xB0 ≤ t.y ∧ t.y ≤ 0xB4 ∧ t.w ≤ 5) := by
  have := falls_closed
  simp only [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.2 f h
  simpa [and_assoc] using this

/-- In front of the scroll. -/
structure Mid (s : Pacer) (a b : Ram) : Prop where
  cells : Known (s.moved.cells [s.moved.xa]) b
  step : b 0x6FF = s.gone
  body : Known bodyCells b
  height : (s.st = 0 ∧ b 0xCE = a 0xCE ∧ b 0x9F = 0 ∧ b 0x433 = a 0x433) ∨
    (s.st = 2 ∧ ∃ f f' : Fall, f ∈ falls ∧ (s.px = 0x6D → ∃ n, (s, n) ∈ beside ∧ f ∈ layer n) ∧ 0x6D ≤ s.px ∧ f' ∈ f.next ∧ a 0x70A = f.g ∧
      b 0xCE = f'.y ∧ b 0x9F = f'.w ∧ b 0x433 = f'.f)
  pull : b 0x70A = a 0x70A

theorem st_cell {s : Pacer} {xs : List UInt8} {r : Ram} (h : Known (s.cells xs) r) : r 0x1D = s.st.toUInt8 := one_of h (by simp [Pacer.cells])

theorem anywhere_of {s : Pacer} {xs : List UInt8} {r : Ram} (w : Walking s xs r) (m : last.Mem r) : Known anywhere r := by
  obtain ⟨-, -, v1, -, -, -, -, -, md, -⟩ := walk_fact w.state
  have b := w.body
  have k := w.cells
  obtain ⟨g1, g2, -⟩ := glob0 m
  have f33 : r 0x33 = s.face := one_of k (by simp [Pacer.cells])
  have f45 : r 0x45 = s.md := one_of k (by simp [Pacer.cells])
  have f57 : r 0x57 = s.v := one_of k (by simp [Pacer.cells])
  have f6D : r 0x6D = 0x0C := one_of k (by simp [Pacer.cells])
  have fB5 : r 0xB5 = 1 := one_of k (by simp [Pacer.cells])
  intro d hd
  simp only [anywhere, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show (VS.set [1, 2]).mem (r 0x33) = true
    rw [f33]; rcases face_of w.state with e | e <;> rw [e] <;> decide
  · show (VS.set [1, 2]).mem (r 0x45) = true
    rw [f45]; rcases md with e | e <;> rw [e] <;> decide
  · show (upTo 0 0x19).mem (r 0x57) = true
    rw [f57]; exact small v1
  · exact one_mem f6D
  · exact one_mem fB5
  · exact b _ (by simp [bodyCells])
  · exact b _ (by simp [bodyCells])
  · exact b _ (by simp [bodyCells])
  · exact b _ (by simp [bodyCells])
  · exact b _ (by simp [bodyCells])
  · exact b _ (by simp [bodyCells])
  · exact one_mem g1
  · exact one_mem g2

/-- `$CE`, `$9F` between two frames. -/
theorem high_of {s : Pacer} {r : Ram} (h : Height s r) : 0xA0 ≤ (r 0xCE).toNat ∧ (r 0xCE).toNat ≤ 0xB0 ∧ (r 0x9F).toNat ≤ 4 ∧
    ((s.st = 0 ∧ (r 0xCE = 0xA0 ∨ r 0xCE = 0xB0) ∧ r 0x9F = 0) ∨ (s.st = 2 ∧ (r 0xCE).toNat ≤ 0xAF)) := by
  cases h with
  | block a b c d e => rw [c, d]; exact ⟨by decide, by decide, by decide, .inl ⟨a, .inl rfl, rfl⟩⟩
  | ground a b c d => rw [c, d]; exact ⟨by decide, by decide, by decide, .inl ⟨a, .inr rfl, rfl⟩⟩
  | air f a b c d e =>
    obtain ⟨x, y, z, -⟩ := fall_fact c
    have x := UInt8.lt_iff_toNat_lt.1 x
    have y := UInt8.le_iff_toNat_le.1 y
    have z := UInt8.le_iff_toNat_le.1 z
    simp only [UInt8.reduceToNat] at x y z
    rw [d, e]
    exact ⟨y, by omega, z, .inr ⟨a, by omega⟩⟩

theorem first_run {s : Pacer} {xs : List UInt8} {c : Plan.Core} (h : At 0xB0E9 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram)
    (auto : Known (autoCells 5 1) c.p.ram) (w : Walking s xs c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB14C 0xF5 walkRanges c.p.ram c' ∧ Mid s c.p.ram c'.p.ram := by
  have any := anywhere_of w m
  have b := w.body
  obtain ⟨g1, g2, -, g3⟩ := glob0 m
  obtain ⟨y1, y2, y3, y4⟩ := high_of w.height
  have t1 := pace_run h fl m w.state (by
    intro d hd n
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · exact w.cells d hd
      · simp only [upright, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (if s.st = 0 then VS.set [0xA0, 0xB0] else upTo 0xA0 0xAF).mem (c.p.ram 0xCE) = true
          rcases y4 with ⟨z, y, _⟩ | ⟨z, y⟩
          · rw [ite_eq_left z]; rcases y with y | y <;> rw [y] <;> decide
          · rw [ite_eq_right (by omega)]; exact ups_fit y1 y
        · show (if s.st = 0 then VS.set [0] else upTo 0 5).mem (c.p.ram 0x9F) = true
          rcases y4 with ⟨z, _, y⟩ | ⟨z, y⟩
          · rw [ite_eq_left z, y]; decide
          · rw [ite_eq_right (by omega)]; exact ups_fit (Nat.zero_le _) (by omega)
        · exact b _ (by simp [bodyCells])
        · exact b _ (by simp [bodyCells])
        · exact absurd rfl n
        · exact b _ (by simp [bodyCells])
        · exact b _ (by simp [bodyCells])
        · exact b _ (by simp [bodyCells])
        · exact b _ (by simp [bodyCells])
        · exact one_mem g1
        · exact one_mem g2
    · exact auto d hd)
  have st0 := st_cell w.cells
  have pre {l : Cells} (hl : Known l c.p.ram) : ∀ d ∈ setAll (anywhere ++ l ++ autoCells 5 1), d.2.mem (c.p.ram d.1) = true := by
    refine fit_setAll fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · exact any d hd
      · exact hl d hd
    · exact auto d hd
  have t2 := Area.casesAt pull_table (List.mem_singleton.2 rfl) h fl (pre (l := [(0x1D, .set [0, 2]), (0xCE, .set (ups 0xA0 0xB0)), (0x9F, .set (ups 0 5))]) (by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · show (VS.set [0, 2]).mem (c.p.ram 0x1D) = true
      rw [st0]; rcases y4 with ⟨z, _⟩ | ⟨z, _⟩ <;> rw [z] <;> decide
    · exact ups_fit y1 y2
    · show (VS.set (ups 0 5)).mem (c.p.ram 0x9F) = true
      exact ups_fit (Nat.zero_le _) (by omega))) m
  have t12 := t1.both t2 List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc
  have fin {c' : Plan.Core} (q : last.Across 0xB14C 0xF5 walkRanges c.p.ram c')
      (k : Known ((0x6FF, .set [s.gone]) :: (s.moved.cells [s.moved.xa] ++ upright' s.st)) c'.p.ram) (p : last.Across 0xB14C 0xF5 pullRanges c.p.ram c')
      (hh : (s.st = 0 ∧ c'.p.ram 0xCE = c.p.ram 0xCE ∧ c'.p.ram 0x9F = 0 ∧ c'.p.ram 0x433 = c.p.ram 0x433) ∨
        (s.st = 2 ∧ ∃ f f' : Fall, f ∈ falls ∧ (s.px = 0x6D → ∃ n, (s, n) ∈ beside ∧ f ∈ layer n) ∧ 0x6D ≤ s.px ∧ f' ∈ f.next ∧ c.p.ram 0x70A = f.g ∧
          c'.p.ram 0xCE = f'.y ∧ c'.p.ram 0x9F = f'.w ∧ c'.p.ram 0x433 = f'.f)) : Mid s c.p.ram c'.p.ram := by
    refine ⟨fun d hd => k d (List.mem_cons_of_mem _ (List.mem_append_left _ hd)), one_of k List.mem_cons_self, fun d hd => ?_, hh, p.same _ (by decide) (by decide)⟩
    have u {a : UInt16} {v : VS} (h : (a, v) ∈ ([(0x490, .set [0xFF]), (0x783, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])] : Cells)) : v.mem (c'.p.ram a) = true :=
      k (a, v) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h)))
    simp only [bodyCells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact u (by simp)
    · show (VS.set [0]).mem (c'.p.ram 0x70B) = true
      rw [q.same _ (by decide) (by decide)]; exact b (0x70B, .set [0]) (by simp [bodyCells])
    · show (VS.set [1]).mem (c'.p.ram 0x74E) = true
      rw [q.same _ (by decide) (by decide)]; exact b (0x74E, .set [1]) (by simp [bodyCells])
    · exact u (by simp)
    · exact u (by simp)
    · exact u (by simp)
  have flat {y : UInt8} (z : s.st = 0) (e1 : c.p.ram 0xCE = y) (e2 : c.p.ram 0x9F = 0) (hy : y = 0xA0 ∨ y = 0xB0) :
      Thru last.spec V c fun c' => last.Across 0xB14C 0xF5 walkRanges c.p.ram c' ∧ Mid s c.p.ram c'.p.ram := by
    have t3 := Area.casesAt flat_table (q := flatCase y) (by rcases hy with rfl | rfl; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) h fl (pre (l := [(0x1D, .set [0]), (0xCE, .set [y]), (0x9F, .set [0])]) (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact one_mem (by rw [st0, z]; rfl)
      · exact one_mem e1
      · exact one_mem e2)) m
    refine ((t12.both t3 List.mem_cons_self (fun _ h => h.1.1.here.pc) fun _ h => h.1.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨⟨⟨q, k⟩, p, _⟩, r, _⟩
    exact ⟨q, fin q k p (.inl ⟨z, r.same _ (by decide) (by decide), (r.same _ (by decide) (by decide)).trans e2, r.same _ (by decide) (by decide)⟩)⟩
  cases w.height with
  | block a _ e1 e2 _ => exact flat a e1 e2 (.inl rfl)
  | ground a _ e1 e2 => exact flat a e1 e2 (.inr rfl)
  | air f a px hf e1 e2 e3 e4 near =>
    have t3 := Area.casesAt fall_table (List.mem_map.2 ⟨f, hf, rfl⟩) h fl
      (pre (l := [(0x1D, .set [2]), (0xCE, .set [f.y]), (0x9F, .set [f.w]), (0x433, .set [f.f]), (0x70A, .set [f.g])]) (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact one_mem (by rw [st0, a]; rfl)
      · exact one_mem e1
      · exact one_mem e2
      · exact one_mem e3
      · exact one_mem e4)) m
    refine ((t12.both t3 List.mem_cons_self (fun _ h => h.1.1.here.pc) fun _ h => h.1.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨⟨⟨q, k⟩, p, _⟩, _, r⟩
    refine ⟨q, fin q k p (.inr ⟨a, f, ?_⟩)⟩
    have r1 := r (0xCE, .set (f.next.map (·.y))) List.mem_cons_self
    have r2 := r (0x9F, _) (List.mem_cons_of_mem _ List.mem_cons_self)
    have r3 := r (0x433, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_eraseDups, List.mem_map] at r1 r2 r3
    obtain ⟨f', hf', e⟩ := r1
    have eq : ∀ t ∈ f.next, t.w = f'.w ∧ t.f = f'.f := by
      intro t ht
      simp only [Fall.next, List.mem_cons, List.not_mem_nil, or_false] at ht hf'
      rcases ht with rfl | rfl <;> rcases hf' with rfl | rfl <;> exact ⟨rfl, rfl⟩
    obtain ⟨t2, h2, e'2⟩ := r2
    obtain ⟨t3, h3, e'3⟩ := r3
    exact ⟨f', hf, near, px, hf', e4, e.symm, by rw [← e'2, (eq t2 h2).1], by rw [← e'3, (eq t3 h3).2]⟩

/-! ## The scroll -/

theorem block_ok : (edges.all fun n => blocks.any fun b => decide (b.1 ≤ n) && (blockCells b).all fun e => (edgeCells n).any fun d => d.1 == e.1 && d.2.sub e.2) = true := by
  native_decide

/-- The screen moves by no more than his step, `$6FF`, and `$73D` counts the pixels. -/
def Shifted (n : Nat) (a b : Ram) : Prop :=
  ∃ u, Known (edgeCells (n + u)) b ∧ u ≤ (a 0x6FF).toNat ∧ (b 0x73D).toNat = (a 0x73D).toNat + u

theorem shift_wide {i : UInt16} (h : inRanges shiftRanges i = false) : inRanges edgeRanges i = false := by
  simp only [shiftRanges, inRanges, List.any_append, Bool.or_eq_false_iff] at h ⊢; exact h.1

attribute [local irreducible] restCase shiftCase countCase hisCells clear edgeCells blockCells setAll in
theorem still_run {n : Nat} (hn : n ∈ edges) {c : Plan.Core} (h : At 0xB14C 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram)
    (auto : Known (autoCells 5 1) c.p.ram) (e : Known (edgeCells n) c.p.ram) (his : ∀ px, c.p.ram 0x86 ∈ px → Known (hisCells px) c.p.ram)
    (x1 : 0x6B ≤ (c.p.ram 0x86).toNat) (x2 : (c.p.ram 0x86).toNat ≤ 0xC4) (x3 : n + 0x22 ≤ 0xC00 + (c.p.ram 0x86).toNat)
    {l : Cells} (hl : l ∈ stills ∨ l ∈ lockedCells) (k : Known l c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15A 0xF5 edgeRanges c.p.ram c' := by
  obtain ⟨b, hb, hk⟩ := List.any_eq_true.1 (List.all_eq_true.1 block_ok n hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hk
  have px : c.p.ram 0x86 ∈ clear b.1 0 := by
    unfold clear
    exact List.mem_filter.2 ⟨ups_mem x1 x2, by have := hk.1; simp only [decide_eq_true_eq]; omega⟩
  have pre : ∀ d ∈ (restCase b l).1, d.2.mem (c.p.ram d.1) = true := by
    unfold restCase
    refine fit_setAll fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · rcases List.mem_append.1 hd with hd | hd
        · exact his _ px d hd
        · obtain ⟨d', hd', e1, e2⟩ := hk.2 d hd
          rw [← e1]; exact VS.sub_sound e2 (e d' hd')
      · exact k d hd
    · exact auto d hd
  rcases hl with hl | hl
  · exact (Area.cases rest_table (List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨l, hl, rfl⟩⟩) h fl pre m).mono fun _ h => h.1
  · exact (Area.cases locked_table (List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨l, hl, rfl⟩⟩) h fl pre m).mono fun _ h => h.1

theorem shift_post (n : Nat) (t : Turn) : (shiftCase n t).2 = edgeCells (n + t.by_) := rfl
theorem count_post (n : Nat) (t : Turn) : (countCase n t).2 = [(0x73D, .set [(n + t.by_).toUInt8])] := rfl

attribute [local irreducible] restCase shiftCase countCase hisCells clear edgeCells blockCells setAll in
theorem turn_run {n : Nat} (hn : n ∈ edges) {c : Plan.Core} (h : At 0xB14C 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram)
    (auto : Known (autoCells 5 1) c.p.ram) (e : Known (edgeCells n) c.p.ram) (his : ∀ px, c.p.ram 0x86 ∈ px → Known (hisCells px) c.p.ram)
    (x1 : 0x6B ≤ (c.p.ram 0x86).toNat) (x2 : (c.p.ram 0x86).toNat ≤ 0xC4) (x3 : n + 0x22 + (c.p.ram 0x6FF).toNat ≤ 0xC00 + (c.p.ram 0x86).toNat)
    (due : (c.p.ram 0x73D).toNat < 160) {t : Turn} (ht : t ∈ turns) (k : Known t.cells c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15A 0xF5 shiftRanges c.p.ram c' ∧ Shifted n c.p.ram c'.p.ram := by
  have st : c.p.ram 0x6FF = t.step := one_of k (by simp [Turn.cells])
  have px : c.p.ram 0x86 ∈ clear n t.step.toNat := by
    unfold clear
    exact List.mem_filter.2 ⟨ups_mem x1 x2, by rw [st] at x3; simp only [decide_eq_true_eq]; exact x3⟩
  have by_ok : t.by_ ≤ t.step.toNat ∧ t.by_ ≤ 2 := by
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  have pre1 : ∀ d ∈ (shiftCase n t).1, d.2.mem (c.p.ram d.1) = true := by
    unfold shiftCase
    refine fit_setAll fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · rcases List.mem_append.1 hd with hd | hd
        · exact his _ px d hd
        · exact e d hd
      · exact k d hd
    · exact auto d hd
  have pre2 : ∀ d ∈ (countCase (c.p.ram 0x73D).toNat t).1, d.2.mem (c.p.ram d.1) = true := by
    unfold countCase
    refine fit_setAll fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · rcases List.mem_append.1 hd with hd | hd
        · exact his _ (ups_mem x1 x2) d hd
        · exact k d hd
      · rw [List.mem_singleton.1 hd]; exact one_mem UInt8.ofNat_toNat.symm
    · exact auto d hd
  have t1 := Area.casesAt shift_table (List.mem_flatMap.2 ⟨n, hn, List.mem_map.2 ⟨t, ht, rfl⟩⟩) h fl pre1 m
  have go {j : Nat} (ok : last.casesOk footHints 0xB14C 0xB15A 0xF5 countRanges (((List.range 40).map (40 * j + ·)).flatMap fun m => turns.map (countCase m)) = true)
      (hj : 40 * j ≤ (c.p.ram 0x73D).toNat) (hj' : (c.p.ram 0x73D).toNat < 40 * j + 40) :=
    Area.casesAt ok (List.mem_flatMap.2 ⟨(c.p.ram 0x73D).toNat, List.mem_map.2 ⟨(c.p.ram 0x73D).toNat - 40 * j, List.mem_range.2 (by omega), by omega⟩,
      List.mem_map.2 ⟨t, ht, rfl⟩⟩) h fl pre2 m
  have t2 : Thru last.spec (0xB15A :: V) c fun c' => last.Across 0xB15A 0xF5 countRanges c.p.ram c' ∧
      ∀ d ∈ (countCase (c.p.ram 0x73D).toNat t).2, d.2.mem (c'.p.ram d.1) = true := by
    rcases (by omega : (c.p.ram 0x73D).toNat < 40 ∨ (40 ≤ (c.p.ram 0x73D).toNat ∧ (c.p.ram 0x73D).toNat < 80) ∨
      (80 ≤ (c.p.ram 0x73D).toNat ∧ (c.p.ram 0x73D).toNat < 120) ∨ 120 ≤ (c.p.ram 0x73D).toNat) with d | d | d | d
    · exact go count_table0 (by omega) (by omega)
    · exact go count_table1 (by omega) (by omega)
    · exact go count_table2 (by omega) (by omega)
    · exact go count_table3 (by omega) (by omega)
  refine ((t1.both t2 List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨q, p⟩, _, r⟩
  rw [shift_post] at p
  rw [count_post] at r
  refine ⟨q, t.by_, p, by rw [st]; exact by_ok.1, ?_⟩
  rw [one_of r (List.mem_singleton.2 rfl)]
  exact UInt8.toNat_ofNat_of_lt' (by have := by_ok.2; show _ < 256; omega)

theorem shift_run {n : Nat} (hn : n ∈ edges) {c : Plan.Core} (h : At 0xB14C 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram)
    (auto : Known (autoCells 5 1) c.p.ram) (e : Known (edgeCells n) c.p.ram) (his : ∀ px, c.p.ram 0x86 ∈ px → Known (hisCells px) c.p.ram)
    (x1 : 0x6B ≤ (c.p.ram 0x86).toNat) (x2 : (c.p.ram 0x86).toNat ≤ 0xC4) (x3 : n + 0x22 + (c.p.ram 0x6FF).toNat ≤ 0xC00 + (c.p.ram 0x86).toNat)
    (due : (c.p.ram 0x73D).toNat < 160) (step : c.p.ram 0x6FF = 0 ∨ c.p.ram 0x6FF = 1 ∨ c.p.ram 0x6FF = 2) :
    Thru last.spec V c fun c' => last.Across 0xB15A 0xF5 shiftRanges c.p.ram c' ∧ Shifted n c.p.ram c'.p.ram := by
  have rest {l : Cells} (hl : l ∈ stills ∨ l ∈ lockedCells) (k : Known l c.p.ram) :
      Thru last.spec V c fun c' => last.Across 0xB15A 0xF5 shiftRanges c.p.ram c' ∧ Shifted n c.p.ram c'.p.ram := by
    refine (still_run hn h fl m auto e his x1 x2 (by omega) hl k).mono fun c' q => ?_
    refine ⟨across_wider q fun _ _ => shift_wide, 0, fun d hd => ?_, Nat.zero_le _, by rw [q.same _ (by decide) (by decide)]; rfl⟩
    have a : d.1 < 0x800 ∧ inRanges edgeRanges d.1 = false := by
      simp only [Nat.add_zero, edgeCells, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; exact ⟨by decide, by decide⟩)
    rw [q.same _ a.1 a.2]; exact e d hd
  have two {a b : UInt16 × VS} (ha : a.2.mem (c.p.ram a.1) = true) (hb : b.2.mem (c.p.ram b.1) = true) : Known [a, b] c.p.ram := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> assumption
  have s012 {d : UInt8} (hd : c.p.ram 0x6FF = d) : d ∈ ([0, 1, 2] : List UInt8) := by
    rw [← hd]; rcases step with e | e | e <;> rw [e] <;> decide
  by_cases lock : c.p.ram 0x723 = 0
  rotate_left
  · refine rest (l := [(0x6FF, .set [c.p.ram 0x6FF]), (0x723, .set (ups 1 0xFF))]) (.inr (List.mem_map.2 ⟨_, s012 rfl, rfl⟩)) (two (one_mem rfl) (ups_fit (v := c.p.ram 0x723) ?_ ?_))
    · rcases Nat.eq_zero_or_pos (c.p.ram 0x723).toNat with z | z
      · exact absurd (UInt8.toNat_inj.1 z) lock
      · exact z
    · have := (c.p.ram 0x723).toNat_lt; omega
  have three {a b d : UInt16 × VS} (ha : a.2.mem (c.p.ram a.1) = true) (hb : b.2.mem (c.p.ram b.1) = true) (hd' : d.2.mem (c.p.ram d.1) = true) :
      Known [a, b, d] c.p.ram := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  by_cases mid : (c.p.ram 0x755).toNat ≤ 0x4F
  · refine rest (l := [(0x6FF, .set [c.p.ram 0x6FF]), (0x723, .set [0]), (0x755, .set (ups 0 0x4F))]) (.inl ?_)
      (three (one_mem rfl) (one_mem lock) (ups_fit (Nat.zero_le _) mid))
    exact List.mem_flatMap.2 ⟨_, s012 rfl, List.mem_map.2 ⟨[(0x723, .set [0]), (0x755, .set (ups 0 0x4F))], List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩⟩
  by_cases side : c.p.ram 0x785 = 0
  rotate_left
  · refine rest (l := [(0x6FF, .set [c.p.ram 0x6FF]), (0x723, .set [0]), (0x785, .set (ups 1 0xFF))]) (.inl ?_)
      (three (one_mem rfl) (one_mem lock) (ups_fit (v := c.p.ram 0x785) ?_ ?_))
    · exact List.mem_flatMap.2 ⟨_, s012 rfl, List.mem_map.2 ⟨[(0x723, .set [0]), (0x785, .set (ups 1 0xFF))], List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩⟩
    · rcases Nat.eq_zero_or_pos (c.p.ram 0x785).toNat with z | z
      · exact absurd (UInt8.toNat_inj.1 z) side
      · exact z
    · have := (c.p.ram 0x785).toNat_lt; omega
  have four {t : Turn} (h1 : t.lock = [0]) (h2 : c.p.ram 0x755 ∈ t.mid) (h3 : t.side = [0]) (h4 : c.p.ram 0x6FF = t.step) : Known t.cells c.p.ram := by
    intro d hd
    simp only [Turn.cells, h1, h3, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem lock
    · simpa [VS.mem] using h2
    · exact one_mem side
    · exact one_mem h4
  have top := (c.p.ram 0x755).toNat_lt
  rcases step with s0 | s1 | s2
  · refine rest (l := [(0x6FF, .set [0]), (0x723, .set [0])]) (.inl ?_) (two (one_mem s0) (one_mem lock))
    exact List.mem_flatMap.2 ⟨0, by decide, List.mem_map.2 ⟨[(0x723, .set [0])], List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩⟩
  · exact turn_run hn h fl m auto e his x1 x2 x3 due (t := ⟨[0], ups 0x50 0xFF, [0], 1, 1⟩) List.mem_cons_self (four rfl (ups_mem (by omega) (by omega)) rfl s1)
  · by_cases far : (c.p.ram 0x755).toNat ≤ 0x6F
    · exact turn_run hn h fl m auto e his x1 x2 x3 due (t := ⟨[0], ups 0x50 0x6F, [0], 2, 1⟩) (List.mem_cons_of_mem _ List.mem_cons_self)
        (four rfl (ups_mem (by omega) far) rfl s2)
    · exact turn_run hn h fl m auto e his x1 x2 x3 due (t := ⟨[0], ups 0x70 0xFF, [0], 2, 2⟩) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (four rfl (ups_mem (by omega) (by omega)) rfl s2)

/-! ## The collision -/

theorem feet_part {k : Nat} (hk : k < 8) : feetOk (feetPart k) = true := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact feet_table0
  · exact feet_table1
  · exact feet_table2
  · exact feet_table3
  · exact feet_table4
  · exact feet_table5
  · exact feet_table6
  · exact feet_table7

/-- What the collision needs, but for `$1D`, `$CE`, `$9F`. -/
def groundPre (px : UInt8) : Cells :=
  [(0x33, .set [1]), (0x57, upTo 0 0x19), (0x45, .set [1, 2]), (0x6D, .set [0x0C]), (0x86, .set [px]), (0xB5, .set [1]), (0x490, .set [0xFF]), (0x70B, .set [0]),
    (0x74E, .set [1]), (0x783, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0]), (0x716, .set [0])]

theorem foot_pre {px st : UInt8} {ys fall : List UInt8} {r : Ram} (g : Known (groundPre px) r) (wy : Known way r) (auto : Known (autoCells 5 1) r)
    (h1 : r 0x1D = st) (h2 : r 0xCE ∈ ys) (h3 : r 0x9F ∈ fall) : ∀ d ∈ footPre px st ys fall, d.2.mem (r d.1) = true := by
  refine fit_noLock fun d hd n => ?_
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · simp only [feet, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem h1
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · simpa [VS.mem] using h2
      · exact g _ (by simp [groundPre])
      · simpa [VS.mem] using h3
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · exact absurd rfl n
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
      · exact g _ (by simp [groundPre])
    · exact wy d hd
  · exact auto d hd

theorem stay_wide {i : UInt16} (h : inRanges footRanges i = false) : inRanges stayRanges i = false := by
  have h : ∀ d ∈ footRanges, (d.1 ≤ i && i ≤ d.2) = false := by simpa [inRanges] using h
  have : ∀ d ∈ stayRanges, (d.1 ≤ i && i ≤ d.2) = false := fun d hd => h d (List.mem_filter.1 hd).1
  simpa [inRanges] using this

section
variable {px : UInt8} {c : Plan.Core}
attribute [local irreducible] footPre feetPart

theorem feet_mem (hx : px ∈ footPixels) : ∃ k < 8, px ∈ feetPart k := by
  unfold feetPart; exact part_mem hx 8 (by decide)

/-- He stands behind it, at `y`. -/
def Stood (y : UInt8) (r : Ram) : Prop := r 0x1D = 0 ∧ r 0xCE = y ∧ r 0x9F = 0 ∧ r 0x433 = 0 ∧ r 0x490 = 0xFF ∧ r 0xB5 = 1 ∧ r 0x0E = 5

theorem stood_of {y : UInt8} {r : Ram} (h : Known ((0x433, .set [0]) :: footed 0 [y] [0]) r) : Stood y r :=
  ⟨one_of h (by simp [footed]), one_of h (by simp [footed]), one_of h (by simp [footed]), one_of h (by simp [footed]), one_of h (by simp [footed]),
    one_of h (by simp [footed]), one_of h (by simp [footed])⟩

theorem stand_run (hx : px ∈ footPixels) (h : At 0xB15A 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram)
    {st y' : UInt8} {ys fall : List UInt8} (pre : ∀ d ∈ footPre px st ys fall, d.2.mem (c.p.ram d.1) = true)
    (mem : (footPre px st ys fall, ((0x433, VS.set [0]) :: footed 0 [y'] [0] : Cells)) ∈ standCases px ++ landCases px) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 footRanges c.p.ram c' ∧ Stood y' c'.p.ram := by
  obtain ⟨k, hk, hm⟩ := feet_mem hx
  have ok := feet_part hk
  simp only [feetOk, Bool.and_eq_true] at ok
  exact (Area.cases ok.1 (List.mem_flatMap.2 ⟨px, hm, mem⟩) h fl pre m).mono fun c' ⟨a, b⟩ => ⟨a, stood_of b⟩

theorem stay_run (hx : px ∈ footPixels) (h : At 0xB15A 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram)
    {st : UInt8} {ys fall : List UInt8} (pre : ∀ d ∈ footPre px st ys fall, d.2.mem (c.p.ram d.1) = true)
    (mem : (footPre px st ys fall, ([(0x1D, .set [2]), (0x490, .set [0xFF])] : Cells)) ∈ stayCases px) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 stayRanges c.p.ram c' ∧ c'.p.ram 0x1D = 2 ∧ c'.p.ram 0x490 = 0xFF := by
  obtain ⟨k, hk, hm⟩ := feet_mem hx
  have ok := feet_part hk
  simp only [feetOk, Bool.and_eq_true] at ok
  exact (Area.cases ok.2 (List.mem_flatMap.2 ⟨px, hm, mem⟩) h fl pre m).mono fun c' ⟨a, b⟩ => ⟨a, one_of b (by simp), one_of b (by simp)⟩
end

/-! ## The three stretches -/

theorem walk_part {i : UInt16} (h : inRanges strideRanges i = false) : inRanges walkRanges i = false ∧ inRanges shiftRanges i = false ∧ inRanges footRanges i = false := by
  simpa [strideRanges, inRanges, List.any_append, Bool.or_eq_false_iff, and_assoc] using h

theorem across_three {c c1 c2 c3 : Plan.Core} (q1 : last.Across 0xB14C 0xF5 walkRanges c.p.ram c1) (q2 : last.Across 0xB15A 0xF5 shiftRanges c1.p.ram c2)
    (q3 : last.Across 0xB15D 0xF5 footRanges c2.p.ram c3) : last.Across 0xB15D 0xF5 strideRanges c.p.ram c3 :=
  ⟨q3.here, q3.flags, q3.mem, fun a la ha => by
    obtain ⟨h1, h2, h3⟩ := walk_part ha
    exact (q3.same a la h3).trans ((q2.same a la h2).trans (q1.same a la h1))⟩

/-- His own cells that neither the scroll nor the collision touches. -/
def lasting : List UInt16 := [0x33, 0x45, 0x57, 0x705, 0x700, 0x703, 0x6D, 0x86, 0x400, 0x70B, 0x74E, 0x783, 0x754, 0x714, 0x70A]
theorem lasting_shift : ∀ i ∈ lasting ++ [0x0E, 0x6FC, 0x1D, 0xB5, 0xCE, 0x9F, 0x433, 0x490], i < 0x800 ∧ inRanges shiftRanges i = false := by decide
theorem lasting_foot : ∀ i ∈ lasting ++ [0x71A, 0x71B, 0x71C, 0x71D, 0x73D], i < 0x800 ∧ inRanges footRanges i = false := by decide

theorem next_zero (s : Pacer) : { s.moved with st := 0 } ∈ s.next := by unfold Pacer.next; dsimp only; split <;> simp
theorem next_two {s : Pacer} (h : 0x6D ≤ s.moved.px) : { s.moved with st := 2 } ∈ s.next := by
  unfold Pacer.next; dsimp only; rw [ite_eq_right (by omega)]; simp

/-- Behind the collision, with `$1D` = `st`. -/
theorem moved_of {s : Pacer} {xs : List UInt8} {a b1 b2 b : Ram} {n u : Nat} (w : Walking s xs a) (k : Mid s a b1) (k2 : ∀ i ∈ lasting, b2 i = b1 i)
    (k3 : ∀ i ∈ lasting ++ [0x71A, 0x71B, 0x71C, 0x71D, 0x73D], b i = b2 i) (hn : n ∈ edges) (e : Known (edgeCells n) a) (e2 : Known (edgeCells (n + u)) b2)
    (far : n + 0x22 ≤ 0xC00 + s.px) (ule : u ≤ s.gone.toNat) (cnt : (b2 0x73D).toNat = (a 0x73D).toNat + u) {st : Nat} (nx : { s.moved with st := st } ∈ s.next)
    (h1 : b 0x1D = st.toUInt8) (h2 : b 0x490 = 0xFF) (h3 : b 0xB5 = 1) (h4 : b 0x0E = 5) (hh : Height { s.moved with st := st } b) : Moved s a b { s.moved with st := st } := by
  have keep {i : UInt16} (h : i ∈ lasting) : b i = b1 i := (k3 i (List.mem_append_left _ h)).trans (k2 i h)
  have g := gone_of w.state
  refine ⟨nx, fun d hd => ?_, fun d hd => ?_, hh, ⟨n, hn, u, e, fun d hd => ?_, far, ?_, ?_⟩, h4, (keep (by decide)).trans k.pull⟩
  · have o {v : UInt16 × VS} (hv : v ∈ s.moved.cells [s.moved.xa]) (hi : v.1 ∈ lasting) : v.2.mem (b v.1) = true := by rw [keep hi]; exact k.cells v hv
    simp only [Pacer.cells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem h1
    · exact o (by simp [Pacer.cells]) (by dsimp only; decide)
    · exact o (by simp [Pacer.cells]) (by dsimp only; decide)
    · exact o (by simp [Pacer.cells]) (by dsimp only; decide)
    · exact o (by simp [Pacer.cells]) (by dsimp only; decide)
    · exact o (by simp [Pacer.cells]) (by dsimp only; decide)
    · exact o (by simp [Pacer.cells]) (by dsimp only; decide)
    · exact o (by simp [Pacer.cells]) (by dsimp only; decide)
    · exact o (by simp [Pacer.cells]) (by dsimp only; decide)
    · exact o (by simp [Pacer.cells]) (by dsimp only; decide)
    · exact one_mem h3
  · have o {v : UInt16 × VS} (hv : v ∈ bodyCells) (hi : v.1 ∈ lasting) : v.2.mem (b v.1) = true := by rw [keep hi]; exact k.body v hv
    simp only [bodyCells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem h2
    all_goals exact o (by simp [bodyCells]) (by dsimp only; decide)
  · have i : d.1 ∈ lasting ++ [0x71A, 0x71B, 0x71C, 0x71D, 0x73D] := by
      simp only [edgeCells, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    rw [k3 _ i]; exact e2 d hd
  · show s.px + u ≤ s.moved.px; omega
  · rw [k3 _ (by decide)]; exact cnt

theorem layer_low {n : Nat} (hn : n ≤ 4) {f : Fall} (hf : f ∈ layer n) : f ∈ falls ∧ f.y ≤ 0xA7 ∧ ∀ t ∈ f.next, n = 4 ∨ t ∈ layer (n + 1) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 layers_low n (List.mem_range.2 (by omega))) f hf
  simpa [and_assoc] using this

theorem in_walk {s : Pacer} {xs : List UInt8} (h : (s, xs) ∈ paces) (far : s.px ≠ 0x6B) : s ∈ walkList := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    cases e; exact ht
  · have := List.all_eq_true.1 startFace_ok _ h
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact absurd this.1.2 far

theorem beside_next {s : Pacer} {n : Nat} (h : (s, n) ∈ beside) : n ≤ 4 ∧ ∀ t ∈ s.next, t.px = 0x6D → t.st = 2 → (t, n + 1) ∈ beside ∧ n + 1 ≤ 4 := by
  have := beside_closed
  simp only [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.2 _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    Std.HashSet.contains_ofList, List.contains_eq_mem] at this
  refine ⟨this.1, fun t ht e1 e2 => ?_⟩
  rcases this.2 t ht with (x | x) | x
  · exact absurd e1 x
  · exact absurd e2 x
  · exact x
theorem beside_first {s : Pacer} (h : s ∈ walkList) (px : s.px < 0x6D) {t : Pacer} (ht : t ∈ s.next) (e1 : t.px = 0x6D) (e2 : t.st = 2) : (t, 0) ∈ beside := by
  have := beside_closed
  simp only [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.1 _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_false_iff_not] at this
  rcases this with x | x
  · exact absurd px x
  rcases x t ht with (x | x) | x
  · exact absurd e1 x
  · exact absurd e2 x
  · exact x

/-- **His routine on the walk.** -/
theorem stride_go {s : Pacer} {xs : List UInt8} {c : Plan.Core} (h : At 0xB0E9 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram)
    (auto : Known (autoCells 5 1) c.p.ram) (w : Walking s xs c.p.ram) (wy : Known way c.p.ram) (due : (c.p.ram 0x73D).toNat < 160) (room : s.moved.px < 0xC3) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 strideRanges c.p.ram c' ∧ ∃ t, Moved s c.p.ram c'.p.ram t := by
  obtain ⟨n, hn, e, far⟩ := w.edge
  obtain ⟨p1, p2, v1, v2, p3, p4, face, md, -, -, early, st02⟩ := walk_fact w.state
  obtain ⟨g1, g2⟩ := gone_of w.state
  refine (first_run h fl m auto w).bind fun c1 ⟨q1, k1⟩ => ?_
  have wayOut : ∀ d ∈ way, d.1 < 0x800 ∧ inRanges strideRanges d.1 = false := by
    intro d hd
    have := List.all_eq_true.1 stride_spare d.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨d, List.mem_append_right _ hd, rfl⟩)))
    simpa using this
  have auto1 : Known (autoCells 5 1) c1.p.ram := by
    intro d hd
    have i : d.1 < 0x800 ∧ inRanges walkRanges d.1 = false := by
      simp only [autoCells, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> (dsimp only; decide)
    rw [q1.same _ i.1 i.2]; exact auto d hd
  have way1 : Known way c1.p.ram := fun d hd => by rw [q1.same _ (wayOut d hd).1 (walk_part (wayOut d hd).2).1]; exact wy d hd
  have e1 : Known (edgeCells n) c1.p.ram := by
    intro d hd
    have i : d.1 < 0x800 ∧ inRanges walkRanges d.1 = false := by
      simp only [edgeCells, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; exact ⟨by decide, by decide⟩)
    rw [q1.same _ i.1 i.2]; exact e d hd
  have cnt1 : c1.p.ram 0x73D = c.p.ram 0x73D := q1.same _ (by decide) (by decide)
  have x86 : c1.p.ram 0x86 = s.moved.px.toUInt8 := one_of k1.cells (by simp [Pacer.cells])
  have n86 : (c1.p.ram 0x86).toNat = s.moved.px := by rw [x86]; exact UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)
  have x33 : c1.p.ram 0x33 = s.moved.face := one_of k1.cells (by simp [Pacer.cells])
  have x45 : c1.p.ram 0x45 = s.moved.md := one_of k1.cells (by simp [Pacer.cells])
  have x57 : c1.p.ram 0x57 = s.moved.v := one_of k1.cells (by simp [Pacer.cells])
  have x6D : c1.p.ram 0x6D = 0x0C := one_of k1.cells (by simp [Pacer.cells])
  have xB5 : c1.p.ram 0xB5 = 1 := one_of k1.cells (by simp [Pacer.cells])
  have md' : (VS.set [1, 2]).mem (c1.p.ram 0x45) = true := by rw [x45]; rcases md with z | z <;> rw [z] <;> decide
  have v' : (upTo 0 0x19).mem (c1.p.ram 0x57) = true := by rw [x57]; exact small v2
  have b1 := k1.body
  have glob1 := glob0 q1.mem
  have his : ∀ px, c1.p.ram 0x86 ∈ px → Known (hisCells px) c1.p.ram := by
    intro px hx d hd
    simp only [hisCells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem x6D
    · simpa [VS.mem] using hx
    · exact one_mem (x33.trans face)
    · exact md'
    · exact v'
    · exact one_mem xB5
    · exact b1 _ (by simp [bodyCells])
    · exact b1 _ (by simp [bodyCells])
    · exact one_mem glob1.2.2.1
  have hx : s.moved.px.toUInt8 ∈ footPixels := by
    unfold footPixels; rw [← x86]; exact ups_mem (by omega) (by omega)
  refine (shift_run hn q1.here q1.flags q1.mem auto1 e1 his (by omega) (by omega) (by rw [n86, k1.step]; omega) (by rw [cnt1]; exact due)
    (by rw [k1.step]; exact g2)).bind fun c2 ⟨q2, u, e2, ule, cnt⟩ => ?_
  have k2 {i : UInt16} (hi : i ∈ lasting ++ [0x0E, 0x6FC, 0x1D, 0xB5, 0xCE, 0x9F, 0x433, 0x490]) : c2.p.ram i = c1.p.ram i := q2.same i (lasting_shift i hi).1 (lasting_shift i hi).2
  have way2 : Known way c2.p.ram := fun d hd => by rw [q2.same _ (wayOut d hd).1 (walk_part (wayOut d hd).2).2.1]; exact way1 d hd
  have auto2 : Known (autoCells 5 1) c2.p.ram := by
    intro d hd
    have i : d.1 ∈ lasting ++ [0x0E, 0x6FC, 0x1D, 0xB5, 0xCE, 0x9F, 0x433, 0x490] := by
      simp only [autoCells, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> (dsimp only; decide)
    rw [k2 i]; exact auto1 d hd
  have glob2 := glob0 q2.mem
  have g : Known (groundPre s.moved.px.toUInt8) c2.p.ram := by
    intro d hd
    have b2 : ∀ d ∈ bodyCells, d.2.mem (c2.p.ram d.1) = true := by
      intro d hd
      have i : d.1 ∈ lasting ++ [0x0E, 0x6FC, 0x1D, 0xB5, 0xCE, 0x9F, 0x433, 0x490] := by
        simp only [bodyCells, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      rw [k2 i]; exact b1 d hd
    simp only [groundPre, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem ((k2 (by decide)).trans (x33.trans face))
    · show (upTo 0 0x19).mem (c2.p.ram 0x57) = true
      rw [k2 (by decide)]; exact v'
    · show (VS.set [1, 2]).mem (c2.p.ram 0x45) = true
      rw [k2 (by decide)]; exact md'
    · exact one_mem ((k2 (by decide)).trans x6D)
    · exact one_mem ((k2 (i := 0x86) (by decide)).trans x86)
    · exact one_mem ((k2 (by decide)).trans xB5)
    · exact b2 _ (by simp [bodyCells])
    · exact b2 _ (by simp [bodyCells])
    · exact b2 _ (by simp [bodyCells])
    · exact b2 _ (by simp [bodyCells])
    · exact b2 _ (by simp [bodyCells])
    · exact b2 _ (by simp [bodyCells])
    · exact one_mem glob2.1
    · exact one_mem glob2.2.1
    · exact one_mem glob2.2.2.1
  have x1D : c2.p.ram 0x1D = s.st.toUInt8 := (k2 (by decide)).trans (one_of (v := s.moved.st.toUInt8) k1.cells List.mem_cons_self)
  have cnt2 : (c2.p.ram 0x73D).toNat = (c.p.ram 0x73D).toNat + u := by rw [cnt, cnt1]
  have ule : u ≤ s.gone.toNat := by rw [← k1.step]; exact ule
  have lt {k : Nat} (hk : k < 256) : (s.moved.px.toUInt8 < k.toUInt8) ↔ s.moved.px < k := by
    rw [UInt8.lt_iff_toNat_lt, ← x86, n86, show k.toUInt8.toNat = k from UInt8.toNat_ofNat_of_lt' hk]
  have eq {k : Nat} (hk : k < 256) : (s.moved.px.toUInt8 = k.toUInt8) ↔ s.moved.px = k := by
    rw [← UInt8.toNat_inj, ← x86, n86, show k.toUInt8.toNat = k from UInt8.toNat_ofNat_of_lt' hk]
  have done {c3 : Plan.Core} (q3 : last.Across 0xB15D 0xF5 footRanges c2.p.ram c3) {st : Nat} (nx : { s.moved with st := st } ∈ s.next)
      (h1 : c3.p.ram 0x1D = st.toUInt8) (h2 : c3.p.ram 0x490 = 0xFF) (h3 : c3.p.ram 0xB5 = 1) (h4 : c3.p.ram 0x0E = 5) (hh : Height { s.moved with st := st } c3.p.ram) :
      last.Across 0xB15D 0xF5 strideRanges c.p.ram c3 ∧ ∃ t, Moved s c.p.ram c3.p.ram t :=
    ⟨across_three q1 q2 q3, _, moved_of w k1 (fun i hi => k2 (List.mem_append_left _ hi)) (fun i hi => q3.same i (lasting_foot i hi).1 (lasting_foot i hi).2)
      hn e e2 far ule cnt2 nx h1 h2 h3 h4 hh⟩
  -- on the block or on the ground, or he comes down
  have stand {st y' : UInt8} {ys fall : List UInt8} (h1 : c2.p.ram 0x1D = st) (h2 : c2.p.ram 0xCE ∈ ys) (h3 : c2.p.ram 0x9F ∈ fall)
      (mem : (footPre s.moved.px.toUInt8 st ys fall, ((0x433, VS.set [0]) :: footed 0 [y'] [0] : Cells)) ∈ standCases s.moved.px.toUInt8 ++ landCases s.moved.px.toUInt8)
      (hy : (y' = 0xA0 ∧ s.moved.px < 0x6D) ∨ (y' = 0xB0 ∧ 0x6E ≤ s.moved.px)) :
      Thru last.spec V c2 fun c' => last.Across 0xB15D 0xF5 strideRanges c.p.ram c' ∧ ∃ t, Moved s c.p.ram c'.p.ram t := by
    refine (stand_run hx q2.here q2.flags q2.mem (foot_pre g way2 auto2 h1 h2 h3) mem).mono fun c3 ⟨q3, s1, s2, s3, s4, s5, s6, s7⟩ => ?_
    refine done q3 (next_zero s) s1 s5 s6 s7 ?_
    rcases hy with ⟨rfl, x⟩ | ⟨rfl, x⟩
    · exact .block rfl x s2 s3 (.inl s4)
    · exact .ground rfl x s2 s3
  -- off the block, or still in the air
  have stay {st : UInt8} {ys fall : List UInt8} (h1 : c2.p.ram 0x1D = st) (h2 : c2.p.ram 0xCE ∈ ys) (h3 : c2.p.ram 0x9F ∈ fall)
      (mem : (footPre s.moved.px.toUInt8 st ys fall, ([(0x1D, .set [2]), (0x490, .set [0xFF])] : Cells)) ∈ stayCases s.moved.px.toUInt8) (px : 0x6D ≤ s.moved.px)
      {f : Fall} (hf : f ∈ falls) (f1 : c2.p.ram 0xCE = f.y) (f2 : c2.p.ram 0x9F = f.w) (f3 : c2.p.ram 0x433 = f.f) (f4 : c2.p.ram 0x70A = f.g)
      (near : s.moved.px = 0x6D → ∃ n, ({ s.moved with st := 2 }, n) ∈ beside ∧ f ∈ layer n) :
      Thru last.spec V c2 fun c' => last.Across 0xB15D 0xF5 strideRanges c.p.ram c' ∧ ∃ t, Moved s c.p.ram c'.p.ram t := by
    refine (stay_run hx q2.here q2.flags q2.mem (foot_pre g way2 auto2 h1 h2 h3) mem).mono fun c3 ⟨q3, s1, s2⟩ => ?_
    have k {i : UInt16} (h1 : i < 0x800) (h2 : inRanges stayRanges i = false) := q3.same i h1 h2
    refine done (across_wider q3 fun _ _ => stay_wide) (next_two px) s1 s2 ?_ ?_ (.air f rfl px hf ?_ ?_ ?_ ?_ near)
    · rw [k (by decide) (by decide), k2 (by decide)]; exact xB5
    · rw [k (by decide) (by decide)]; exact one_of auto2 (by simp [autoCells])
    · rw [k (by decide) (by decide)]; exact f1
    · rw [k (by decide) (by decide)]; exact f2
    · rw [k (by decide) (by decide)]; exact f3
    · rw [k (by decide) (by decide)]; exact f4
  have p6D : (s.moved.px.toUInt8 < 0x6D) ↔ s.moved.px < 0x6D := lt (k := 0x6D) (by decide)
  have p6E : (s.moved.px.toUInt8 < 0x6E) ↔ s.moved.px < 0x6E := lt (k := 0x6E) (by decide)
  have e6D : (s.moved.px.toUInt8 = 0x6D) ↔ s.moved.px = 0x6D := eq (k := 0x6D) (by decide)
  have y0 : c2.p.ram 0xCE = c1.p.ram 0xCE := k2 (by decide)
  have w0 : c2.p.ram 0x9F = c1.p.ram 0x9F := k2 (by decide)
  have f0 : c2.p.ram 0x433 = c1.p.ram 0x433 := k2 (by decide)
  have g0 : c2.p.ram 0x70A = c.p.ram 0x70A := (k2 (by decide)).trans k1.pull
  rcases k1.height with ⟨z, a1, a2, a3⟩ | ⟨z, f, f', hf, near, px, hf', a0, a1, a2, a3⟩
  · have s1 : c2.p.ram 0x1D = 0 := by rw [x1D, z]; rfl
    cases w.height with
    | block _ px b1 b2 b3 =>
      have cy : c2.p.ram 0xCE = 0xA0 := by rw [y0, a1, b1]
      by_cases on : s.moved.px < 0x6D
      · exact stand (ys := [0xA0]) (fall := [0]) s1 (by simp [cy]) (by simp [w0, a2])
          (List.mem_append_left _ (by unfold standCases; rw [ite_eq_left (p6D.2 on)]; exact List.mem_singleton.2 rfl)) (.inl ⟨rfl, on⟩)
      · have far6 : 0x6C ≤ s.px := by rcases early with x | x <;> omega
        have z433 : c.p.ram 0x433 = 0 := by rcases b3 with x | x; exact x; omega
        have l0 : (⟨0xA0, 0, 0, c.p.ram 0x70A⟩ : Fall) ∈ layer 0 := List.mem_map.2 ⟨_, (glob0 m).2.2.2, rfl⟩
        refine stay (ys := [0xA0]) (fall := [0]) s1 (by simp [cy]) (by simp [w0, a2]) ?_ (by omega) (f := ⟨0xA0, 0, 0, c.p.ram 0x70A⟩)
          (layer_low (by decide) l0).1 cy (by rw [w0, a2]) (by rw [f0, a3, z433]) g0 fun x => ⟨0, ?_, l0⟩
        · unfold stayCases; rw [ite_eq_right (fun x => on (p6D.1 x))]; exact List.mem_cons_self
        · exact beside_first (in_walk w.state (by omega)) px (next_two (by omega)) x rfl
    | ground _ px b1 b2 =>
      have cy : c2.p.ram 0xCE = 0xB0 := by rw [y0, a1, b1]
      refine stand (ys := [0xB0]) (fall := [0]) s1 (by simp [cy]) (by simp [w0, a2]) (List.mem_append_left _ ?_) (.inr ⟨rfl, by omega⟩)
      unfold standCases
      rw [ite_eq_right (fun x => by have := p6D.1 x; omega), ite_eq_right (fun x => by have := e6D.1 x; omega)]
      exact List.mem_singleton.2 rfl
    | air _ a => omega
  · have s1 : c2.p.ram 0x1D = 2 := by rw [x1D, z]; rfl
    obtain ⟨l1, l2, l3, l4⟩ := fall_fact hf
    have same : f'.g = f.g := by
      simp only [Fall.next, List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl <;> rfl
    have near' : s.moved.px = 0x6D → ∃ n, ({ s.moved with st := 2 }, n) ∈ beside ∧ f' ∈ layer n := by
      intro x
      obtain ⟨n, hb, hl⟩ := near (by omega)
      obtain ⟨n4, bn⟩ := beside_next hb
      obtain ⟨b1, b2⟩ := bn _ (next_two (by omega)) x rfl
      exact ⟨n + 1, b1, ((layer_low n4 hl).2.2 f' hf').resolve_left (by omega)⟩
    have low6 : s.moved.px = 0x6D → f'.y ≤ 0xA7 := fun x => by
      obtain ⟨n, hb, hl⟩ := near' x
      exact (layer_low (beside_next hb).1 hl).2.1
    rcases l4 f' hf' with air | ⟨b1, b2, b3⟩
    · obtain ⟨m1, m2, m3, -⟩ := fall_fact air
      refine stay (ys := [f'.y]) (fall := ups 0 5) s1 (by simp [y0, a1]) ?_ ?_ (by omega) air (by rw [y0, a1]) (by rw [w0, a2]) (by rw [f0, a3]) (by rw [g0, a0, same]) near'
      · rw [w0, a2]; exact ups_mem (Nat.zero_le _) (by have := UInt8.le_iff_toNat_le.1 m3; simp only [UInt8.reduceToNat] at this; omega)
      · unfold stayCases
        rw [ite_eq_right (fun x => by have := p6D.1 x; omega)]
        refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨f'.y, ups_mem (UInt8.le_iff_toNat_le.1 m2) ?_, rfl⟩)
        have m1 := UInt8.lt_iff_toNat_lt.1 m1
        simp only [UInt8.reduceToNat] at m1
        by_cases x : s.moved.px = 0x6D
        · rw [ite_eq_left (e6D.2 x)]; exact UInt8.le_iff_toNat_le.1 (low6 x)
        · rw [ite_eq_right (fun y => x (e6D.1 y))]; omega
    · have far6 : 0x6E ≤ s.moved.px := by
        have : s.moved.px ≠ 0x6D := fun x => by
          have a := UInt8.le_iff_toNat_le.1 (low6 x)
          have b := UInt8.le_iff_toNat_le.1 b1
          simp only [UInt8.reduceToNat] at a b; omega
        omega
      refine stand (ys := [f'.y]) (fall := ups 0 5) s1 (by simp [y0, a1]) ?_ (List.mem_append_right _ ?_) (.inr ⟨rfl, far6⟩)
      · rw [w0, a2]; exact ups_mem (Nat.zero_le _) (UInt8.le_iff_toNat_le.1 b3)
      · unfold landCases
        rw [ite_eq_right (fun x => by have := p6E.1 x; omega)]
        exact List.mem_map.2 ⟨f'.y, ups_mem (UInt8.le_iff_toNat_le.1 b1) (UInt8.le_iff_toNat_le.1 b2), rfl⟩
end

end Smb.Level.Surface.Home
