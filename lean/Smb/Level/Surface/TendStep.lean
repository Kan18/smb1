import Smb.Level.Surface.TendCalls
import Smb.Level.Surface.CastleLoads

/-! # The loader's turn in `tended`, as a cut: `callJ` -/
namespace Smb.Level.Surface.Tend
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed
open Map (own writes Known)
open Home (taskOf low32 loaderCells)

/-- The sixth slot: in use, its kind, its height. -/
def sixth : List UInt16 := [0x14, 0x1B, 0xD4]
/-- All that the calls may write: the loader's cells, the block buffer, the slots. -/
def callRanges : List (UInt16 × UInt16) :=
  [(0, 8), (0x0F, 0x14), (0x16, 0x1B), (0x6E, 0x73), (0x87, 0x8C), (0xB6, 0xBB), (0xCF, 0xD4), (0x10D, 0x10D), (0x1ED, 0x1F9), (0x340, 0x37F), (0x3F9, 0x3FF), (0x500, 0x6AD), (0x71F, 0x721),
    (0x725, 0x726), (0x728, 0x732), (0x734, 0x735), (0x73D, 0x73D), (0x773, 0x773)]

def calls : List Nat := List.range (lastCall - firstCall)
theorem calls_within : (calls.all fun i => (callFams i).all fun F => (List.range 0x800).all fun a => inRanges callRanges a.toUInt16 || !inRanges F.writes a.toUInt16) = true := by native_decide
/-- But for the pole's call none touches the sixth slot; the fifth only the star flag's. -/
theorem calls_leave : (calls.all fun i => (callFams i).all fun F => (i == poleCall || sixth.all fun a => !inRanges F.writes a) && (i == starCall || !inRanges F.writes 0x13)) = true := by native_decide
theorem calls_know : (calls.all fun i => ((own i).any fun d => d.1 == 0x71F && d.2.sub (.set [taskOf i])) && (own i).all fun d => loaderCells.contains d.1) = true := by native_decide

theorem mem_due32 {v : UInt8} : due32.mem v = true ↔ 0x20 ≤ v.toNat := by
  have : ∀ v ∈ allBytes, due32.mem v = decide (0x20 ≤ v.toNat) := by native_decide
  rw [this v (Play.mem_allBytes _), decide_eq_true_eq]

/-- **One turn of the loader**, from call `i` on: nothing, or the next call. -/
structure Called (r r' : Ram) : Prop where
  step : ∃ i, i < lastCall ∧ Known (own i) r ∧ ((Known (own i) r' ∧ (i ≠ poleCall → ∀ a ∈ sixth, r' a = r a) ∧ (i = starCall → r' 0x13 = 0)) ∨
    (Known (own (i + 1)) r' ∧ (i = poleCall → Known flagged r') ∧ (i ≠ poleCall → ∀ a ∈ sixth, r' a = r a))) ∧ (i ≠ starCall → r' 0x13 = r 0x13)
  same : ∀ a, a < 0x800 → inRanges callRanges a = false → r' a = r a

/-- What is asked in front: the loader's place, and the fifth slot free up to the star flag's call. -/
def Calling (r : Ram) : Prop := ∃ i, i < lastCall ∧ Known (own i) r ∧ (i ≤ starCall → r 0x13 = 0)

theorem calls_ok {i : Nat} (h : i < lastCall) : tended.familiesOk (cellLoader Map.mapHints []) .top 0xAF6F 0xAF92 0xF9 (callFams i) = true := by
  have hi : i ∈ List.range (lastCall - firstCall) := List.mem_range.2 h
  have a := List.all_eq_true.1 calls_even i hi
  have b := List.all_eq_true.1 calls_odd i hi
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at a b
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · exact a.resolve_left fun n => n e
  · exact b.resolve_left fun n => n e

theorem across_more {A : Area} {pc : UInt16} {s : UInt8} {w w' : List (UInt16 × UInt16)} {r : Ram} {c : Plan.Core} (h : A.Across pc s w r c)
    (k : ∀ a, a < 0x800 → inRanges w' a = false → inRanges w a = false) : A.Across pc s w' r c := ⟨h.here, h.flags, h.mem, fun a l o => h.same a l (k a l o)⟩

attribute [local irreducible] tended own writes in
theorem call_run {c : Plan.Core} (h : At 0xAF6F 0xF9 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : tended.Mem c.p.ram) (n : c.p.ram 0x340 = 0) (g : Calling c.p.ram) :
    Thru tended.spec V c fun c' => tended.Across 0xAF92 0xF9 callRanges c.p.ram c' ∧ Called c.p.ram c'.p.ram ∧ (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
  obtain ⟨i, lt, o, five⟩ := g
  have hi : i ∈ calls := List.mem_range.2 lt
  have z : Known none2 c.p.ram := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, n]
  have pre : Known (callPre i) c.p.ram := fun d hd => by
    unfold callPre at hd; split at hd
    · rename_i e; obtain rfl := List.mem_singleton.1 hd; simp [VS.mem, five (Nat.le_of_eq e)]
    · cases hd
  have left {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known p r := fun d hd => k d (List.mem_append_left _ hd)
  have right {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known q r := fun d hd => k d (List.mem_append_right _ hd)
  have go {F : Family} (hF : F ∈ callFams i) {q : Play.Case} (hq : q ∈ F.cases) (hp : Known q.pre c.p.ram)
      (posts : ∀ l ∈ q.posts, l = none2 ++ own (i + 1) ++ callPost i ∨ l = next6 ++ own (i + 1) ++ callPost i ∨ l = none2 ++ own i ++ callPre i) :
      Thru tended.spec V c fun c' => tended.Across 0xAF92 0xF9 callRanges c.p.ram c' ∧ Called c.p.ram c'.p.ram ∧ (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
    refine (Area.did (calls_ok lt) hF hq h fl rfl hp m).mono fun c' ⟨a, _, l, hl, k⟩ => ?_
    have a' := across_more a (w' := callRanges) fun b hb hw => by
      have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 calls_within i hi) F hF) b.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 hb))
      rw [show b.toNat.toUInt16 = b from UInt16.ofNat_toNat, hw] at this
      simpa using this
    have lv := List.all_eq_true.1 (List.all_eq_true.1 calls_leave i hi) F hF
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at lv
    have six : i ≠ poleCall → ∀ a ∈ sixth, c'.p.ram a = c.p.ram a := fun e b hb => a.same b (by revert b; decide) (lv.1.resolve_left e b hb)
    have five' : i ≠ starCall → c'.p.ram 0x13 = c.p.ram 0x13 := fun e => a.same _ (by decide) (lv.2.resolve_left e)
    have post (k : Known (callPost i) c'.p.ram) (e : i = poleCall) : Known flagged c'.p.ram := by unfold callPost at k; rwa [ite_eq_left e] at k
    rcases posts l hl with rfl | rfl | rfl
    · exact ⟨a', ⟨⟨i, lt, o, .inr ⟨right (left k), post (right k), six⟩, five'⟩, a'.same⟩, .inl (left (left k))⟩
    · exact ⟨a', ⟨⟨i, lt, o, .inr ⟨right (left k), post (right k), six⟩, five'⟩, a'.same⟩, .inr (left (left k))⟩
    · exact ⟨a', ⟨⟨i, lt, o, .inl ⟨right (left k), six, fun e => by
        have k := right k (0x13, .set [0]) (by unfold callPre; rw [ite_eq_left e]; exact List.mem_singleton.2 rfl)
        simpa [VS.mem] using k⟩, five'⟩, a'.same⟩, .inl (left (left k))⟩
  have three : ∀ l ∈ [none2 ++ own (i + 1) ++ callPost i, next6 ++ own (i + 1) ++ callPost i, none2 ++ own i ++ callPre i],
      l = none2 ++ own (i + 1) ++ callPost i ∨ l = next6 ++ own (i + 1) ++ callPost i ∨ l = none2 ++ own i ++ callPre i := fun l hl => by simpa using hl
  have most : Known (own i ++ none2 ++ callPre i) c.p.ram := fun d hd =>
    (List.mem_append.1 hd).elim (fun hd => (List.mem_append.1 hd).elim (o d) (z d)) (pre d)
  by_cases t : taskOf i = 0
  · have e : callFams i = _ := ite_eq_right (not_not_intro t)
    by_cases d : 0x20 ≤ (c.p.ram 0x73D).toNat
    · refine go (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) (List.mem_singleton.2 rfl) (fun x hx => ?_) three
      rcases List.mem_append.1 (mem_sorted hx) with hx | hx
      · exact most x hx
      · rw [List.mem_singleton.1 hx]; exact mem_due32.2 d
    · refine go (by rw [e]; exact List.mem_cons_self) (List.mem_singleton.2 rfl) (fun x hx => ?_) fun l hl => .inr (.inr (List.mem_singleton.1 hl))
      rcases List.mem_append.1 (mem_sorted hx) with hx | hx
      · exact most x hx
      · rw [List.mem_singleton.1 hx]; exact Home.mem_low32.2 (by show (c.p.ram 0x73D).toNat < 0x20; omega)
  · have e : callFams i = _ := ite_eq_left t
    exact go (by rw [e]; exact List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) (fun x hx => most x (mem_sorted hx)) three

def callCut : Cut where
  pc := 0xAF6F
  pre b := b.s == 0xF9 && b.p.sub (.set flags) && low b && (known tended.G b 0x340).sub (.set [0])
  after b := [pastBox b 0xAF92 callRanges none2, pastBox b 0xAF92 callRanges next6]

attribute [local irreducible] tended in
/-- **The loader's turn.** -/
def callJ : Joint tended where
  cut := callCut
  eff := Called
  need := Calling
  sound := by
    intro x c hpc hpre f g
    have hh := f.hold
    simp only [callCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF6F 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have z : c.p.ram 0x340 = 0 := by simpa [VS.mem] using VS.sub_sound h4 (known_mem hh 0x340)
    refine (call_run at_ fl f.mem z g).mono ?_
    rintro c' ⟨a, e, k⟩
    refine ⟨?_, e, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    rcases k with k | k
    · exact ⟨_, List.mem_cons_self, past_fit f h1 h3 a k⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), past_fit f h1 h3 a k⟩

#print axioms callJ
end Smb.Level.Surface.Tend
