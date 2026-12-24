import Smb.Level.Surface.StoneCalls
import Smb.Level.Surface.TendFrame
import Smb.Level.Surface.VoidHolds

/-!
# The loader's turn keeps the stairs' stones

`Stoned r`: behind `i` calls of the loader the cells `stones i` are what they should be. `Past`: the loader's place does not go back. `stoneJ`: the loader's turn, as a cut in `void`, keeps both (`Keeps`).
-/
namespace Smb.Level.Surface.Stone
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Void
open Map (writes Known)
open Home (taskOf low32 stairTile stairsAt loaderCells)
open Tend (due32 poleCall starCall lastCall callRanges)

variable {r r' : Ram} {i : Nat}

/-- **What is carried.** -/
def Stoned (r : Ram) : Prop := ∀ i ≤ lastCall, Known (Map.own i) r → Known (stones i) r

theorem fams_within : ((List.range lastCall).all fun i => (callFams i).all fun F => (List.range 0x800).all fun a => inRanges callRanges a.toUInt16 || !inRanges F.writes a.toUInt16) = true := by native_decide
/-- A stone is known behind a call because it was known in front of it and is not in the call's column, or because the call has drawn it. -/
theorem stones_say : ((List.range lastCall).all fun i => (callFams i).all fun F =>
    ((stones i).all fun d => decide (d.1 < 0x800) && !inRanges F.writes d.1) &&
    (stones (i + 1)).all fun d => Map.tells (freshOf i) d || (Map.tells (stones i) d && decide (d.1 < 0x800) && !inRanges F.writes d.1)) = true := by native_decide

theorem calls_ok (h : i < lastCall) : void.familiesOk loaderH .top 0xAF6F 0xAF92 0xF9 (callFams i) = true := by
  have hi : i ∈ List.range lastCall := List.mem_range.2 h
  have a := List.all_eq_true.1 calls_even i hi
  have b := List.all_eq_true.1 calls_odd i hi
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at a b
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · exact a.resolve_left fun n => n e
  · exact b.resolve_left fun n => n e

theorem state_own : ((List.range (lastCall + 1)).all fun i => (Map.own i).all (Map.tells (sheet.stateOf i))) = true := by native_decide
/-- The loader's place, in `void`. -/
theorem placed_in (m : void.Mem r) : ∃ i ≤ lastCall, Known (Map.own i) r := by
  obtain ⟨_, i, hi, k⟩ := (void_mem.1 m).2.map
  have l : 0 ≤ i ∧ i ≤ 156 := Sheet.mem_calls.1 hi
  exact ⟨i, l.2, fun d hd => Map.tells_mem (List.all_eq_true.1 (List.all_eq_true.1 state_own i (List.mem_range.2 (Nat.lt_succ_of_le l.2))) d hd) k⟩

theorem before_end (h : i ≤ lastCall) (o : Known (Map.own i) r) (t : Bed.Tail r) : i < lastCall := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact h
  · have k := Tend.last_far
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at k
    obtain ⟨⟨d, hd, e1, s1⟩, d', hd', e2, s2⟩ := k
    have a := o d hd; rw [e1] at a
    have b := o d' hd'; rw [e2] at b
    have a : r 0x725 = 13 := by simpa [VS.mem] using VS.sub_sound s1 a
    have b : r 0x726 = 15 := by simpa [VS.mem] using VS.sub_sound s2 b
    rcases t with t | ⟨_, t⟩
    · rw [a] at t; exact absurd t (by decide)
    · rw [b] at t; exact absurd t (by decide)

/-- In one state the class says one thing. -/
theorem Stoned.at (hi : i ≤ lastCall) (o : Known (Map.own i) r) (k : Known (stones i) r) : Stoned r := fun j hj o' => by
  have w : lastCall = 156 := rfl
  have f : Map.final = 176 := rfl
  obtain rfl : i = j := Map.own_eq (by omega) (by omega) o o'
  exact k

/-- The loader's place does not go back. -/
def Past (r r' : Ram) : Prop := ∀ i ≤ lastCall, Known (Map.own i) r → ∃ j, i ≤ j ∧ j ≤ lastCall ∧ Known (Map.own j) r'
theorem Past.at (hi : i ≤ lastCall) (o : Known (Map.own i) r) {j : Nat} (h : i ≤ j) (hj : j ≤ lastCall) (k : Known (Map.own j) r') : Past r r' := fun i' hi' o' => by
  have w : lastCall = 156 := rfl
  have f : Map.final = 176 := rfl
  obtain rfl : i = i' := Map.own_eq (by omega) (by omega) o o'
  exact ⟨j, h, hj, k⟩
/-- The turn. -/
def Keeps (r r' : Ram) : Prop := (Stoned r → Stoned r') ∧ Past r r'

attribute [local irreducible] void Map.own writes stones freshOf in
theorem stone_run {c : Plan.Core} (h : At 0xAF6F 0xF9 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : void.Mem c.p.ram) (n : c.p.ram 0x340 = 0) (g : Bed.Tail c.p.ram) :
    Thru void.spec V c fun c' => void.Across 0xAF92 0xF9 callRanges c.p.ram c' ∧ Keeps c.p.ram c'.p.ram ∧ (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
  obtain ⟨i, le, o⟩ := placed_in m
  have lt := before_end le o g
  have hi : i ∈ List.range lastCall := List.mem_range.2 lt
  have z : Known none2 c.p.ram := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, n]
  have left {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known p r := fun d hd => k d (List.mem_append_left _ hd)
  have right {p q : Cells} {r : Ram} (k : Known (p ++ q) r) : Known q r := fun d hd => k d (List.mem_append_right _ hd)
  have go {F : Family} (hF : F ∈ callFams i) {q : Play.Case} (hq : q ∈ F.cases) (hp : Known q.pre c.p.ram)
      (posts : ∀ l ∈ q.posts, l = none2 ++ Map.own (i + 1) ++ freshOf i ∨ l = next6 ++ Map.own (i + 1) ++ freshOf i ∨ l = none2 ++ Map.own i) :
      Thru void.spec V c fun c' => void.Across 0xAF92 0xF9 callRanges c.p.ram c' ∧ Keeps c.p.ram c'.p.ram ∧ (Known none2 c'.p.ram ∨ Known next6 c'.p.ram) := by
    refine (Area.did (calls_ok lt) hF hq h fl rfl hp m).mono fun c' ⟨a, _, l, hl, k⟩ => ?_
    have a' := Tend.across_more a (w' := callRanges) fun b hb hw => by
      have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 fams_within i hi) F hF) b.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 hb))
      rw [show b.toNat.toUInt16 = b from UInt16.ofNat_toNat, hw] at this
      simpa using this
    have say := List.all_eq_true.1 (List.all_eq_true.1 stones_say i hi) F hF
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at say
    have next (k1 : Known (Map.own (i + 1)) c'.p.ram) (k2 : Known (freshOf i) c'.p.ram) : Keeps c.p.ram c'.p.ram := ⟨fun S =>
      .at (i := i + 1) lt k1 fun d hd => by
        rcases say.2 d hd with t | ⟨⟨t, l⟩, w⟩
        · exact Map.tells_mem t k2
        · rw [a.same d.1 l w]; exact Map.tells_mem t (S i le o), .at le o (Nat.le_succ i) lt k1⟩
    rcases posts l hl with rfl | rfl | rfl
    · exact ⟨a', next (right (left k)) (right k), .inl (left (left k))⟩
    · exact ⟨a', next (right (left k)) (right k), .inr (left (left k))⟩
    · exact ⟨a', ⟨fun S => .at le (right k) fun d hd => by rw [a.same d.1 (say.1 d hd).1 (say.1 d hd).2]; exact S i le o d hd, .at le o (Nat.le_refl i) le (right k)⟩, .inl (left k)⟩
  have three : ∀ l ∈ [none2 ++ Map.own (i + 1) ++ freshOf i, next6 ++ Map.own (i + 1) ++ freshOf i, none2 ++ Map.own i],
      l = none2 ++ Map.own (i + 1) ++ freshOf i ∨ l = next6 ++ Map.own (i + 1) ++ freshOf i ∨ l = none2 ++ Map.own i := fun l hl => by simpa using hl
  have most : Known (Map.own i ++ none2) c.p.ram := fun d hd => (List.mem_append.1 hd).elim (o d) (z d)
  by_cases t : taskOf i = 0
  · have e : callFams i = _ := ite_eq_right (not_not_intro t)
    by_cases d : 0x20 ≤ (c.p.ram 0x73D).toNat
    · refine go (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) (List.mem_singleton.2 rfl) (fun x hx => ?_) three
      rcases List.mem_append.1 (mem_sorted hx) with hx | hx
      · exact most x hx
      · rw [List.mem_singleton.1 hx]; exact Tend.mem_due32.2 d
    · refine go (by rw [e]; exact List.mem_cons_self) (List.mem_singleton.2 rfl) (fun x hx => ?_) fun l hl => .inr (.inr (List.mem_singleton.1 hl))
      rcases List.mem_append.1 (mem_sorted hx) with hx | hx
      · exact most x hx
      · rw [List.mem_singleton.1 hx]; exact Home.mem_low32.2 (by show (c.p.ram 0x73D).toNat < 0x20; omega)
  · have e : callFams i = _ := ite_eq_left t
    exact go (by rw [e]; exact List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) (fun x hx => most x (mem_sorted hx)) three

attribute [local irreducible] void in
/-- **The loader's turn.** -/
def stoneJ : Joint void where
  cut := turnCut
  eff := Keeps
  need := Bed.Tail
  sound := by
    intro x c hpc hpre f g
    have hh := f.hold
    simp only [turnCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF6F 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have z : c.p.ram 0x340 = 0 := by simpa [VS.mem] using VS.sub_sound h4 (known_mem hh 0x340)
    refine (stone_run at_ fl f.mem z g).mono ?_
    rintro c' ⟨a, e, k⟩
    refine ⟨?_, e, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    rcases k with k | k
    · exact ⟨_, List.mem_cons_self, past_fit f h1 h3 a k⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), past_fit f h1 h3 a k⟩

#print axioms stoneJ
end Smb.Level.Surface.Stone
