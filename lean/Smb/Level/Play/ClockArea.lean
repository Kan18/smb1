import Smb.Level.Play.ClockCuts
import Smb.Level.Play.Main
import Smb.Level.Play.Switch
import Smb.Level.Play.ClockData
import Smb.Level.Play.ClockHintsData

/-!
# 1-1's main area, with the game timer's digits

`clock` is `main` with a few lines more: `$7F8` and `$7F9` hold 0 to 9, as `$7FA` does in `main`; relation 7 says that the
amounts to add at `$134`-`$138` are 0; relation 8 says that the slots `$2A,x` of the jumping coins and hammers, `$30` to `$32`,
are below `$30`; and the task `$0E` is not 0, which it is only while a level is set up. The other player's coins `$765` are
free. A state of an area `A` with `A.fitsClock` fits `clock` if it is `Timed` (`Area.clock_of`), and a state that fits `clock` is
`Timed` (`clock_mem`). `passing` is `clock` without the instruction that leaves the level: for the frames in which that cannot be
reached. The cuts are in `ClockModes`, the check of the frames in `ClockRunFrame`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def clock : Area := .ofText clockText

/-- The same condition, for frames that cannot leave the level: here that is part of the check. -/
def passing : Area := { clock with leaves := [] }

theorem clock_limits : clock.limitsOk = true := by native_decide
theorem clock_spec : clock.spec = main.spec :=
  (Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)).trans main_spec.symm
theorem passing_limits : passing.limitsOk = true := clock_limits
theorem passing_spec : passing.spec = main.spec := clock_spec

/-! ## From `main` to `clock` -/

theorem vs_eq : ∀ x y : VS, (x == y) = true → x = y
  | .top, .top, _ => rfl
  | .top, .set _, h => by cases h
  | .set _, .top, h => by cases h
  | .set l, .set m, h => by
    have : (l == m) = true := h
    rw [beq_iff_eq.1 this]

theorem list_eq {α : Type} [BEq α] (h : ∀ x y : α, (x == y) = true → x = y) : ∀ x y : List α, (x == y) = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, e => by cases e
  | _ :: _, [], e => by cases e
  | a :: l, b :: m, e => by
    have : (a == b && l == m) = true := e
    rw [Bool.and_eq_true] at this
    rw [h _ _ this.1, list_eq h _ _ this.2]

def slots : List UInt16 := [0x30, 0x31, 0x32]
def slotBound : VS := .set ((List.range 0x30).map Nat.toUInt8)

theorem slotBound_mem {u : UInt8} : slotBound.mem u = true ↔ u < 0x30 := by
  simp only [slotBound, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range, UInt8.lt_iff_toNat_lt]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    show i % 256 < 48
    omega
  · exact fun h => ⟨u.toNat, h, UInt8.ofNat_toNat⟩

def slotTie (t : Tie) : Bool := !t.buf && t.cs == slots && t.vals == [slots.map fun _ => slotBound]

/-- What a frame in which the game timer is followed needs and keeps, beside the area's condition. -/
structure Timed (r : Ram) : Prop where
  digits : Decimal r
  clear : Clear r
  slots : ∀ a ∈ slots, r a < 0x30
  going : r 0x0E ≠ 0

def clearTie (t : Tie) : Bool := !t.buf && t.cs == addends && t.vals == [addends.map fun _ => VS.set [0]]

/-- What `clock` adds to an area. -/
def clockAdds : Bool :=
  (gAt clock.G 0x7F8).sub tenSet && (gAt clock.G 0x7F9).sub tenSet && (gAt clock.G 0x7FA).sub tenSet &&
  decide (clock.G.size ≤ 0x800) && clock.rels.size == 9 && clearTie clock.rels[7]! && slotTie clock.rels[8]! &&
  !(gAt clock.G 0x0E).mem 0 && clock.leaves == main.leaves

/-- `A` says as much as `clock`, but for what `Timed` says. -/
def Area.fitsClock (A : Area) : Bool :=
  A.world == clock.world && A.level == clock.level &&
  (List.range 0x800).all (fun a => (gAt A.G a.toUInt16).sub (gAt clock.G a.toUInt16) ||
    ([0x7F8, 0x7F9].contains a.toUInt16 && tenSet.sub (gAt clock.G a.toUInt16)) ||
    (a.toUInt16 == 0x0E && (allBytes.filter fun u => u != 0 && (gAt A.G 0x0E).mem u).all (gAt clock.G 0x0E).mem)) &&
  (List.range 7).all fun n => (List.range A.rels.size).any fun m => tieSub A.rels[m]! clock.rels[n]!

theorem clock_adds : clockAdds = true := by native_decide
theorem main_fits : main.fitsClock = true := by native_decide

theorem clear_iff {t : Tie} (h : clearTie t = true) (r : Ram) : RelOk t r ↔ Clear r := by
  obtain ⟨cs, vals, buf⟩ := t
  simp only [clearTie, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 := list_eq (list_eq vs_eq) _ _ h3
  subst h1 h2 h3
  have e : Tie.rows { cs := addends, vals := [addends.map fun _ => VS.set [0]], buf := false } = [zeros addends] := rfl
  unfold RelOk
  rw [e]
  simp only [List.mem_singleton, exists_eq_left, Bool.false_eq_true, false_implies, and_true, zeros, List.forall_mem_map, Clear]
  exact forall₂_congr fun a _ => by simp [VS.mem]

theorem slot_iff {t : Tie} (h : slotTie t = true) (r : Ram) : RelOk t r ↔ ∀ a ∈ slots, r a < 0x30 := by
  obtain ⟨cs, vals, buf⟩ := t
  simp only [slotTie, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 := list_eq (list_eq vs_eq) _ _ h3
  subst h1 h2 h3
  have e : Tie.rows { cs := slots, vals := [slots.map fun _ => slotBound], buf := false } = [slots.map fun a => (a, slotBound)] := rfl
  unfold RelOk
  rw [e]
  simp only [List.mem_singleton, exists_eq_left, Bool.false_eq_true, false_implies, and_true, List.forall_mem_map, slotBound_mem]

theorem clock_mem {r : Ram} (m : clock.Mem r) : Timed r := by
  have h := clock_adds
  simp only [clockAdds, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, hs⟩, ht⟩, hu⟩, h0⟩, _⟩ := h
  exact ⟨⟨ten_mem.1 (VS.sub_sound h1 (m.glob _)), ten_mem.1 (VS.sub_sound h2 (m.glob _)), ten_mem.1 (VS.sub_sound h3 (m.glob _))⟩,
    (clear_iff ht r).1 (m.rel 7 (by omega)), (slot_iff hu r).1 (m.rel 8 (by omega)),
    fun e => by have := m.glob 0x0E; rw [e, h0] at this; cases this⟩

theorem passing_mem {r : Ram} : passing.Mem r ↔ clock.Mem r := ⟨fun m => ⟨m.base, m.glob, m.rel⟩, fun m => ⟨m.base, m.glob, m.rel⟩⟩

theorem Area.clock_of {A : Area} (hA : A.fitsClock = true) {r : Ram} (m : A.Mem r) (t : Timed r) : clock.Mem r := by
  have h := clock_adds
  simp only [clockAdds, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hG⟩, hs⟩, ht⟩, hu⟩, _⟩, _⟩ := h
  simp only [Area.fitsClock, Bool.and_eq_true, beq_iff_eq] at hA
  obtain ⟨⟨⟨hw, hv⟩, h0⟩, he⟩ := hA
  refine ⟨⟨m.base.1, m.base.2.1, m.base.2.2.1.trans hw, m.base.2.2.2.trans hv⟩, fun a => ?_, fun n hn => ?_⟩
  · by_cases ha : a < 0x800
    · have k := List.all_eq_true.1 h0 a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 ha))
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        beq_iff_eq, List.all_eq_true, List.mem_filter, bne_iff_ne] at k
      rcases k with (k | ⟨rfl | rfl, k⟩) | ⟨rfl, k⟩
      · exact VS.sub_sound k (m.glob a)
      · exact VS.sub_sound k (ten_mem.2 t.digits.hundreds)
      · exact VS.sub_sound k (ten_mem.2 t.digits.tens)
      · exact k _ ⟨mem_allBytes _, t.going, m.glob 0x0E⟩
    · rw [gAt_out hG ha]; rfl
  · rcases Nat.lt_or_ge n 7 with h7 | h7
    · obtain ⟨k, hk, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 he n (List.mem_range.2 h7))
      exact relOk_widen e (m.rel k (List.mem_range.1 hk))
    · rcases (by omega : n = 7 ∨ n = 8) with rfl | rfl
      · exact (clear_iff ht r).2 t.clear
      · exact (slot_iff hu r).2 t.slots

theorem clock_exits {c : Plan.Core} (h : clock.Exits c) : main.Exits c := by
  have k := clock_adds
  simp only [clockAdds, Bool.and_eq_true, beq_iff_eq] at k
  unfold Area.Exits at h ⊢
  rw [clock_spec, k.2] at h
  exact h

#print axioms Area.clock_of
end Smb.Level.Play
