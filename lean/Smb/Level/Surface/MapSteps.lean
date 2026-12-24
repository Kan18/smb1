import Smb.Level.Surface.MapData
import Smb.Level.Play.EndingLoader

/-! # One call of the level loader takes `state i` to `state (i + 1)` -/
namespace Smb.Level.Surface.Map
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- `l` holds. -/
def Known (l : Cells) (r : Ram) : Prop := ∀ d ∈ l, d.2.mem (r d.1) = true

set_option maxRecDepth 100000 in
/-- **The table**, for each of the 176 calls: with the area's bounds and `own i` in front, the loader comes back with `own (i + 1)` and the
needed cells of the column it drew, and writes nothing but `writes i` and, in calls 56 and 80, one enemy slot. -/
theorem calls_ok : near.familiesOk mapHints .top 0xAF8F 0xAF92 0xF9 calls = true := by native_decide

/-- A cell known from `l` to be in `d.2`. -/
def tells (l : Cells) (d : UInt16 × VS) : Bool := l.any fun e => e.1 == d.1 && e.2.sub d.2
theorem tells_mem {l : Cells} {d : UInt16 × VS} {r : Ram} (h : tells l d = true) (k : Known l r) : d.2.mem (r d.1) = true := by
  simp only [tells, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, e1, e2⟩ := h
  rw [← e1]; exact VS.sub_sound e2 (k e he)

/-- A case of call `j` needs `own j`, and says of each cell of `state (j + 1)` what it is, or leaves it as `state j` has it. -/
theorem calls_say : ((List.range final).all fun j => (fams j).all fun F => F.cases.all fun q => (own j).all (tells q.pre) &&
    q.posts.all fun l => (state (j + 1)).all fun d => tells l d || (tells (state j) d && decide (d.1 < 0x800) && !inRanges F.writes d.1)) = true := by
  native_decide
/-- The loader's cells tell the states apart. -/
theorem own_apart : ((List.range final).all fun i => (List.range final).all fun j => i == j ||
    (own i).any fun d => (own j).any fun e => d.1 == e.1 && allBytes.all fun v => !(d.2.mem v && e.2.mem v)) = true := by native_decide

theorem own_eq {i j : Nat} (hi : i < final) (hj : j < final) {r : Ram} (a : Known (own i) r) (b : Known (own j) r) : i = j := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 own_apart i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  refine h.resolve_right ?_
  rintro ⟨d, hd, e, he, e1, no⟩
  have := no (r d.1) (Abs.mem_allBytes _)
  rw [a d hd, e1, b e he] at this
  exact absurd this (by decide)

/-- **One call, from what the table says of it.** -/
theorem step {i : Nat} (hi : i < final) {r r' : Ram} (h : Known (state i) r) (d : Did calls r r') : Known (state (i + 1)) r' := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain ⟨j, hj, hF⟩ := List.mem_flatMap.1 hF
  have s := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 calls_say j hj) F hF) q hq
  simp only [Bool.and_eq_true, List.all_eq_true] at s
  obtain rfl : i = j := own_eq hi (List.mem_range.1 hj) (fun d hd => h d (List.mem_append_left _ hd)) fun d hd => tells_mem (s.1 d hd) pre
  intro d hd
  have t := s.2 l hl d hd
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at t
  rcases t with t | ⟨⟨t, lt⟩, w⟩
  · exact tells_mem t post
  · rw [same d.1 lt w]; exact tells_mem t h

theorem flags_near : (allSlots.all fun j => j.val == 5 || (gAt near.G (onOf j)).sub (.set [0, 1])) = true := by native_decide
theorem flag_one {r : Ram} (m : near.Mem r) {j k : Slot} (h : j < k) (h0 : r (onOf j) ≠ 0) : r (onOf j) = 1 := by
  have := List.all_eq_true.1 flags_near j (List.mem_finRange j)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  have := VS.sub_sound (this.resolve_left (by have : j.val < k.val := h; have := k.isLt; omega)) (m.glob (onOf j))
  simpa [VS.mem, h0] using this

/-- One of the table's cases is there in every state. -/
theorem covers {i : Nat} (hi : i < final) {r : Ram} (m : near.Mem r) (h : Known (state i) r) (n : r 0x340 = 0) :
    ∃ F ∈ calls, ∃ q ∈ F.cases, Known q.pre r := by
  have o : Known (own i) r := fun d hd => h d (List.mem_append_left _ hd)
  have z : Known none2 r := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, n]
  have put {p : Cells} (hp : Known p r) : Known (sorted (p ++ own i ++ none2)) r := fun d hd => by
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact (List.mem_append.1 hd).elim (hp d) (o d)
    · exact z d hd
  have nil : Known [] r := fun d hd => absurd hd List.not_mem_nil
  have mem {F : Family} (hF : F ∈ fams i) : F ∈ calls := List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hF⟩
  by_cases a : i = 56
  · exact ⟨_, mem (by rw [fams, ite_eq_left a]; exact List.mem_singleton.2 rfl), _, List.mem_singleton.2 rfl, put nil⟩
  by_cases b : i = 80
  · obtain ⟨k, hj, hk⟩ := first_free fun j => r (onOf j)
    refine ⟨_, mem (by rw [fams, ite_eq_right a, ite_eq_left b]; exact List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩), _, List.mem_singleton.2 rfl, put ?_⟩
    intro d hd
    simp only [firstFree, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hd
    rcases hd with ⟨j, ⟨_, hlt⟩, rfl⟩ | hd
    · simp [VS.mem, flag_one m hlt (hj j hlt)]
    · split at hd
      · cases hd
      · rename_i h5
        rw [List.mem_singleton.1 hd]; simpa [VS.mem] using hk.resolve_left h5
  · exact ⟨_, mem (by rw [fams, ite_eq_right a, ite_eq_right b]; exact List.mem_singleton.2 rfl), _, List.mem_singleton.2 rfl, put nil⟩

/-- **One call of the loader on the machine**, from any state of the list but the last: it comes back to `$AF92`, within the area's bounds,
with the next state. -/
theorem loads {i : Nat} (hi : i < final) {c : Plan.Core} (h : At 0xAF8F 0xF9 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : near.Mem c.p.ram)
    (n : c.p.ram 0x340 = 0) (s : Known (state i) c.p.ram) :
    Thru near.spec V c fun c' => ∃ F ∈ calls, near.Across 0xAF92 0xF9 F.writes c.p.ram c' ∧ Known (state (i + 1)) c'.p.ram := by
  obtain ⟨F, hF, q, hq, hq'⟩ := covers hi m s n
  exact (Area.did calls_ok hF hq h hf rfl hq' m).mono fun c' ⟨a, _, l, hl, post⟩ =>
    ⟨F, hF, a, step hi s ⟨F, hF, q, hq, hq', ⟨l, hl, post⟩, a.same⟩⟩

#print axioms step
#print axioms loads
end Smb.Level.Surface.Map
