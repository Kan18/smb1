import Smb.Level.Surface.LateTurnRun1
import Smb.Level.Surface.LateTurns

/-! # All six turns -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem Herd.same {n0 n1 : Nat} {r r' : Ram} (h : Herd n0 n1 r) (e : ∀ a ∈ allKept.held, r' a = r a) : Herd n0 n1 r' :=
  h.looks (fun a ha => e a (List.mem_append_right _ ha))
    (h.zero.same fun a ha => e a (List.mem_append_left _ (List.mem_append_left _ ha)))
    (h.one.same fun a ha => e a (List.mem_append_left _ (List.mem_append_right _ ha)))

theorem Goes.trans {pc : UInt16} {x : VS} {tl : Cells} {n0 n1 : Nat} {r r1 : Ram} {c : Plan.Core} (h : Goes pc x tl n0 n1 r1 c)
    (s : ∀ a ∈ saved, r1 a = r a) : Goes pc x tl n0 n1 r c := ⟨h.here, h.tl, h.herd, fun a ha => (h.same a ha).trans (s a ha)⟩

theorem turns_plain : ([0, 1, 2, 3, 4, 5] : List Foe).all (fun k => plain (turnC k)) = true := by native_decide

/-- **From one turn to the next.** -/
theorem next_run {k : Foe} (hk : k ∈ ([0, 1, 2, 3, 4] : List Foe)) {n0 n1 : Nat} {c : Plan.Core} {r : Ram}
    (g : Goes 0xAF08 (.set [k.x]) (turnC k) n0 n1 r c) :
    Thru late.spec V c (Goes 0xAF05 (.set [(k + 1).x]) (turnC (k + 1)) n0 n1 r) := by
  refine (way (l := [] ++ turnC k) (l' := [] ++ turnC (k + 1)) (List.all_eq_true.1 mid_next k hk) g.here g.tl).mono ?_
  rintro c' ⟨h', t', kept, s⟩
  exact ⟨h', Has.unsort (l := turnC (k + 1)) t' (List.all_eq_true.1 turns_plain (k + 1) ((by decide : ∀ k : Foe, k + 1 ∈ ([0, 1, 2, 3, 4, 5] : List Foe)) k)), g.herd.same kept,
    fun a ha => (s a ha).trans (g.same a ha)⟩

/-- **The turns of the slots 2 to 4.** -/
theorem still_run {k : Foe} (hk : k ∈ ([2, 3, 4] : List Foe)) {n0 n1 : Nat} {c : Plan.Core} {r : Ram}
    (g : Goes 0xAF05 (.set [k.x]) (turnC k) n0 n1 r c) : Thru late.spec V c (Goes 0xAF08 (.set [k.x]) (turnC k) n0 n1 r) := by
  have hp : late.familiesOk (turnR [k.val]) (.set [k.x]) 0xAF05 0xAF08 0xF9 (famOf (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut k)
      [tailCase (turnC k) (offC k) [offC k], tailCase (turnC k) (flagC k) [flagC k]]) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact turn2_still
    · exact turn3_still
    · exact turn4_still
  have go {pre : Cells} (hc : tailCase (turnC k) pre [pre] ∈ [tailCase (turnC k) (offC k) [offC k], tailCase (turnC k) (flagC k) [flagC k]])
      (hv : Has pre c.p.ram) (q : ∀ r', Has pre r' → Has (offC k) r' ∨ Has (flagC k) r') : Thru late.spec V c (Goes 0xAF08 (.set [k.x]) (turnC k) n0 n1 r) := by
    refine (across hp (List.all_eq_true.1 (by native_decide : ([2, 3, 4] : List Foe).all (fun k => (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut k).all (· < 0x800)) = true) k hk)
      hc g.here (hv.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain rfl := List.mem_singleton.1 hl
    refine ⟨h', post.right, ⟨g.herd.zero.same fun a ha => same a ?_, g.herd.one.same fun a ha => same a ?_, fun j hj => ?_, ?_⟩, fun a ha => (same a ?_).trans (g.same a ha)⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))
    · exact List.mem_append_left _ (List.mem_append_right _ ha)
    · by_cases e : j = k
      · subst e; exact q _ post.left
      · have m : ∀ a ∈ lookOf j, a ∈ looksBut k := by
          have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : ([2, 3, 4] : List Foe).all (fun k => ([2, 3, 4] : List Foe).all fun j =>
            j == k || (lookOf j).all fun a => (looksBut k).contains a) = true) k hk) j hj
          simpa [e] using this
        exact (g.herd.rest j hj).imp
          (fun h => h.same fun d hd => same _ (List.mem_append_right _ (m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))))
          (fun h => h.same fun d hd => same _ (List.mem_append_right _ (m _ (by
            simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))))
    · have m : ∀ a ∈ lookOf 5, a ∈ looksBut k := by
        have := List.all_eq_true.1 (by native_decide : ([2, 3, 4] : List Foe).all (fun k => (lookOf 5).all fun a => (looksBut k).contains a) = true) k hk
        simpa using this
      exact g.herd.six.imp (fun h => h.same fun d hd => same _ (List.mem_append_right _ (m _ (by rw [List.mem_singleton.1 hd]; decide))))
        (fun h => h.same fun d hd => same _ (List.mem_append_right _ (m _ (by rw [List.mem_singleton.1 hd]; decide))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (saved_stack ha)))
  rcases g.herd.rest k hk with w | w
  · exact go List.mem_cons_self w fun _ => .inl
  · exact go (List.mem_cons_of_mem _ List.mem_cons_self) w fun _ => .inr

theorem six_on {r : Ram} (m : late.Mem r) (h : ¬ Has (offC 5) r) : (VS.set [1, 2]).mem (r 0x14) = true := by
  have := VS.sub_sound (by native_decide : (gAt late.G 0x14).sub (.set [0, 1, 2]) = true) (m.glob 0x14)
  have h : r 0x14 ≠ 0 := fun e => h fun d hd => by rw [List.mem_singleton.1 hd]; show (VS.set [0]).mem (r 0x14) = true; rw [e]; rfl
  simpa [VS.mem, h] using this

/-- **The sixth turn.** -/
theorem six_run {n0 n1 : Nat} {c : Plan.Core} {r : Ram} (g : Goes 0xAF05 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) :
    Thru late.spec V c (Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
  have go {pre : Cells} {posts : List Cells} (hc : tailCase (turnC 5) pre posts ∈ [tailCase (turnC 5) (offC 5) [offC 5],
      tailCase (turnC 5) (itemC 0x2E) [offC 5, itemC 0x2E], tailCase (turnC 5) (itemC 0x30) [offC 5, itemC 0x30], tailCase (turnC 5) (itemC 0x31) [offC 5, itemC 0x31]])
      (hv : Has pre c.p.ram) (q : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC 5) r' ∨ Has itemK r') :
      Thru late.spec V c (Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r) := by
    refine (across turn5 (by native_decide) hc g.here (hv.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    refine ⟨h', post.right, ⟨g.herd.zero.same fun a ha => same a ?_, g.herd.one.same fun a ha => same a ?_, fun j hj => ?_, q l' hl' _ post.left⟩,
      fun a ha => (same a ?_).trans (g.same a ha)⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))
    · exact List.mem_append_left _ (List.mem_append_right _ ha)
    · have m : ∀ a ∈ lookOf j, a ∈ looksBut 5 := by
        have := List.all_eq_true.1 (by native_decide : ([2, 3, 4] : List Foe).all (fun j => (lookOf j).all fun a => (looksBut 5).contains a) = true) j hj
        simpa using this
      exact (g.herd.rest j hj).imp
        (fun h => h.same fun d hd => same _ (List.mem_append_right _ (m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))))
        (fun h => h.same fun d hd => same _ (List.mem_append_right _ (m _ (by
          simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (saved_stack ha)))
  by_cases w : Has (offC 5) c.p.ram
  · exact go List.mem_cons_self w (by simp only [List.forall_mem_singleton]; exact fun _ => .inl)
  · have on := six_on g.here.mem w
    have k : (VS.set [0x2E, 0x30, 0x31]).mem (c.p.ram 0x1B) = true := (g.herd.six.resolve_left w) (0x1B, _) (by simp [itemK])
    have it (v : UInt8) (hv : v ∈ ([0x2E, 0x30, 0x31] : List UInt8)) (e : c.p.ram 0x1B = v) : Has (itemC v) c.p.ram := fun d hd => by
      simp only [itemC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact on
      · simp [VS.mem, e]
    have q (v : UInt8) (hv : v ∈ ([0x2E, 0x30, 0x31] : List UInt8)) : ∀ l ∈ [offC 5, itemC v], ∀ r', Has l r' → Has (offC 5) r' ∨ Has itemK r' := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨fun _ => .inl, fun r' h => .inr fun d hd => ?_⟩
      rw [List.mem_singleton.1 hd]
      have : r' 0x1B = v := by simpa [VS.mem] using h (0x1B, .set [v]) (by simp [itemC])
      show (VS.set [0x2E, 0x30, 0x31]).mem (r' 0x1B) = true
      rw [this]; simpa [VS.mem] using hv
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with k | k | k
    · exact go (List.mem_cons_of_mem _ List.mem_cons_self) (it 0x2E (by decide) k) (q 0x2E (by decide))
    · exact go (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (it 0x30 (by decide) k) (q 0x30 (by decide))
    · exact go (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (it 0x31 (by decide) k) (q 0x31 (by decide))

theorem mid_plain : plain (turnC 0) = true := by native_decide

/-- **The fireballs and the six turns**: every live goomba has moved at most once. -/
theorem slots_run {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n0 n1 c.p.ram) : Thru late.spec V c (Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) (n0 + 1) (n1 + 1) c.p.ram) := by
  refine (fire_run h b H).bind fun c1 g1 => ?_
  refine Thru.bind (Q := Goes 0xAF05 (.set [(0 : Foe).x]) (turnC 0) n0 n1 c.p.ram) ?_ fun c2 g2 => ?_
  · refine (way (l := bodyC) (l' := [] ++ turnC 0) mid_first g1.here g1.tl).mono ?_
    rintro c' ⟨h', t', kept, s⟩
    exact ⟨h', Has.unsort (l := turnC 0) t' mid_plain, g1.herd.same kept, fun a ha => (s a ha).trans (g1.same a ha)⟩
  refine Thru.bind (Q := Goes 0xAF08 (.set [(0 : Foe).x]) (turnC 0) (n0 + 1) n1 c.p.ram) ((turn0_run h0 g2.here g2.tl g2.herd.zero).mono fun c' T =>
    ⟨T.here, T.tl, g2.herd.looks (fun a ha => T.others a (List.mem_append_left _ ha)) T.self
      (g2.herd.one.same fun a ha => T.others a (List.mem_append_right _ ha)), fun a ha => (T.same a ha).trans (g2.same a ha)⟩) fun c3 g3 => ?_
  refine (next_run (k := 0) (by decide) g3).bind fun c4 g4 => ?_
  refine Thru.bind (Q := Goes 0xAF08 (.set [(1 : Foe).x]) (turnC 1) (n0 + 1) (n1 + 1) c.p.ram) ((turn1_run h1 g4.here g4.tl g4.herd.zero g4.herd.one).mono fun c' T =>
    ⟨T.here, T.tl, g4.herd.looks T.looks T.zero T.one, fun a ha => (T.same a ha).trans (g4.same a ha)⟩) fun c5 g5 => ?_
  refine (next_run (k := 1) (by decide) g5).bind fun c6 g6 => ?_
  refine (still_run (k := 2) (by decide) g6).bind fun c7 g7 => ?_
  refine (next_run (k := 2) (by decide) g7).bind fun c8 g8 => ?_
  refine (still_run (k := 3) (by decide) g8).bind fun c9 g9 => ?_
  refine (next_run (k := 3) (by decide) g9).bind fun c10 g10 => ?_
  refine (still_run (k := 4) (by decide) g10).bind fun c11 g11 => ?_
  exact (next_run (k := 4) (by decide) g11).bind fun c12 g12 => six_run g12

#print axioms slots_run
end Smb.Level.Surface
