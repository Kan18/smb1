import Smb.Level.Play.AcheTimersRun
import Smb.Level.Play.AcheTimersFoes
import Smb.Level.Play.AcheTimersTail
import Smb.Level.Play.Shrink

/-!
# While he is hurt `$79E` and `$791` stand still

`Area.aching_timers`: one frame with `$0E` = `$A` and `$747` at `$CA` or more, in any area that fits `clock`. Behind the hit `$79E` is 8, and nobody hurts a Mario whose `$79E` is not 0. The checks are in `AcheTimersRun`,
`AcheTimersFoes` and `AcheTimersTail`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
namespace Idle
open Shrink

def Rests (r r' : Ram) : Prop := ∀ i ∈ twoT, r' i = r i

/-- Up to the enemies: the frame was paused, or `$0E` is not 8 there and the timers have not run. -/
theorem own_leg {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (hst : ∀ d ∈ acheSt, d.2.mem (c.p.ram d.1) = true) :
    Thru passing.spec [] c fun c' => passing.Ran Rests c.p.ram c' ∨ Shrink.Mid 0xAEF6 0xF9 tailSt c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Rests c.p.ram c'.p.ram := by
  refine (passing.start idle_start h hf h2 mem).bind fun c1 R => ?_
  have f1 : passing.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) passing_limits (Area.routine passing_loader) _ _ _ _ idle_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l' e' box same t =>
    obtain rfl := Option.some.inj e'
    obtain ⟨y, hy, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    have w2 : ∀ i ∈ idleT.held, c2.p.ram i = c.p.ram i := fun i hi => (t.2.1 i hi).trans (R.same i (List.mem_append_right _ hi))
    have s2 : ∀ i ∈ saved, c2.p.ram i = c.p.ram i := fun i hi => (same i hi).trans (R.same i (List.mem_append_left _ hi))
    have f3 : passing.Fit (gateBox acheSt) c2 := by
      refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
      · rw [w2 _ ((by decide : ∀ d ∈ acheSt.map (·.1), d ∈ idleT.held) _ (List.mem_map.2 ⟨d, hd, rfl⟩))]; exact hst d hd
    refine (Thru.drop (Area.trip passing_limits (Area.routine passing_loader) ownJs _ _ _ _ own_ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f3
      (Needs2.trivial (fun j hj r => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact True.intro
        · rw [List.mem_singleton.1 hj]; exact True.intro) _))).mono fun c' T => ?_
    cases T with
    | done a b m' e s t =>
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      rcases Trip.gate t with t | ⟨_, _, _, _, t⟩
      · exact .inl ⟨a, b, m', e, fun i hi => (s i hi).trans (s2 i hi), fun i hi => ((h1.trans t).1 i (List.mem_append_left _ hi)).trans (w2 i (List.mem_append_left _ hi))⟩
      · cases t.1
    | fit l' e' box s t =>
      obtain rfl := Option.some.inj e'
      obtain ⟨b, hb, f'⟩ := box
      obtain rfl := List.mem_singleton.1 hb
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      obtain ⟨p, q, h3, d, t⟩ := Trip.goes t
      have d : Tocked p q := d
      have st (i : UInt16) (hi : i ∈ idleT.held) : p i = c.p.ram i := ((h1.trans h3).1 i hi).trans (w2 i hi)
      have k : ownT.Still q c'.p.ram := t.2
      have own (i : UInt16) (hi : i ∈ twoT ++ [0x746, 0x7F8]) : c'.p.ram i = c.p.ram i :=
        (k.1 i ((by decide : ∀ i ∈ twoT ++ [0x746, 0x7F8], i ∈ ownT.held) i hi)).trans ((d.2.2.2 i ((by decide : ∀ i ∈ twoT ++ [0x746, 0x7F8], i ≠ 0x747) i hi)
          ((by decide : ∀ i ∈ twoT ++ [0x746, 0x7F8], i ≠ 0x09) i hi)).trans (st i ((by decide : ∀ i ∈ twoT ++ [0x746, 0x7F8], i ∈ idleT.held) i hi)))
      refine .inr ⟨(Shrink.Mid.of_fit (l := []) (by decide) f').with fun e he => ?_, fun i hi => (s i hi).trans (s2 i hi), fun i hi => own i (List.mem_append_left _ hi)⟩
      simp only [tailSt, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · show early.2.mem (c'.p.ram 0x746) = true
        rw [own 0x746 (by decide)]; exact hst early (by simp [acheSt])
      · have z : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using hst (0x0E, .set [0xA]) (by simp [acheSt])
        rcases k.2 (0x0E, .set [2, 3, 4, 5, 6]) (List.mem_singleton.2 rfl) with u | u
        · have u : c'.p.ram 0x0E = q 0x0E := u
          rw [d.2.2.2 0x0E (by decide) (by decide), st 0x0E (by decide), z] at u
          simp [VS.mem, u]
        · have u : c'.p.ram 0x0E = 2 ∨ c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5 ∨ c'.p.ram 0x0E = 6 := by simpa [VS.mem] using u
          rcases u with u | u | u | u | u <;> simp [VS.mem, u]
      · have z := within_iff.1 (mem_bytes.1 (hst (0x747, bytes (within 0xCA 0xFF)) (by simp [acheSt])))
        have e : c'.p.ram 0x747 = c.p.ram 0x747 - 1 := (k.1 0x747 (by decide)).trans (d.2.1.trans (by rw [st 0x747 (by decide)]))
        have n : (c.p.ram 0x747 - 1).toNat = (c.p.ram 0x747).toNat - 1 := UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (Nat.le_trans (by decide) z.1))
        have l1 : 202 ≤ (c.p.ram 0x747).toNat := z.1
        have l2 : (c.p.ram 0x747).toNat ≤ 255 := z.2
        refine mem_bytes.2 (within_iff.2 ?_)
        show 201 ≤ (c'.p.ram 0x747).toNat ∧ (c'.p.ram 0x747).toNat ≤ 254
        rw [e, n]; omega
      · show hundreds.2.mem (c'.p.ram 0x7F8) = true
        rw [own 0x7F8 (by decide)]; exact hst hundreds (by simp [acheSt])

/-- The game timer writes neither. -/
theorem rest_two {a b : Ram} : ∀ j ∈ effs2 (restJs acheT), (j.2.1 a b → Rests a b) ∧ j.2.2 = acheT := by
  have out : ∀ i ∈ twoT, (i < 0x800 ∧ i ≠ 0x787) ∧ inRanges (digitWrites 0xF7) i = false := by decide
  intro j hj
  simp only [effs2, restJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact ⟨fun ef i _ => congrFun (show b = a from ef) i, rfl⟩
  · refine ⟨fun ef i hi => ?_, rfl⟩
    obtain ⟨m, e, k⟩ := ef
    exact (k.same _ (out i hi).1.1 (out i hi).2).trans (e.2.2 _ (out i hi).1.1 (out i hi).1.2)
  · exact ⟨fun ef i _ => congrFun (show b = a from ef) i, rfl⟩

theorem rests_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (hst : ∀ d ∈ acheSt, d.2.mem (c.p.ram d.1) = true) : Thru passing.spec [] c (passing.Ran Rests c.p.ram) := by
  refine (own_leg h hf h2 mem hst).bind fun c1 R => ?_
  rcases R with R | ⟨m1, s1, r1⟩
  · exact Thru.here R.here.bad (R.mem.quiet passing_limits) R
  refine (leg (m := foesT) (js := []) foesT_ok (by decide) (by decide) (by simp) m1).bind fun c2 ⟨m2, s2, t2⟩ => ?_
  have k2 : ∀ i ∈ foesT.held, c2.p.ram i = c1.p.ram i := t2.2.1
  have m2' : Shrink.Mid 0xAF10 0xF9 tailSt c2 := m2.with fun d hd => by
    rw [k2 _ ((by decide : ∀ a ∈ tailSt.map (·.1), a ∈ foesT.held) _ (List.mem_map.2 ⟨d, hd, rfl⟩))]
    exact m1.cells d (List.mem_append_left _ hd)
  refine (last_leg (m := acheT) (js := restJs acheT) tailT_ok Shrink.rest_free m2').mono fun c3 R =>
    ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), fun i hi => ?_⟩
  have q := Trip.run (Q := Rests c2.p.ram) (fun y k => (k : acheT.Still _ _).1) (fun j hj x y z q ef k i hi => by
    have w := rest_two (a := x) (b := y) j hj
    rw [w.2] at k
    exact ((k.1 i hi).trans (w.1 ef i hi)).trans (q i hi)) R.rel
  exact ((q i hi).trans (k2 i (List.mem_append_left _ hi))).trans (r1 i hi)
end Idle
open Idle Shrink

theorem Area.aching_timers {A : Area} (hA : A.fitsClock = true) {c c' : Plan.Core} {n : Nat} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (tick : Tick oneOne c n c')
    (h100 : 100 ≤ count c.p.ram) (e : c.p.ram 0x0E = 0xA) (h7 : 0xCA ≤ c.p.ram 0x747) : c'.p.ram 0x79E = c.p.ram 0x79E ∧ c'.p.ram 0x791 = c.p.ram 0x791 := by
  have E := Area.ending_entry hA he t
  have hst : ∀ d ∈ acheSt, d.2.mem (c.p.ram d.1) = true := by
    intro d hd
    simp only [acheSt, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · show (VS.set [0]).mem (c.p.ram 0x746) = true; simp [VS.mem, h0]
    · simp [VS.mem, e]
    · exact mem_bytes.2 (within_iff.2 ⟨UInt8.le_iff_toNat_le.1 h7, Nat.le_of_lt_succ (c.p.ram 0x747).toNat_lt⟩)
    · exact hundred t.digits h100
  have x := ((passing_tick (R := Rests) E fun d h hf er => rests_body h hf (er ▸ E.ram.two) (er ▸ E.ram.mem) (er ▸ hst)).2 n c' tick).2.ram.2
  exact ⟨x _ (by decide), x _ (by decide)⟩

#print axioms Area.aching_timers
end Smb.Level.Play
