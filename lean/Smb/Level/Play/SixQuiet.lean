import Smb.Level.Play.Prize
import Smb.Level.Play.SixHead
import Smb.Level.Play.SixIdle
import Smb.Level.Play.SixFoes
import Smb.Level.Play.SixTail

/-!
# The number of the sixth slot stays 0

`Area.six_quiet`: a frame of any area that fits `clock`, in normal control or in one of his interruptions, with no power-up in a block or in the sixth slot, that slot empty or with one of the two flags, and `$131` = 0:
`$131` is 0 behind it.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

namespace Prize
open Smb.Level.Play.Idle

/-- What the sixth slot holds can not score. -/
def Mute (r : Ram) : Prop := r 0x14 = 0 ∨ r 0x1B = 0x30 ∨ r 0x1B = 0x31

theorem Mute.alt {r : Ram} (h : Mute r) : ∃ l ∈ sixAlts, ∀ d ∈ l, d.2.mem (r d.1) = true := by
  rcases h with h | h | h
  · exact ⟨_, List.mem_cons_self, fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, h]⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, h]⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, h]⟩

/-- Its number does not start, over a piece. -/
def Quiet (r r' : Ram) : Prop := r' 0x131 = r 0x131

theorem six_tail {c : Plan.Core} (f : upless.Fit (Shrink.box 0xAF35 0xF9 [hundreds, Idle.early]) c) : Thru upless.spec [] c (upless.Ran Quiet c.p.ram) := by
  refine (Thru.drop (Area.trip upless_limits (Area.routine upless_loader) (lastJs sixM) _ _ _ _ six_last (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial (fun j hj r => by
      simp only [lastJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> trivial) _))).mono fun c' T => ?_
  cases T with
  | fit l e => cases e
  | done a b d e s t =>
    refine ⟨a, b, d, e, s, Trip.inv (Q := Quiet c.p.ram) (fun m hm x y k q => ?_) (fun j hj x y ef q => ?_) t rfl⟩
    · have : m = sixM := by
        simp only [effs2, lastJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> rfl
      subst this
      exact (k.1 0x131 List.mem_cons_self).trans q
    · simp only [effs2, lastJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · rw [show y = x from ef]; exact q
      · obtain ⟨m, e, k⟩ := ef
        exact ((k.same _ (by decide) (by decide)).trans (e.2.2 _ (by decide) (by decide))).trans q
      · rw [show y = x from ef]; exact q

/-- **The whole frame**, from the body's start. -/
theorem six_body {e : List UInt8} (ok : sixHeadOk e = true) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (tiles : NoPrize c.p.ram) (u : NoUp c.p.ram) (he : c.p.ram 0x0E ∈ e) (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true)
    (q : Mute c.p.ram) (z : c.p.ram 0x131 = 0) : Thru oneOne [] c fun c' => passing.Ran (fun _ r' => r' 0x131 = 0) c.p.ram c' := by
  have m := bare_of mem tiles u
  rw [← bare_spec]
  refine (bare.start six_start h hf h2 m).bind fun c1 R => ?_
  have r1 : ∀ i ∈ ([0x14, 0x1B, 0x131, 0x746, 0x7F8, 0x0E] : List UInt16), c1.p.ram i = c.p.ram i := fun i hi => R.same i (List.mem_append_right _ hi)
  have f1 : bare.Fit (startBox [Idle.early, (0x0E, .set e)]) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
    · simp [Idle.early, VS.mem, r1 0x746 (by simp), h0]
    · rw [r1 0x0E (by simp)]; simpa [VS.mem] using he
  refine (Thru.drop (Area.trip bare_limits bare_none sixPlayJs _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1
    (Needs2.trivial (fun j hj r => by rw [List.mem_singleton.1 hj]; trivial) _))).bind fun c2 T => ?_
  have up {x : Ram} (m : bare.Mem x) : upless.Mem x := m.widen bare_upless
  cases T with
  | done a b d t s k =>
    rcases Trip.gate k with k | ⟨_, _, _, _, k⟩
    · exact Thru.here a.bad (d.quiet bare_limits) ⟨a, b, (up d).widen upless_passing, t, fun i hi => (s i hi).trans (R.same i (List.mem_append_left _ hi)),
        (k.1 0x131 (by decide)).trans ((r1 _ (by simp)).trans z)⟩
    · cases k.1
  | fit l e' box s k =>
    obtain rfl := Option.some.inj e'
    obtain ⟨y, hy, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    obtain ⟨x, y, k1, ef, k⟩ := Trip.goes k
    have ef : y = x := ef
    subst ef
    have k2 : ∀ i ∈ ([0x14, 0x1B, 0x131, 0x746, 0x7F8] : List UInt16), c2.p.ram i = c.p.ram i := fun i hi =>
      ((k.2.1 i hi).trans (k1.1 i hi)).trans (r1 i (by revert i; decide))
    have q2 : Mute c2.p.ram := by unfold Mute; rw [k2 0x14 (by simp), k2 0x1B (by simp)]; exact q
    obtain ⟨l, hl, al⟩ := q2.alt
    have f2' : bare.Fit (pieceBox 0xAEF6 (sixZero :: l)) c2 := by
      have hh := f2.hold
      refine ⟨f2.code, f2.ctrl, ⟨hh.pc, hh.sp, hh.a, hh.x, hh.y, hh.p, hh.i, hh.bad, fun d hd => ?_, hh.glob, fun _ _ => rfl⟩, f2.mem⟩
      have old : ∀ d ∈ Idle.early :: Shrink.bodyC, d.2.mem (c2.p.ram d.1) = true := fun d hd => by
        have t : ((Idle.early :: Shrink.bodyC).all fun d => (pieceBox 0xAEF6 []).cells.any fun e => e.1 == d.1 && e.2.sub d.2) = true := by native_decide
        obtain ⟨e, he, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 t d hd)
        simp only [Bool.and_eq_true, beq_iff_eq] at k
        rw [← k.1]; exact VS.sub_sound k.2 (hh.cells e he)
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact old Idle.early List.mem_cons_self
        rcases List.mem_cons.1 hd with rfl | hd
        · show (VS.set [0]).mem (c2.p.ram 0x131) = true; rw [k2 0x131 (by simp), z]; rfl
        · exact al d hd
      · exact old d (List.mem_cons_of_mem _ hd)
    refine (hop bare_limits bare_none (List.all_eq_true.1 six_foes l hl) f2').bind fun c3 ⟨f3, s3, q3⟩ => ?_
    refine (hop bare_limits bare_none six_drawn f3).bind fun c4 ⟨f4, s4, q4⟩ => ?_
    have d4 : ∀ i ∈ ([0x131, 0x746, 0x7F8] : List UInt16), c4.p.ram i = c.p.ram i := fun i hi => ((q4.1 i hi).trans (q3.1 i hi)).trans (k2 i (by revert i; decide))
    have known : ∀ d ∈ Idle.early :: Shrink.bodyC, d.2.mem (c4.p.ram d.1) = true := fun d hd => by
      have t : ((Idle.early :: Shrink.bodyC).all fun d => (pieceBox 0xAF35 []).cells.any fun e => e.1 == d.1 && e.2.sub d.2) = true := by native_decide
      obtain ⟨e, he, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 t d hd)
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      rw [← k.1]; exact VS.sub_sound k.2 (f4.hold.cells e he)
    have f5 : upless.Fit (Shrink.box 0xAF35 0xF9 [hundreds, Idle.early]) c4 := by
      have hh := f4.hold
      refine ⟨f4.code, f4.ctrl, ⟨hh.pc, hh.sp, hh.a, hh.x, hh.y, hh.p, hh.i, hh.bad, fun d hd => ?_, (up f4.mem).glob, fun _ _ => rfl⟩, up f4.mem⟩
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · show hundreds.2.mem (c4.p.ram 0x7F8) = true
          rw [d4 _ (by simp)]; exact h1
        · exact known Idle.early (by simp)
      · exact known d (List.mem_cons_of_mem _ hd)
    rw [bare_spec, ← upless_spec]
    refine (six_tail f5).mono fun c5 T => ⟨T.here, T.flags, T.mem.widen upless_passing, T.two, fun i hi => ?_, (show _ = _ from T.rel).trans ((d4 _ (by simp)).trans z)⟩
    exact ((((T.same i hi).trans (s4 i hi)).trans (s3 i hi)).trans (s i hi)).trans (R.same i (List.mem_append_left _ hi))

end Prize
open Prize

/-- **The sixth slot's number does not start.** -/
theorem Area.six_quiet {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (task : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xA ∨ c.p.ram 0x0E = 0xC) (tiles : NoPrize c.p.ram) (p : NoUp c.p.ram) (q : Mute c.p.ram) (z : c.p.ram 0x131 = 0) :
    ∀ n c', Tick oneOne c n c' → c'.p.ram 0x131 = 0 := by
  have e := Area.ending_entry hA he t
  refine fun n c' k => ((Shrink.passing_tick (R := fun _ r' => r' 0x131 = 0) e fun d h hf er => ?_).2 n c' k).2.ram.2
  rw [← er] at task tiles p h0 h100 t q z
  have h1 := hundred t.digits h100
  have two : d.p.ram 0x340 = 0 ∨ d.p.ram 0x773 = 6 := er ▸ e.ram.two
  have mem : passing.Mem d.p.ram := er ▸ e.ram.mem
  rw [passing_oneOne]
  rcases task with k | k
  · exact six_body six_head8 h hf two mem tiles p (by simp [k]) h0 h1 q z
  · exact six_body six_headI h hf two mem tiles p (by rcases k with k | k | k <;> simp [k]) h0 h1 q z

#print axioms Area.six_quiet
end Smb.Level.Play
