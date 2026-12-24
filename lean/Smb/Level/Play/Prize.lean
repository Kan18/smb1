import Smb.Level.Play.PrizeHead
import Smb.Level.Play.PrizeIdle
import Smb.Level.Play.PrizeFoes
import Smb.Level.Play.PrizeTail
import Smb.Level.Play.Shrink
import Smb.Level.Play.Sinks

/-!
# Where no block holds a power-up: one frame

`Area.no_up`, for any area that fits `clock`: in normal control (`$0E` = 8), or while he grows, is hurt or takes a flower (9, `$A`, `$C`), if no tile with a power-up is in the block buffer (`NoPrize`) and the
sixth slot is no power-up (`$1B` ≠ `$2E`, `NoUp`), then behind the frame it is none again, and `$0E` is as before or neither 9 nor `$C`. That `NoPrize` holds behind the frame is not said: the loader draws new
columns, so this is the level's part.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
namespace Prize
open Smb.Level.Play.Idle

/-- **The sixth slot is no power-up.** -/
def NoUp (r : Ram) : Prop := r 0x1B ≠ 0x2E
/-- He has not begun to grow or to take a flower. -/
def Kept (r r' : Ram) : Prop := r' 0x0E = r 0x0E ∨ r' 0x0E ≠ 9 ∧ r' 0x0E ≠ 0xC

theorem Kept.trans {a b c : Ram} (h : Kept a b) (k : Kept b c) : Kept a c := by
  rcases k with k | k
  · unfold Kept; rw [k]; exact h
  · exact .inr k
theorem kept_of {r r' : Ram} (h : Loose taskM.loose r r') : Kept r r' :=
  (h _ (List.mem_singleton.2 rfl)).imp id fun k => by simpa using mem_bytes.1 k

/-- One piece without stations. -/
theorem hop {A : Area} {hints : String} {m : Follow} {x y : Box} {pc : UInt16} (hl : A.limitsOk = true) (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!)
    (ok : A.tripOk hints (some (pc, [y])) none m [] [x] [] = true) {c : Plan.Core} (f : A.Fit x c) :
    Thru A.spec [] c fun c' => A.Fit y c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ m.Still c.p.ram c'.p.ram := by
  refine (Thru.drop (Area.trip (js := []) hl ext _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f trivial)).mono fun c' T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
    obtain rfl := Option.some.inj e
    obtain ⟨z, hz, g⟩ := box
    obtain rfl := List.mem_singleton.1 hz
    exact ⟨g, same, t.2⟩

theorem bare_none (i : Nat) (hi : i < bare.ext.size) : ProcSpec bare.spec V bare.rels bare.G bare.Base bare.ext[i]! := by
  rw [bare_ext] at hi; omega

/-- The timer and the loader. -/
theorem tail_piece {c : Plan.Core} (f : upless.Fit (Shrink.box 0xAF35 0xF9 [hundreds, Idle.early]) c) :
    Thru upless.spec [] c (upless.Ran Kept c.p.ram) := by
  refine (Thru.drop (Area.trip upless_limits (Area.routine upless_loader) (lastJs taskM) _ _ _ _ last_ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial (fun j hj r => by
      simp only [lastJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> trivial) _))).mono fun c' T => ?_
  cases T with
  | fit l e => cases e
  | done a b d e s t =>
    refine ⟨a, b, d, e, s, Trip.inv (Q := Kept c.p.ram) (fun m hm x y k q => ?_) (fun j hj x y ef q => ?_) t (.inl rfl)⟩
    · have : m = taskM := by
        simp only [effs2, lastJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> rfl
      subst this
      exact q.trans (kept_of k.2)
    · simp only [effs2, lastJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · rw [show y = x from ef]; exact q
      · obtain ⟨m, e, k⟩ := ef
        have : y 0x0E = x 0x0E := (k.same _ (by decide) (by decide)).trans (e.2.2 _ (by decide) (by decide))
        unfold Kept; rw [this]; exact q
      · rw [show y = x from ef]; exact q

/-- **The whole frame**, from the body's start. -/
theorem plain_body {e : List UInt8} {hints : String} (ok : headOk hints e = true) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (tiles : NoPrize c.p.ram) (u : NoUp c.p.ram) (he : c.p.ram 0x0E ∈ e) (h0 : c.p.ram 0x746 = 0) (h1 : hundreds.2.mem (c.p.ram 0x7F8) = true) :
    Thru oneOne [] c fun c' => passing.Ran (fun r r' => NoUp r' ∧ Kept r r') c.p.ram c' := by
  have m := bare_of mem tiles u
  rw [← bare_spec]
  refine (bare.start start_ok h hf h2 m).bind fun c1 R => ?_
  have r1 : ∀ i ∈ ([0x746, 0x7F8, 0x0E] : List UInt16), c1.p.ram i = c.p.ram i := fun i hi => R.same i (List.mem_append_right _ hi)
  have f1 : bare.Fit (startBox [Idle.early, (0x0E, .set e)]) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
    · simp [Idle.early, VS.mem, r1 0x746 (by simp), h0]
    · rw [r1 0x0E (by simp)]; simpa [VS.mem] using he
  refine (Thru.drop (Area.trip bare_limits bare_none playJs _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1
    (Needs2.trivial (fun j hj r => by rw [List.mem_singleton.1 hj]; trivial) _))).bind fun c2 T => ?_
  have step {x y : Ram} (k : taskM.Still x y) : Kept x y ∧ y 0x7F8 = x 0x7F8 := ⟨kept_of k.2, k.1 _ (by decide)⟩
  have up {x : Ram} (m : bare.Mem x) : upless.Mem x := m.widen bare_upless
  cases T with
  | done a b d t s q =>
    rcases Trip.gate q with q | ⟨_, _, _, _, q⟩
    · refine Thru.here a.bad (d.quiet bare_limits) ⟨a, b, (up d).widen upless_passing, t, fun i hi => (s i hi).trans (R.same i (List.mem_append_left _ hi)), upless_no (up d), ?_⟩
      have k := (step q).1
      unfold Kept at k; rw [r1 0x0E (by simp)] at k; exact k
    · cases q.1
  | fit l e' box s q =>
    obtain rfl := Option.some.inj e'
    obtain ⟨z, hz, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hz
    obtain ⟨x, y, k1, ef, q⟩ := Trip.goes q
    have ef : y = x := ef
    subst ef
    have k2 : Kept c.p.ram c2.p.ram ∧ c2.p.ram 0x7F8 = c.p.ram 0x7F8 := by
      have k := (step k1).1.trans (step q.2).1
      refine ⟨?_, ((step q.2).2.trans (step k1).2).trans (r1 _ (by simp))⟩
      unfold Kept at k ⊢; rw [r1 0x0E (by simp)] at k; exact k
    refine (hop bare_limits bare_none foes_ok f2).bind fun c3 ⟨f3, s3, q3⟩ => ?_
    refine (hop bare_limits bare_none drawn_ok f3).bind fun c4 ⟨f4, s4, q4⟩ => ?_
    have d4 : c4.p.ram 0x7F8 = c.p.ram 0x7F8 := ((step q4).2.trans (step q3).2).trans k2.2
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
          rw [d4]; exact h1
        · exact known Idle.early (by simp)
      · exact known d (List.mem_cons_of_mem _ hd)
    rw [bare_spec, ← upless_spec]
    refine (tail_piece f5).mono fun c5 T => ⟨T.here, T.flags, T.mem.widen upless_passing, T.two, fun i hi => ?_, upless_no T.mem, ?_⟩
    · exact ((((T.same i hi).trans (s4 i hi)).trans (s3 i hi)).trans (s i hi)).trans (R.same i (List.mem_append_left _ hi))
    · exact ((k2.1.trans (step q3).1).trans (step q4).1).trans T.rel

end Prize
open Prize

/-- **No power-up comes out where no block has one**, in one frame of any area that fits `clock`. -/
theorem Area.no_up {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (task : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xA ∨ c.p.ram 0x0E = 0xC) (tiles : NoPrize c.p.ram) (p : NoUp c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => passing.Between r ∧ NoUp r ∧ Kept c.p.ram r) c' := by
  have e := Area.ending_entry hA he t
  refine Shrink.passing_tick (R := fun r r' => NoUp r' ∧ Kept r r') e fun d h hf er => ?_
  rw [← er] at task tiles p h0 h100 t
  have h1 := hundred t.digits h100
  have two : d.p.ram 0x340 = 0 ∨ d.p.ram 0x773 = 6 := er ▸ e.ram.two
  have mem : passing.Mem d.p.ram := er ▸ e.ram.mem
  rw [passing_oneOne]
  rcases task with k | k
  · exact plain_body head8_ok h hf two mem tiles p (by simp [k]) h0 h1
  · exact plain_body headI_ok h hf two mem tiles p (by rcases k with k | k | k <;> simp [k]) h0 h1

#print axioms Area.no_up
end Smb.Level.Play
