import Smb.Level.Surface.FootKeep
import Smb.Level.Surface.UnitCross
import Smb.Level.Surface.UnitBox
import Smb.Level.Surface.PoleStrike
import Smb.Level.Surface.BedCellsBrow

/-!
# His footing short of the pole: the map and the runs

* `Mapping.soled`: the map that is carried says `Soled` and `Bare`, behind his movement too if the cells `low` are as they were.
* `strike_foes`: `collide_run` with `Strike` at the enemies. The check `runOk` is asked for in the form it has there.
* `to_routine_with`: `to_routine_time` for any cells `w` more that pass the three checks `Follows w`; `Steers.crossing`: on to the collision.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface.Falling
open Smb.Level.Room (lower)

/-! ## The map -/

private theorem early_soles : (soles24.all fun a => Bed.early.any fun n => n.toUInt16 == a) = true := by native_decide
theorem Mapping.floors {r : Ram} (h : Mapping r) : ∀ a ∈ soles24, r a = 0x54 := by
  intro a ha
  obtain ⟨n, hn, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 early_soles a ha)
  rw [← beq_iff_eq.1 e]; exact h.celled.floors (List.mem_append_left _ hn)

/-- Pixel 3072 to 3327: page `$0C`. -/
theorem page_c {q : Ram} (lo : 786432 ≤ placeR q) (hi : placeR q < 851968) : q 0x6D = 0x0C := by
  unfold placeR at lo hi
  have h1 := (q 0x6D).toNat_lt; have h2 := (q 0x86).toNat_lt; have h3 := (q 0x400).toNat_lt
  refine UInt8.toNat_inj.1 ?_
  show (q 0x6D).toNat = 12; omega

/-- **Floor under him and no coin at his head**: `r` is a state the map is known of, `q` a later one with the same cells `low`, in which he is at pixel 3072 to 3327. -/
theorem Mapping.soled {r q : Ram} (h : Mapping r) (e : ∀ a ∈ Steer.low, q a = r a) (lo : 786432 ≤ placeR q) (hi : placeR q < 851968) : Soled q ∧ Falling.Bare q := by
  refine ⟨⟨fun a ha => (e a (List.mem_append_right _ ha)).trans (h.floors a ha), .inr (.inl (by rw [page_c lo hi]; decide))⟩, fun a ha => ?_⟩
  rw [e a (List.mem_append_left _ ha)]
  refine h.coins a ?_
  simp only [restRows, headRows, brows, List.mem_append] at ha ⊢
  exact .inl (ha.elim (fun h => .inl (.inr h)) .inr)

/-! ## The collision, to the enemies -/
namespace Falling

private theorem no_gates : (collides.all fun j => j.1 != .gate) = true := rfl
private theorem back_plain : plain (homeC ++ bodyC) = true := by native_decide
private theorem foes_plain : plain bodyC = true := by native_decide

/-- The first half of `collide_run`. -/
theorem collides_runs (ok : runOk = true) {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (m : Has behindC c.p.ram) : Thru late.spec V c (Runs (effs2 collides) c.p.ram) :=
  body_goes (l := homeC ++ bodyC) ok back_plain collides_free (fun s hs => by simpa using List.all_eq_true.1 no_gates s hs) h m

/-- The second half, from any run through `collides`. -/
theorem runs_foes {r : Ram} {d : Plan.Core} (R : Runs (effs2 collides) r d) (e8 : r 0x0E = 8) :
    Thru late.spec V d fun e => Here 0xAEF6 0xF9 .top e ∧ Has bodyC e.p.ram ∧ (∀ a ∈ saved, e.p.ram a = r a) ∧ gliding.Still d.p.ram e.p.ram := by
  obtain ⟨g, k, s, t⟩ := R
  have e4 := collides_mode t e8
  refine (body_goes (js := []) (st := (0x0E, .set [3, 4, 8]) :: (homeC ++ bodyC)) (l := bodyC) glide_ok foes_plain (by simp) (by simp) g (fun x hx => ?_)).mono
    fun z ⟨g', k', s', t'⟩ => ⟨g', k', fun a ha => (s' a ha).trans (s a ha), t'.2⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · simpa [VS.mem] using e4
  · exact k x hx

/-- At the enemies `Strike` is as it was, while he is in normal control. -/
theorem Strike.glides {q d e : Ram} (S : Strike q d) (s : gliding.Still d e) (e8 : e 0x0E = 8) : Strike q e := by
  have d8 : d 0x0E = 8 := by
    rcases Steer.glide_mode s with g | g
    · exact g.symm.trans e8
    · rw [e8] at g; exact absurd g (by decide)
  have off : d 0x0E ≠ 4 := by rw [d8]; decide
  have v : ∀ i ∈ vert ++ 0x1D :: calm, e i = d i := still_cells s (by native_decide)
  have g : Still d e := still_cells s (by native_decide)
  have w (i : UInt16) (h : i ∈ vert ++ 0x1D :: calm) := v i h
  refine ⟨.inl ((S.low.resolve_right off).trans (.of_same fun i hi => v i (List.mem_append_left _ hi))), fun k => .inl ?_⟩
  have k := (S.sunk k).resolve_right off
  refine ⟨(w _ (by decide)).trans k.stands, (w _ (by decide)).trans k.height, (w _ (by decide)).trans k.speed, (w _ (by decide)).trans k.frac, fun i hi => ?_,
    k.aside.imp (·.trans g) fun ⟨x, y, h1, h2, h3⟩ => ⟨x, y, h1, h2, h3.trans g⟩⟩
  by_cases z : i = 0x0E
  · subst z; exact (e8.trans d8.symm).trans (k.same _ hi)
  · exact (w i (by revert i; decide)).trans (k.same i hi)

/-- **From behind his movement to the enemies**, as `collide_run`, with floor under him: while he stays in normal control he has landed if his feet were in it. -/
theorem strike_foes (ok : runOk = true) {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (m : Has behindC c.p.ram) (f : Soled c.p.ram) (n : Bare c.p.ram) :
    Thru late.spec V c fun e => (Here 0xAEF6 0xF9 .top e ∧ Has bodyC e.p.ram ∧ (∀ a ∈ saved, e.p.ram a = c.p.ram a) ∧ Collided c.p.ram e.p.ram) ∧
      (e.p.ram 0x0E = 8 → Strike c.p.ram e.p.ram) := by
  have b : Has (homeC ++ bodyC) c.p.ram := fun d hd => m d (by
    simp only [behindC, List.mem_cons]; exact .inr (.inr (.inr hd)))
  refine (strike_collides h b f n fun _ => collides_runs ok h m).bind fun d ⟨R, S⟩ => ?_
  exact (runs_foes R (by simpa [VS.mem] using m (0x0E, .set [8]) List.mem_cons_self)).mono fun e ⟨g, k, s, t⟩ => ⟨⟨g, k, s, d.p.ram, R.2.2.2, t⟩, S.glides t⟩

#print axioms strike_foes
end Falling
#print axioms Mapping.soled
end Smb.Level.Surface

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Room (lower)
open Smb.Level.Surface.Soon

/-! ## From the start of the frame, with more cells -/

private theorem cell_clock : ∀ a ∈ cells, a < 0x800 ∧ inRanges clockRanges a = false := by
  have : (cells.all fun a => decide (a < 0x800) && !inRanges clockRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem stack_plain : plain ((0x0E, .set [8]) :: stackC) = true := by native_decide
private theorem st_all : ∀ d ∈ stSteer, d.1 ∈ all := by
  have : (stSteer.all fun d => all.contains d.1) = true := by native_decide
  intro d hd; simpa using List.all_eq_true.1 this d hd
private theorem cell_nine : ∀ a ∈ all ++ timeCells, a ≠ 0x09 := by
  have : ((all ++ timeCells).all fun a => a != 0x09) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
theorem Follows.clear {w : List UInt16} (F : Follows w) : ∀ a ∈ w, a < 0x800 ∧ inRanges clockRanges a = false ∧ inRanges moveRanges a = false ∧ a ≠ 9 := by
  intro a ha
  have := List.all_eq_true.1 F.out a ha
  simpa using this

section
attribute [local irreducible] late cells all ticks

/-- **From the start of a frame to his routine**, or a paused frame: `to_routine_time`, and the cells `w` stay. -/
theorem to_routine_with {w : List UInt16} (F : Follows w) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : late.Mem c.p.ram) (st : Has stSteer c.p.ram) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09 ∧ ∀ a ∈ w, c'.p.ram a = c.p.ram a) ∨
      (Steers c.p.ram c' ∧ Clocked c.p.ram c'.p.ram ∧ c'.p.ram 0x09 = c.p.ram 0x09 + 1 ∧ ∀ a ∈ w, c'.p.ram a = c.p.ram a) := by
  have inT {a : UInt16} (h : a ∈ allT) : a ∈ allT ++ w := List.mem_append_left _ h
  have inW {a : UInt16} (h : a ∈ w) : a ∈ allT ++ w := List.mem_append_right _ h
  refine (late.start F.start h hf h2 m).bind fun c1 R => ?_
  have f1 : late.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ F.gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    have w2 : ∀ a ∈ allT ++ w, c2.p.ram a = c.p.ram a := fun a ha => (t.2.1 a ha).trans (R.same a (List.mem_append_right _ ha))
    have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
    have f3 : late.Fit (gateBox stSteer) c2 := by
      refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
      · rw [w2 _ (inT (allT_all (st_all d hd)))]; exact st d hd
    refine (Thru.drop (Area.trip late_limits (Area.routine late_loader) (lowJs w) _ _ _ _ F.head (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f3
      (Needs2.trivial (fun j hj r => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact True.intro
        rcases List.mem_cons.1 hj with rfl | hj
        · exact True.intro
        · rw [List.mem_singleton.1 hj]; exact True.intro) _))).mono fun c' T => ?_
    cases T with
    | done a b m e s t =>
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      rcases Trip.gate t with t | ⟨_, _, _, _, t⟩
      · have k : ∀ a ∈ allT ++ w, c'.p.ram a = c.p.ram a := fun a ha => ((h1.trans t).1 a ha).trans (w2 a ha)
        exact .inl ⟨⟨a, b, m, e, fun a ha => (s a ha).trans (s2 a ha), fun a ha => k a (inT (allT_all ha))⟩, k _ (inT allT_nine), fun a ha => k a (inW ha)⟩
      · obtain ⟨_, _, _, _, t⟩ := Trip.must t
        cases t.1
    | fit l e box s t =>
      obtain rfl := Option.some.inj e
      obtain ⟨b, hb, f'⟩ := box
      obtain rfl := List.mem_singleton.1 hb
      obtain ⟨h, k⟩ := Here.of_fit (x := .top) f'
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      obtain ⟨p, q, h3, d, t⟩ := Trip.goes t
      have d : Ticked p q := d
      have st : ∀ a ∈ allT ++ w, p a = c.p.ram a := fun a ha => ((h1.trans h3).1 a ha).trans (w2 a ha)
      obtain ⟨p', q', h4, d', t⟩ := Trip.must t
      have d' : Counted p' q' := d'
      have t' := t
      have t : ∀ a ∈ allT ++ w, a ≠ 0x09 → c'.p.ram a = q a := fun a ha n => (t.2.1 a ha).trans ((d'.2 a n).trans (h4.1 a ha))
      have t9 : c'.p.ram 0x09 = q 0x09 + 1 := (t'.2.1 _ (inT allT_nine)).trans (by rw [d'.1, h4.1 _ (inT allT_nine)])
      have na {a : UInt16} (ha : a ∈ all) : a ≠ 0x09 := cell_nine a (List.mem_append_left _ ha)
      refine .inr ⟨⟨h, fun d hd => k.unsort stack_plain d (List.mem_cons_of_mem _ hd), fun a ha => (s a ha).trans (s2 a ha), fun a ha => ?_, fun a ha => ?_⟩, fun a ha => ?_, ?_, fun a ha => ?_⟩
      · have := cell_clock a ha
        exact (t a (inT (allT_all (all_cell ha))) (na (all_cell ha))).trans ((d.same a this.1 this.2).trans (st a (inT (allT_all (all_cell ha)))))
      · rw [t a (inT (allT_all (all_tick ha))) (na (all_tick ha)), d.ticks a ha, st a (inT (allT_all (all_tick ha)))]
      · have o := time_out a ha
        exact (t a (inT (allT_time ha)) (cell_nine a (List.mem_append_right _ ha))).trans ((d.same a o.1 o.2.2.2).trans (st a (inT (allT_time ha))))
      · rw [t9, d.same _ (by decide) (by decide), st _ (inT allT_nine)]
      · have o := F.clear a ha
        exact (t a (inW ha) o.2.2.2).trans ((d.same a o.1 o.2.1).trans (st a (inW ha)))
end

/-! ## On to the collision -/

private theorem out_post : ∀ i ∈ coinCells, i < 0x800 ∧ inRanges moveRanges i = false := by decide
private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem coin_foe : ∀ i ∈ coinCells, i ∈ foes := by
  have : (coinCells.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges moveRanges a = false := by decide

/-- **From his routine to the collision** (the second half of `cross8` and `to_collision`), and what his movement does not write stays. -/
theorem Steers.crossing {r : Ram} {c : Plan.Core} (k : Steers r c) (kt : Clocked r c.p.ram) (k9 : c.p.ram 0x09 = r 0x09 + 1) (st : Has stSteer c.p.ram)
    (z6 : c.p.ram 0x756 = 0) (dry : Fall.Dry c.p.ram) (falls : Fall.Falls c.p.ram) (steady : Steady c.p.ram) :
    Thru late.spec V c fun d => Crossing r c.p.ram d ∧ ∀ a, a < 0x800 → inRanges moveRanges a = false → d.p.ram a = c.p.ram a := by
  have eng : c.p.ram 0x0E = 8 := by simpa [VS.mem] using st (0x0E, .set [8]) (by simp [stSteer])
  have eng7 : c.p.ram 0x747 = 0 := by simpa [VS.mem] using st (0x747, .set [0]) (by simp [stSteer])
  refine (boxes c k.here k.stack eng steady).mono fun c2 ⟨⟨h2, k2, m2⟩, bx⟩ => ⟨?_, m2.same⟩
  have sm := m2.same
  exact {
    here := h2, stack := k2, steered := ⟨k.same, k.ticks⟩, moved := m2, box := bx
    steer := st.same fun d hd => by
      simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact sm _ (by decide) (by decide)
    falls := by
      have g : Fall.Falls (moveRam c.p.ram) := by
        rw [Stride.moveRam_eq]
        exact move_falls' dry falls (by rw [eng]; decide)
      exact g.congr fun i hi => m2.agree i (by revert i; decide)
    time := fun i hi => (sm i (time_out i hi).1 (time_out i hi).2.1).trans (kt i hi)
    base := fun i hi => (sm i (saved_out i hi).1 (saved_out i hi).2).trans (k.saved i hi)
    turn := (sm _ (by decide) (by decide)).trans k9
    free := (sm _ (by decide) (by decide)).trans eng7
    small := (sm _ (by decide) (by decide)).trans z6
    coins := fun i hi => (sm i (out_post i hi).1 (out_post i hi).2).trans (k.same i (foe_cell (coin_foe i hi)))
    held := fun i hi => (sm i (kept_out i hi).1 (kept_out i hi).2).trans (k.same i (foe_cell (foe_kept i hi))) }

#print axioms to_routine_with
#print axioms Steers.crossing
end Smb.Level.Surface.Steer
