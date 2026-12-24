import Smb.Level.Play.DueCut
import Smb.Level.Play.Progress

/-!
# The loader does its tasks in time

`loadJoint0` is the loader's cut for a frame that gets there with `$773` = 0. Then a visit in which nothing happens has a reason (`Undue`): no task is left, and
fewer than 32 pixels were scrolled. So the loader keeps up with the screen (`Keel`):

* `gap`: the loader's place (`ahead`: its column, the pair in work, and `$73D`) is 384 pixels from the screen's left edge, exactly;
* `count`: with `t` tasks left (`$71F`), `$73D + 3 t` is at most 23; with none left `$73D` is at most 31.

`Keel 0` holds between two frames, `Keel 3` between the scroll and the loader.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Sim.Reader (nxt upd upd_same upd_other nz_4)

/-- The loader is not called, as no task is left and the next pair of columns is not due. -/
def Undue (r r' : Ram) : Prop := (∀ a ∈ loading.held, r' a = r a) ∧ r 0x71F = 0 ∧ (r 0x73D - 0x20) &&& 0x80 ≠ 0
/-- It does one task. -/
def Tasked (fin : UInt8) (col : Nat) (r r' : Ram) : Prop :=
  r' 0x71A = r 0x71A ∧ r' 0x71C = r 0x71C ∧ Ticked fin col r r' ∧
    (r 0x71F ≠ 0 ∧ r' 0x73D = r 0x73D ∨ r 0x71F = 0 ∧ 0x20 ≤ r 0x73D ∧ r' 0x73D = r 0x73D - 0x20)

open Ins Scroll in
/-- `Area.load_call` (its proof is a copy of that one's) with what it does show: the visit was `Tasked`. -/
theorem Area.load_tasked {A : Area} (hl : A.limitsOk = true) {cs : Cells} (hf : A.loadFitsAt cs = true) (E : A.Loads)
    {more : List UInt16} (hmore : A.loadKeeps more = true) {x : Box} {c : Plan.Core}
    (hpre : (loadCut A.G A.ext[0]!).pre x = true) (f : A.Fit x c) (hlim : ∀ d ∈ cs, d.2.mem (c.p.ram d.1) = true) {a p : UInt8} {m : Ram}
    (hm : ∀ i, i ≠ 0x73D → m i = c.p.ram i) (hp : p &&& 0x3C = 0x24)
    (hd : c.p.ram 0x71F ≠ 0 ∧ m 0x73D = c.p.ram 0x73D ∨
      c.p.ram 0x71F = 0 ∧ 0x20 ≤ c.p.ram 0x73D ∧ m 0x73D = c.p.ram 0x73D - 0x20) :
    ∀ c1, Is c.p.prg ⟨0xAF8F, a, c.p.regs.x, c.p.regs.y, 0xF9, p⟩ m c1 →
      Thru A.spec V c1 fun c' => (∃ y ∈ (loadCut A.G A.ext[0]!).after x, A.Fit y c') ∧ Tasked A.listEnd A.lastCol c.p.ram c'.p.ram ∧
        (∀ a ∈ more, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  simp only [Area.loadKeeps, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hmore
  have B {a v} (h : loadCode.contains (a, v) = true) := load_byte f.code (a := a) (v := v) h
  simp only [loadCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨hs, hpf⟩, _⟩, h340⟩, hlt⟩ := hpre
  have z340 : c.p.ram 0x340 = 0 := by
    simpa [has, VS.mem] using VS.sub_sound h340 (known_mem f.hold 0x340)
  unfold Area.loadFitsAt at hf
  cases hq : A.ext[0]? with
  | none => rw [hq] at hf; cases hf
  | some q =>
  have hq' : A.ext[0]! = q := by rw [getElem!_def, hq]
  rw [hq] at hf
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq,
    List.mem_range, List.contains_eq_mem] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e, he, hle⟩, hex⟩, hab⟩, hpr⟩, hk⟩, hk'⟩, hfree⟩, hcs⟩ := hf
  unfold Area.Loads at E
  rw [hq'] at E hmore ⊢
  have irq' := irq hp
  have mm : A.Mem m := f.mem.write hl hfree (by decide) fun i hi => hm i (by rintro rfl; exact hi (by decide))
  refine one (jsr (b := 0xB0) (c := 0x92) (n := 0x92B0) (u := 0xAF) (v := 0x91) ⟨by decide, by decide, by decide⟩ irq' (B (by decide)) (B (by decide))
    (B (by decide)) (by decide) (by decide) (by decide) (by decide)) (mm.quiet hl) (at_ok (a := 0xAF8F) rfl) ?_
  intro c1 I
  -- the RAM at the loader's entry
  have r1 (i : UInt16) (h1 : i ≠ 0x1F8) (h2 : i ≠ 0x1F9) : c1.p.ram i = m i := by
    rw [I.ram]; exact (upd_other _ _ _ _ h1).trans (upd_other _ _ _ _ h2)
  have s8 : c1.p.ram 0x1F8 = 0x91 := by rw [I.ram]; exact upd_same _ _ _
  have s9 : c1.p.ram 0x1F9 = 0xAF := by rw [I.ram]; exact (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)
  have m1 : A.Mem c1.p.ram := mm.write hl hfree (by decide) fun i hi =>
    r1 i (by rintro rfl; exact hi (by decide)) (by rintro rfl; exact hi (by decide))
  have code1 : Code Slice.rom c1.p := fun i hi => by rw [I.prg]; exact f.code i hi
  have hold1 : Holds (fun _ => true) A.G c1.p.ram { extEntry 0x92B0 0xF7 with
      cells := (0x340, .set [0]) :: cs } c1.p := by
    refine ⟨by rw [I.regs]; rfl, by rw [I.regs]; rfl, rfl, rfl, rfl, by rw [I.regs]; exact flags_mem _ hp,
      by rw [I.regs]; exact irq', I.bad, fun d hd => ?_, m1.glob, fun _ _ => rfl⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · show (VS.set [0]).mem (c1.p.ram 0x340) = true
      rw [r1 _ (by decide) (by decide), hm _ (by decide), z340]; rfl
    · have n := hcs d hd
      have ne (i : UInt16) (hi : i ∈ ([0x73D, 0x1F8, 0x1F9] : List UInt16)) : d.1 ≠ i := by
        rintro e; rw [e] at n; revert hi n; clear e; intro n hi; simp_all
      rw [r1 _ (ne _ (by decide)) (ne _ (by decide)), hm _ (ne _ (by decide))]
      exact hlim d hd
  refine (E c1 code1 I.nmi m1.base (fun n hn => m1.rel n (hk n hn))
    ⟨e, he, { holds_le hold1 hle with frame := fun _ _ => rfl }⟩).bind ?_
  rintro c2 ⟨⟨code2, off2, _, hd2⟩, tk⟩
  rcases hd2 with ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩
  case inr => rw [hab] at hy; exact absurd hy List.not_mem_nil
  obtain ⟨⟨y1, y2⟩, y3⟩ := hex y hy
  have pr {i : UInt16} (hi : i ∈ [0x1F8, 0x1F9, 0x71A, 0x71C, 0x73D] ++ saved ++ K) : c2.p.ram i = c1.p.ram i := hh.frame i (hpr i hi)
  have b2 : A.Base c2.p.ram := (env hl).keep _ _ (fun i hi => pr (List.mem_append_right _ hi)) m1.base
  have m2 : A.Mem c2.p.ram := ⟨b2, hh.glob, fun n hn => hr n (hk' n hn)⟩
  have fl2 : c2.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound y3 hh.p)
  have is2 : Is c2.p.prg ⟨0x92C7, c2.p.regs.a, c2.p.regs.x, c2.p.regs.y, 0xF7, c2.p.regs.p⟩ c2.p.ram c2 := by
    refine ⟨?_, rfl, rfl, hh.bad, off2⟩
    have e1 := hh.pc.trans y1
    have e2 := hh.sp.trans y2
    generalize c2.p.regs = g at e1 e2
    obtain ⟨_, _, _, _, _, _⟩ := g
    simp only at e1 e2; subst e1 e2; rfl
  have B2 {a v} (h : loadCode.contains (a, v) = true) := load_byte code2 (a := a) (v := v) h
  refine one (rts (s := 0xF7) (l := 0x91) (h := 0xAF) (n := 0xAF92) ⟨by decide, by decide, by decide⟩ (irq fl2) (B2 (by decide))
    (by rw [show stack (0xF7 + 1) = 0x1F8 by decide]; exact (pr (by decide)).trans s8)
    (by rw [show stack (0xF7 + 2) = 0x1F9 by decide]; exact (pr (by decide)).trans s9) (by decide) (by decide)) (m2.quiet hl) (at_ok (a := 0x92C7) rfl) ?_ c2 is2
  intro c3 J
  have all3 (i : UInt16) : c3.p.ram i = c2.p.ram i := by rw [J.ram]
  have tr {i : UInt16} (hi : i ∈ [0x1F8, 0x1F9, 0x71A, 0x71C, 0x73D] ++ saved ++ K) (h1 : i ≠ 0x1F8) (h2 : i ≠ 0x1F9) :
      c3.p.ram i = m i := (all3 i).trans ((pr hi).trans (r1 i h1 h2))
  refine Thru.done J.bad (by rw [J.ram]; exact m2.quiet hl) ⟨⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy, rfl⟩), ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨fun i hi => by rw [J.prg]; exact code2 i hi, J.nmi, ?_, by rw [J.ram]; exact m2⟩
    refine ⟨by rw [J.regs], by rw [J.regs]; rfl, by rw [J.regs]; exact hh.a, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
      by rw [J.regs]; exact hh.p, by rw [J.regs]; exact irq fl2, J.bad, ?_, by rw [J.ram]; exact hh.glob, fun _ _ => rfl⟩
    rw [J.ram]
    refine merge_cells (fun d hd hw => ?_) hh.cells
    obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
    have n (i : UInt16) (hi : ([0x73D, 0x1F8, 0x1F9] : List UInt16).contains i = true) : d.1 ≠ i := by
      rintro rfl; rw [hi] at hn; exact absurd hn (by decide)
    have fr : c2.p.ram d.1 = c1.p.ram d.1 := hh.frame _ (by
      simp only [Proc.prot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hlt d hd, by simpa [isW] using hw⟩)
    rw [fr, r1 _ (n _ (by decide)) (n _ (by decide)), hm _ (n _ (by decide))]
    exact f.hold.cells d hd
  · refine ⟨(tr (by decide) (by decide) (by decide)).trans (hm _ (by decide)),
      (tr (by decide) (by decide) (by decide)).trans (hm _ (by decide)), ?_, ?_⟩
    · exact ticked_congr tk (fun i hi => ((r1 i (by revert i; decide) (by revert i; decide)).trans (hm i (by revert i; decide))).symm)
        fun i _ => all3 i
    · rw [tr (i := 0x73D) (by decide) (by decide) (by decide)]; exact hd
  · intro i hi
    have ⟨h1, h2⟩ := hmore i hi
    have n (j : UInt16) (hj : ([0x73D, 0x1F8, 0x1F9, 0x340] : List UInt16).contains j = true) : i ≠ j := by
      rintro rfl; rw [hj] at h2; cases h2
    exact (all3 i).trans ((hh.frame i h1).trans ((r1 i (n _ (by decide)) (n _ (by decide))).trans (hm i (n _ (by decide)))))
  · intro i hi
    exact (tr (by revert i; decide) (by revert i; decide) (by revert i; decide)).trans (hm i (by revert i; decide))

open Ins Scroll in
/-- `loadJointIn` (its proof is a copy of that one's) for a frame that gets to the loader with `$773` = 0, so that a visit in which nothing happens has a reason:
no task is left and fewer than 32 pixels were scrolled. -/
def loadJoint0 (A : Area) (hl : A.limitsOk = true) (need : Ram → Prop)
    (hf : ∀ r, A.Mem r → need r → ∃ cs, A.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true) (E : A.Loads) (more : List UInt16)
    (hmore : A.loadKeeps more = true) : Joint A where
  cut := loadCut0 A.G A.ext[0]!
  eff r r' := (Undue r r' ∨ Tasked A.listEnd A.lastCol r r') ∧ ∀ a ∈ more, r' a = r a
  need := need
  sound := by
    intro x c hpc hpre0 f hn
    obtain ⟨hpre, h0⟩ := Bool.and_eq_true_iff.1 hpre0
    have z773 : c.p.ram 0x773 = 0 := by simpa [VS.mem] using VS.sub_sound h0 (known_mem f.hold 0x773)
    obtain ⟨cs, hf, hlim⟩ := hf _ f.mem hn
    have call {a p : UInt8} {m : Ram} (hm : ∀ i, i ≠ 0x73D → m i = c.p.ram i) (hp : p &&& 0x3C = 0x24)
        (hd : c.p.ram 0x71F ≠ 0 ∧ m 0x73D = c.p.ram 0x73D ∨ c.p.ram 0x71F = 0 ∧ 0x20 ≤ c.p.ram 0x73D ∧ m 0x73D = c.p.ram 0x73D - 0x20)
        (c1 : Plan.Core) (J : Is c.p.prg ⟨0xAF8F, a, c.p.regs.x, c.p.regs.y, 0xF9, p⟩ m c1) : Thru A.spec V c1 fun c' => (∃ y ∈ (loadCut0 A.G A.ext[0]!).after x, A.Fit y c') ∧
          ((Undue c.p.ram c'.p.ram ∨ Tasked A.listEnd A.lastCol c.p.ram c'.p.ram) ∧ ∀ a ∈ more, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a :=
      (A.load_tasked hl hf E hmore hpre f hlim hm hp hd c1 J).mono fun _ h => ⟨h.1, ⟨Or.inr h.2.1, h.2.2.1⟩, h.2.2.2⟩
    have B {a v} (h : loadCode.contains (a, v) = true) := load_byte f.code (a := a) (v := v) h
    have hpre' := hpre
    simp only [loadCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hpre'
    obtain ⟨⟨⟨⟨hs, hpf⟩, h773⟩, h340⟩, hlt⟩ := hpre'
    have hh := f.hold
    have z340 : c.p.ram 0x340 = 0 := by simpa [has, VS.mem] using VS.sub_sound h340 (known_mem hh 0x340)
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpf hh.p)
    have q0 := f.mem.quiet hl
    -- the routine ends without a visit to the loader
    have stop : c.p.ram 0x71F = 0 ∧ (c.p.ram 0x73D - 0x20) &&& 0x80 ≠ 0 → ∀ {a p : UInt8}, p &&& 0x3C = 0x24 → ∀ c1, Is c.p.prg ⟨0xAF92, a, c.p.regs.x, c.p.regs.y, 0xF9, p⟩ c.p.ram c1 →
        Thru A.spec V c1 fun c' => (∃ y ∈ (loadCut A.G A.ext[0]!).after x, A.Fit y c') ∧
          ((Undue c.p.ram c'.p.ram ∨ Tasked A.listEnd A.lastCol c.p.ram c'.p.ram) ∧ ∀ a ∈ more, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
      intro why a p hp c1 J
      refine Thru.done J.bad (by rw [J.ram]; exact q0) ⟨⟨_, List.mem_cons_self, ?_⟩, ⟨.inl ⟨fun i _ => by rw [J.ram], why⟩, fun i _ => by rw [J.ram]⟩, fun i _ => by rw [J.ram]⟩
      refine ⟨fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, by rw [J.ram]; exact f.mem⟩
      refine ⟨by rw [J.regs], by rw [J.regs]; exact hs.symm, rfl, rfl, rfl, by rw [J.regs]; exact flags_mem _ hp,
        by rw [J.regs]; exact irq hp, J.bad, fun d hd => ?_, by rw [J.ram]; exact hh.glob, fun _ _ => rfl⟩
      rw [J.ram]; exact hh.cells d (List.mem_filter.1 hd).1
    have is0 : Is c.p.prg ⟨0xAF6F, c.p.regs.a, c.p.regs.x, c.p.regs.y, 0xF9, c.p.regs.p⟩ c.p.ram c := by
      refine ⟨?_, rfl, rfl, hh.bad, f.ctrl⟩
      have e1 : c.p.regs.pc = 0xAF6F := hh.pc.trans hpc
      have e2 := hh.sp.trans hs
      generalize c.p.regs = g at e1 e2
      obtain ⟨_, _, _, _, _, _⟩ := g
      simp only at e1 e2; subst e1 e2; rfl
    have R (a : UInt16) (h : 0x8000 ≤ a ∧ a ≤ 0xFFF0 ∧ a ≠ 0x90CC) : Rom a := ⟨h.1, h.2.1, h.2.2⟩
    revert is0
    generalize c.p.regs.a = a0
    generalize c.p.regs.p = p0 at fl
    intro is0
    refine one (lda_abs (b := 0x73) (c := 0x7) (n := 0xAF72) (R _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF6F) rfl) ?_ c is0
    rw [show base 0x73 7 = 0x773 by decide]
    have f1 := (nz_3C p0 (c.p.ram 0x773)).trans fl
    refine one (cmp_imm (b := 0x6) (n := 0xAF74) (R _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xAF72) rfl) ?_
    have f2 := (cmp_3C (c.p.ram 0x773) 6 _).trans f1
    refine one (beq (b := 0x1C) (n := 0xAF76) (t := 0xAF92) (R _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) q0 (at_ok (a := 0xAF74) rfl) ?_
    by_cases e6 : c.p.ram 0x773 = 6
    · rw [ite_eq_left ((cmp_z _ _ _).2 e6)]; exact absurd (z773.symm.trans e6) (by decide)
    rw [ite_eq_right fun h => e6 ((cmp_z _ _ _).1 h)]
    refine one (lda_abs (b := 0x1F) (c := 0x7) (n := 0xAF79) (R _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF76) rfl) ?_
    rw [show base 0x1F 7 = 0x71F by decide]
    have f3 := (nz_3C _ (c.p.ram 0x71F)).trans f2
    refine one (bne (b := 0x14) (n := 0xAF7B) (t := 0xAF8F) (R _ (by decide)) (irq f3) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) q0 (at_ok (a := 0xAF79) rfl) ?_
    by_cases e0 : c.p.ram 0x71F = 0
    case neg =>
      rw [ite_eq_left ((nz_2 _ _).2 e0)]
      exact call (fun _ _ => rfl) f3 (.inl ⟨e0, rfl⟩)
    rw [ite_eq_right fun h => (nz_2 _ _).1 h e0]
    refine one (lda_abs (b := 0x3D) (c := 0x7) (n := 0xAF7E) (R _ (by decide)) (irq f3) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF7B) rfl) ?_
    rw [show base 0x3D 7 = 0x73D by decide]
    have f4 := (nz_3C _ (c.p.ram 0x73D)).trans f3
    refine one (cmp_imm (b := 0x20) (n := 0xAF80) (R _ (by decide)) (irq f4) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xAF7E) rfl) ?_
    have f5 := (cmp_3C (c.p.ram 0x73D) 0x20 _).trans f4
    refine one (bmi (b := 0x10) (n := 0xAF82) (t := 0xAF92) (R _ (by decide)) (irq f5) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) q0 (at_ok (a := 0xAF80) rfl) ?_
    by_cases ed : (c.p.ram 0x73D - 0x20) &&& 0x80 = 0
    case neg => rw [ite_eq_left (by rw [cmp_n]; exact ed)]; exact stop ⟨e0, ed⟩ f5
    rw [ite_eq_right (by rw [cmp_n]; exact not_not_intro ed)]
    have ge : 0x20 ≤ c.p.ram 0x73D := due ed
    have cy := (cmp_c (c.p.ram 0x73D) 0x20 (nz (nz (aluFn 6 (c.p.ram 0x773) 6 (nz p0 (c.p.ram 0x773))).2 (c.p.ram 0x71F)) (c.p.ram 0x73D))).trans (ite_eq_left ge)
    refine one (lda_abs (b := 0x3D) (c := 0x7) (n := 0xAF85) (R _ (by decide)) (irq f5) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF82) rfl) ?_
    rw [show base 0x3D 7 = 0x73D by decide]
    have f6 := (nz_3C _ (c.p.ram 0x73D)).trans f5
    refine one (sbc_imm (b := 0x20) (n := 0xAF87) (R _ (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xAF85) rfl) ?_
    rw [sbc_val _ _ _ ((Reader.nz_c _ _).trans cy)]
    have f7 := (sbc_3C (c.p.ram 0x73D) 0x20 _).trans f6
    have other (v : UInt8) (i : UInt16) (hi : i ≠ 0x73D) : upd c.p.ram 0x73D v i = c.p.ram i := upd_other _ _ _ _ hi
    have q1 (v : UInt8) : A.spec.out (upd c.p.ram 0x73D v) = false :=
      Area.quiet_keep q0 (fun i hi => other v i (by revert i; decide))
    refine one (sta_abs (b := 0x3D) (c := 0x7) (n := 0xAF8A) (R _ (by decide)) (irq f7) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      q0 (at_ok (a := 0xAF87) rfl) ?_
    rw [show base 0x3D 7 = 0x73D by decide]
    refine one (lda_imm (b := 0x0) (n := 0xAF8C) (R _ (by decide)) (irq f7) (B (by decide)) (B (by decide)) (by decide)) (q1 _) (at_ok (a := 0xAF8A) rfl) ?_
    have f8 := (nz_3C _ 0).trans f7
    refine one (sta_abs (b := 0x40) (c := 0x3) (n := 0xAF8F) (R _ (by decide)) (irq f8) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      (q1 _) (at_ok (a := 0xAF8C) rfl) ?_
    rw [show base 0x40 3 = 0x340 by decide]
    refine call (fun i hi => ?_) f8 (.inr ⟨e0, ge, (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)⟩)
    by_cases hi' : i = 0x340
    · subst hi'; rw [upd_same, z340]
    · rw [upd_other _ _ _ _ hi', other _ _ hi]

/-! ## The relation -/

/-- The loader is where the screen wants it, and in time. `d`: how much was scrolled since its last visit, at most. -/
structure Keel (d : Nat) (r : Ram) : Prop where
  gap : ahead r = Scroll.screen r + 384
  task : (r 0x71F).toNat ≤ 7
  count : if (r 0x71F).toNat = 0 then (r 0x73D).toNat ≤ 31 + d else (r 0x73D).toNat + 3 * (r 0x71F).toNat ≤ 23 + d
  /-- The object list has ended in column 202 or behind it. -/
  over : r 0x72C = 0x62 → 202 ≤ column r

/-- What a visit does, for a loader that knows its place. -/
structure Served (r r' : Ram) : Prop where
  left : r' 0x71A = r 0x71A
  right : r' 0x71C = r 0x71C
  tick : Ticked 0xFF 0 r r'
  over : r' 0x72C = 0x62 → 202 ≤ column r'
  live : r 0x72C ≠ 0xFF
  pixels : r 0x71F ≠ 0 ∧ r' 0x73D = r 0x73D ∨ r 0x71F = 0 ∧ 0x20 ≤ r 0x73D ∧ r' 0x73D = r 0x73D - 0x20

variable {d : Nat} {r r' : Ram}

theorem Keel.congr (h : Keel d r) (e : ∀ a ∈ loading.held, r' a = r a) : Keel d r' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have c : column r' = column r := by unfold column; rw [e 0x725 (by decide), e 0x726 (by decide)]
  have s : Scroll.screen r' = Scroll.screen r := by unfold Scroll.screen; rw [e 0x71A (by decide), e 0x71C (by decide)]
  exact ⟨by rw [ahead_congr e, s]; exact h1, by rw [e _ (by decide)]; exact h2, by rw [e 0x71F (by decide), e 0x73D (by decide)]; exact h3,
    by rw [e 0x72C (by decide), c]; exact h4⟩

/-- At most 34 pixels were scrolled since the last pair of columns was begun. -/
theorem Keel.scrolled (h : Keel d r) (hd : d ≤ 3) : (r 0x73D).toNat ≤ 34 := by
  have := h.count; split at this <;> omega

/-- The screen goes on by `u ≤ 3`, and `$73D` with it. -/
theorem Keel.scroll {u : UInt8} (h : Keel 0 r) (hu : u ≤ 3) (hs : Scroll.screen r + 3 < 65536) (h73 : r' 0x73D = r 0x73D + u)
    (hsc : Scroll.screen r' = (Scroll.screen r + u.toNat) % 65536) (o : ∀ i ∈ ([0x71F, 0x725, 0x726, 0x72C] : List UInt16), r' i = r i) : Keel 3 r' := by
  have hu : u.toNat ≤ 3 := UInt8.le_iff_toNat_le.1 hu
  have l := h.scrolled (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : (r' 0x73D).toNat = (r 0x73D).toNat + u.toNat := by rw [h73, UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have o1 := o 0x71F (by decide); have o2 := o 0x725 (by decide); have o3 := o 0x726 (by decide); have o4 := o 0x72C (by decide)
  rw [Nat.mod_eq_of_lt (by omega)] at hsc
  unfold ahead rest column at h1
  refine ⟨?_, by rw [o1]; exact h2, ?_, ?_⟩
  · unfold ahead rest column; rw [o1, o2, o3, e, hsc]; omega
  · rw [o1, e]; split at h3 <;> simp_all <;> omega
  · unfold column; rw [o4, o2, o3]; exact h4

theorem Keel.undue (h : Keel 3 r) (v : Undue r r') : Keel 0 r' := by
  obtain ⟨e, t, s⟩ := v
  refine Keel.congr (r := r) ?_ e
  have l := h.scrolled (by omega)
  have lt : (r 0x73D).toNat < 32 := by
    refine Nat.lt_of_not_le fun ge => s ?_
    have a : r 0x73D ≤ 34 := UInt8.le_iff_toNat_le.2 l
    have b : 32 ≤ r 0x73D := UInt8.le_iff_toNat_le.2 ge
    generalize r 0x73D = v at a b
    bv_decide
  have t0 : (r 0x71F).toNat = 0 := by rw [t]; rfl
  exact ⟨h.gap, h.task, by rw [ite_eq_left t0]; omega, h.over⟩

theorem Keel.served (h : Keel 3 r) (v : Served r r') : Keel 0 r' := by
  obtain ⟨h1, h2, h3, _⟩ := h
  obtain ⟨tl, ht, hc, _⟩ := v.tick v.live
  have s : Scroll.screen r' = Scroll.screen r := by unfold Scroll.screen; rw [v.left, v.right]
  rcases v.pixels with ⟨h0, hd⟩ | ⟨h0, hge, hd⟩
  · rw [ite_eq_right h0] at tl ht hc
    have n0 : (r 0x71F).toNat ≠ 0 := fun h => h0 (UInt8.toNat_inj.1 h)
    rw [ite_eq_right n0] at h3
    refine ⟨?_, by omega, ?_, v.over⟩
    · rw [s, ← h1]
      unfold ahead
      rw [hc, rest_eq, rest_eq, ht, hd]
      generalize (r 0x71F).toNat = t at h2 n0 ⊢
      rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · rw [ht, hd]; split <;> omega
  · rw [ite_eq_left h0] at tl ht hc
    have z : (r 0x71F).toNat = 0 := by rw [h0]; rfl
    rw [ite_eq_left z] at h3
    have ge : 32 ≤ (r 0x73D).toNat := UInt8.le_iff_toNat_le.1 hge
    have e : (r' 0x73D).toNat = (r 0x73D).toNat - 32 := by rw [hd, UInt8.toNat_sub_of_le _ _ hge]; rfl
    refine ⟨?_, by omega, ?_, v.over⟩
    · rw [s, ← h1]; unfold ahead; rw [hc, rest_eq, rest_eq, ht, e, z]; simp; omega
    · rw [ht, e]; simp; omega

#print axioms loadJoint0
#print axioms Keel.served
end Smb.Level.Play
