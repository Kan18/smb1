import Smb.Level.Surface.LateOwnRun
import Smb.Level.Surface.LateOwnTail
import Smb.Level.Play.Sinks

/-!
# From the last turn to the end of the handler, with Mario's cells

`tail_by`: from `$AF08` behind the sixth turn to `$8178`. `Spared` lists what is changed of him openly.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- No hammer flies: the misc objects are jumping coins and their numbers. -/
def Coins (r : Ram) : Prop := ∀ a ∈ coinCells, r a < 0x30
/-- The game timer does not run out in this frame. -/
def TimeLeft (r : Ram) : Prop := r 0x787 ≠ 0 ∨ (r 0x7F8 ≤ 9 ∧ r 0x7F9 ≤ 9 ∧ r 0x7FA ≤ 9 ∧ ¬ (r 0x7F8 = 0 ∧ r 0x7F9 = 0 ∧ r 0x7FA = 0))

/-- **What the second half of a frame leaves of him.** The exceptions: on the pole `$0E` can go from 4 to 5 (the flag or he is down); under control the
game timer goes down by one unit, and its own timer `$787` starts again, when that was 0. The cells `opens` are not spoken of. -/
structure Spared (r r' : Ram) : Prop where
  own : ∀ a ∈ own, a ≠ 0x0E → r' a = r a
  does : r' 0x0E = r 0x0E ∨ (r 0x0E = 4 ∧ r' 0x0E = 5)
  unit : (∀ a ∈ 0x787 :: timeCells, r' a = r a) ∨ (r 0x0E = 8 ∧ r 0x787 = 0)
  coins : Coins r'

theorem Spared.after {r r1 r2 : Ram} (h : Spared r r1) (s : ∀ a ∈ keeps, r2 a = r1 a) : Spared r r2 := by
  have e : r2 0x0E = r1 0x0E := s _ (by native_decide)
  exact ⟨fun a ha hn => (s a (List.mem_append_right _ ha)).trans (h.own a ha hn), by rw [e]; exact h.does,
    h.unit.imp_left fun h a ha => (s a (mem_of (by native_decide) ha)).trans (h a ha),
    fun a ha => by rw [s a (mem_of (by native_decide) ha)]; exact h.coins a ha⟩

/-! ## The pieces -/

theorem bodyC_plain : plain bodyC = true := by native_decide

/-- Between two pieces: `P` is said of him. -/
structure Midway (P : Ram → Prop) (pc : UInt16) (n0 n1 : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here pc 0xF9 .top c
  tl : Has bodyC c.p.ram
  herd : Herd n0 n1 c.p.ram
  same : ∀ a ∈ saved, c.p.ram a = r a
  him : P c.p.ram

/-- A piece that keeps everything. -/
theorem Midway.go {P : Ram → Prop} (st : ∀ {x y : Ram}, (∀ a ∈ keeps, y a = x a) → P x → P y) {hints : String} {pc e : UInt16} {l : Cells}
    (hp : pieceOk hints pc e .top .top ownAll.held l bodyC = true)
    {n0 n1 : Nat} {r : Ram} {c : Plan.Core} (h : Midway P pc n0 n1 r c) (k : Has l c.p.ram) : Thru late.spec V c (Midway P e n0 n1 r) :=
  (piece hp bodyC_plain h.here k).mono fun _ ⟨h', t, m, s⟩ => ⟨h', t, h.herd.same fun a ha => m a (List.mem_append_right _ ha),
    fun a ha => (s a ha).trans (h.same a ha), st (fun a ha => m a (List.mem_append_left _ ha)) h.him⟩

theorem but_mem {l : List UInt16} {a : UInt16} (h : a ∈ ownAll.held) (n : a ∉ l) : a ∈ but l := by
  simp [but, h, n]
theorem but_herd {l : List UInt16} (hl : (allKept.held.all fun a => (but l).contains a) = true) {n0 n1 : Nat} {r r' : Ram} (h : Herd n0 n1 r)
    (m : ∀ a ∈ but l, r' a = r a) : Herd n0 n1 r' := h.same fun a ha => m a (mem_of hl ha)

def every : List UInt8 := (List.range 256).map Nat.toUInt8
theorem mem_every (u : UInt8) : u ∈ every := List.mem_map.2 ⟨u.toNat, List.mem_range.2 (UInt8.toNat_lt u), by simp⟩
theorem low_coin {u : UInt8} (h : u < 0x30) : ∃ b, (lowCoin b).mem u = true := by
  have := List.all_eq_true.1 (by native_decide : (every.all fun u => !decide (u < 0x30) || (lowCoin false).mem u || (lowCoin true).mem u) = true) u (mem_every u)
  simp only [h, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true] at this
  exact this.elim (⟨_, ·⟩) (⟨_, ·⟩)
theorem coin_lt {u : UInt8} (h : anyCoin.mem u = true) : u < 0x30 := by
  have := List.all_eq_true.1 (by native_decide : (every.all fun u => !anyCoin.mem u || decide (u < 0x30)) = true) u (mem_every u)
  simpa [h] using this
theorem low_plain : plain (bodyC ++ lowC) = true := by native_decide
theorem misc_all (a b c : Bool) : pieceOk (lightR ++ "track 30 32\n") 0xAF29 0xAF2C .top .top (but coinCells) (bodyC ++ coinPre a b c) (bodyC ++ lowC) = true := by
  have h := own_misc
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := h
  cases a <;> cases b <;> cases c <;> assumption

/-- Before the flagpole's routine: all is as it was, and the coins are coins. -/
def Fore (r x : Ram) : Prop := (∀ a ∈ 0x787 :: timeCells ++ own, x a = r a) ∧ Coins x
theorem Fore.st {r x y : Ram} (s : ∀ a ∈ keeps, y a = x a) (h : Fore r x) : Fore r y :=
  ⟨fun a ha => (s a (mem_of (by native_decide) ha)).trans (h.1 a ha), fun a ha => by rw [s a (mem_of (by native_decide) ha)]; exact h.2 a ha⟩

/-- The misc objects. -/
theorem Midway.misc {n0 n1 : Nat} {r r0 : Ram} {c : Plan.Core} (h : Midway (Fore r0) 0xAF29 n0 n1 r c) : Thru late.spec V c (Midway (Fore r0) 0xAF2C n0 n1 r) := by
  obtain ⟨a, ha⟩ := low_coin (h.him.2 0x30 (by decide))
  obtain ⟨b, hb⟩ := low_coin (h.him.2 0x31 (by decide))
  obtain ⟨d, hd⟩ := low_coin (h.him.2 0x32 (by decide))
  refine (piece (misc_all a b d) low_plain h.here (h.tl.app (by
    intro x hx
    simp only [coinPre, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hd))).mono ?_
  rintro c' ⟨h', t, m, s⟩
  refine ⟨h', t.left, but_herd (by native_decide) h.herd m, fun a ha => (s a ha).trans (h.same a ha),
    fun a ha => (m a (mem_of (l := 0x787 :: timeCells ++ own) (by native_decide) ha)).trans (h.him.1 a ha), fun a ha => ?_⟩
  simp only [coinCells, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> exact coin_lt (t.right (_, anyCoin) (by simp [lowC]))

theorem digit_mem {u : UInt8} (h : u ≤ 9) : (digit false).mem u = true := by
  have := List.all_eq_true.1 (by native_decide : (every.all fun u => !decide (u ≤ 9) || (digit false).mem u) = true) u (mem_every u)
  simpa [h] using this
theorem digit_one {u : UInt8} (h : u ≤ 9) (n : u ≠ 0) : (digit true).mem u = true := by
  have := List.all_eq_true.1 (by native_decide : (every.all fun u => !decide (u ≤ 9) || u == 0 || (digit true).mem u) = true) u (mem_every u)
  simpa [h, n] using this
theorem digits_mem {r : Ram} {a b c : Bool} (ha : (digit a).mem (r 0x7F8) = true) (hb : (digit b).mem (r 0x7F9) = true) (hc : (digit c).mem (r 0x7FA) = true) :
    Has (digitsC a b c) r := by
  intro x hx
  simp only [digitsC, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

/-- The flagpole's routine and the game timer. -/
theorem Midway.clock {n0 n1 : Nat} {r r0 : Ram} {c : Plan.Core} (h : Midway (Fore r0) 0xAF32 n0 n1 r c)
    (st : r0 0x0E = 4 ∨ (r0 0x0E = 8 ∧ TimeLeft r0)) : Thru late.spec V c (Midway (Spared r0) 0xAF38 n0 n1 r) := by
  have e : c.p.ram 0x0E = r0 0x0E := h.him.1 _ (by native_decide)
  have u {a : UInt16} (ha : a ∈ 0x787 :: timeCells) : c.p.ram a = r0 a := h.him.1 a (List.mem_append_left _ ha)
  rcases st with st | ⟨st, tm⟩
  · refine (piece own_flag_grip (by native_decide) h.here (h.tl.app (l' := gripC) (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e, st]))).bind ?_
    rintro c1 ⟨h1, t1, m1, s1⟩
    refine (piece own_timer_grip bodyC_plain h1 t1).mono ?_
    rintro c2 ⟨h2, t2, m2, s2⟩
    have g : c1.p.ram 0x0E = 4 ∨ c1.p.ram 0x0E = 5 := by simpa [VS.mem] using t1.right (0x0E, .set [4, 5]) (by simp [gripEnd])
    have k {a : UInt16} (ha : a ∈ keeps) (n : a ≠ 0x0E) : c2.p.ram a = c.p.ram a :=
      (m2 a (List.mem_append_left _ ha)).trans (m1 a (but_mem (List.mem_append_left _ ha) (by simpa using n)))
    have e2 : c2.p.ram 0x0E = c1.p.ram 0x0E := m2 _ (by native_decide)
    refine ⟨h2, t2, (but_herd (by native_decide) h.herd m1).same fun a ha => m2 a (List.mem_append_right _ ha), fun a ha => ((s2 a ha).trans (s1 a ha)).trans (h.same a ha),
      ⟨fun a ha n => (k (List.mem_append_right _ ha) n).trans (h.him.1 a (List.mem_append_right _ ha)), ?_, .inl fun a ha => ?_, fun a ha => ?_⟩⟩
    · rw [e2, st]; exact g.imp_right fun g => ⟨rfl, g⟩
    · exact (k (mem_of (by native_decide) ha) (by rintro rfl; revert ha; decide)).trans (u ha)
    · rw [k (mem_of (by native_decide) ha) (by rintro rfl; revert ha; decide)]; exact h.him.2 a ha
  · have ct {r' : Ram} (e : r' 0x0E = 8) : Has ctrlC r' := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]
    refine (h.go Fore.st own_flag_ctrl (h.tl.app (ct (e.trans st)))).bind fun c1 M => ?_
    have e1 : c1.p.ram 0x0E = 8 := (M.him.1 _ (by native_decide)).trans st
    have u1 {a : UInt16} (ha : a ∈ 0x787 :: timeCells) : c1.p.ram a = r0 a := M.him.1 a (List.mem_append_left _ ha)
    by_cases z : r0 0x787 = 0
    · obtain ⟨d1, d2, d3, nz⟩ := tm.resolve_left (fun n => n z)
      have go {q : Cells} (hq : q ∈ [digitsC true false false, digitsC false true false, digitsC false false true]) (k : Has q c1.p.ram) :
          Thru late.spec V c1 (Midway (Spared r0) 0xAF38 n0 n1 r) := by
        refine (piece (List.all_eq_true.1 own_timer_unit q hq) bodyC_plain M.here (((M.tl.app (ct e1)).app (l' := [(0x787, .set [0])]) (fun d hd => by
          rw [List.mem_singleton.1 hd]; show (VS.set [0]).mem (c1.p.ram 0x787) = true; rw [u1 (by decide), z]; rfl)).app k)).mono ?_
        rintro c2 ⟨h2, t2, m2, s2⟩
        have o {a : UInt16} (ha : a ∈ own) : c2.p.ram a = r0 a := (m2 a (mem_of (l := own) (by native_decide) ha)).trans (M.him.1 a (List.mem_append_right _ ha))
        exact ⟨h2, t2, but_herd (by native_decide) M.herd m2, fun a ha => (s2 a ha).trans (M.same a ha), fun a ha _ => o ha, .inl (o (by native_decide)),
          .inr ⟨st, z⟩, fun a ha => by rw [m2 a (mem_of (l := coinCells) (by native_decide) ha)]; exact M.him.2 a ha⟩
      by_cases z1 : r0 0x7F8 = 0
      · by_cases z2 : r0 0x7F9 = 0
        · have z3 : r0 0x7FA ≠ 0 := fun z3 => nz ⟨z1, z2, z3⟩
          exact go (by simp) (digits_mem (a := false) (b := false) (c := true) (by rw [u1 (by decide)]; exact digit_mem d1) (by rw [u1 (by decide)]; exact digit_mem d2)
            (by rw [u1 (by decide)]; exact digit_one d3 z3))
        · exact go (by simp) (digits_mem (a := false) (b := true) (c := false) (by rw [u1 (by decide)]; exact digit_mem d1) (by rw [u1 (by decide)]; exact digit_one d2 z2)
            (by rw [u1 (by decide)]; exact digit_mem d3))
      · exact go (by simp) (digits_mem (a := true) (b := false) (c := false) (by rw [u1 (by decide)]; exact digit_one d1 z1) (by rw [u1 (by decide)]; exact digit_mem d2)
          (by rw [u1 (by decide)]; exact digit_mem d3))
    · refine (M.go Fore.st own_timer_wait ((M.tl.app (ct e1)).app fun d hd => by
        rw [List.mem_singleton.1 hd]; exact notIn_mem.2 (by rw [u1 (by decide)]; simpa using z))).mono fun c2 M2 => ?_
      exact ⟨M2.here, M2.tl, M2.herd, M2.same, fun a ha _ => M2.him.1 a (List.mem_append_right _ ha), .inl (M2.him.1 _ (by native_decide)),
        .inl fun a ha => M2.him.1 a (List.mem_append_left _ ha), M2.him.2⟩

/-! ## The end -/

theorem loaded_keeps {r r' : Ram} (d : Did lateFams r r') : ∀ a ∈ keeps, r' a = r a := by
  obtain ⟨F, hF, _, _, _, _, same⟩ := d
  exact clear_of same (List.all_eq_true.1 (by native_decide : (lateFams.all fun F => keeps.all fun a => decide (a < 0x800) && !inRanges F.writes a) = true) F hF)

/-- The last piece, with the loader. -/
theorem Midway.finish {n0 n1 : Nat} {r r0 : Ram} {c : Plan.Core} (h : Midway (Spared r0) 0xAF67 n0 n1 r c) :
    Thru late.spec V c (late.Ran (fun _ r' => Herd n0 n1 r' ∧ Spared r0 r') r) := by
  have Q0 : Herd n0 n1 c.p.ram ∧ Spared r0 c.p.ram := ⟨h.herd, h.him⟩
  have st {x y : Ram} (s : ownAll.Still x y) (q : Herd n0 n1 x ∧ Spared r0 x) : Herd n0 n1 y ∧ Spared r0 y :=
    ⟨q.1.same fun a ha => s.1 a (List.mem_append_right _ ha), q.2.after fun a ha => s.1 a (List.mem_append_left _ ha)⟩
  have ld {x y : Ram} (d : Did lateFams x y) (q : Herd n0 n1 x ∧ Spared r0 x) : Herd n0 n1 y ∧ Spared r0 y := ⟨q.1.loaded d, q.2.after (loaded_keeps d)⟩
  refine (Area.trip late_limits (Area.routine late_loader) ownEnd _ _ _ _ own_end (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (h.here.fit h.tl.sort)
    (Needs2.inv (fun r => Herd n0 n1 r ∧ Spared r0 r) (fun m' hm x y s => by
        have : m' = ownAll := by simpa [ownEnd] using hm
        subst this; exact st s)
      (fun j hj x y ef k => by rw [List.mem_singleton.1 hj] at ef; exact ld ef k)
      (fun j hj x k => by rw [List.mem_singleton.1 hj]; exact k.1.six) Q0)).mono fun c5 T => ?_
  cases T with
  | done a b d e s' t' =>
    refine ⟨a, b, d, e, fun i hi => (s' i hi).trans (h.same i hi), ?_⟩
    exact Trip.inv (fun r => Herd n0 n1 r ∧ Spared r0 r) (fun m' hm x y s => by
        have : m' = ownAll := by simpa [ownEnd, effs2] using hm
        subst this; exact st s)
      (fun j hj x y ef k => by
        have hj : j = (.opt, lateLoadJ.eff, ownAll) := by simpa [ownEnd, effs2] using hj
        subst hj; exact ld ef k) t' Q0
  | fit l e => cases e

/-- **From behind the sixth turn to the end of the handler.** -/
theorem tail_by {n0 n1 : Nat} {r r0 : Ram} {c : Plan.Core} (g : Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) (o : ∀ a ∈ keeps, c.p.ram a = r0 a)
    (co : Coins r0) (st : r0 0x0E = 4 ∨ (r0 0x0E = 8 ∧ TimeLeft r0)) :
    Thru late.spec V c (late.Ran (fun _ r' => Herd n0 n1 r' ∧ Spared r0 r') r) := by
  have F0 : Fore r0 c.p.ram := Fore.st o ⟨fun _ _ => rfl, co⟩
  refine Thru.bind (Q := Midway (Fore r0) 0xAF10 n0 n1 r) ((piece own_floatey bodyC_plain g.here g.tl).mono fun c1 ⟨h1, t1, m1, s1⟩ =>
    ⟨h1, t1, g.herd.same fun a ha => m1 a (List.mem_append_right _ ha), fun a ha => (s1 a ha).trans (g.same a ha),
      F0.st fun a ha => m1 a (List.mem_append_left _ ha)⟩) fun c1 M1 => ?_
  refine (M1.go Fore.st own_draw M1.tl).bind fun c2 M2 => ?_
  refine (M2.go Fore.st own_blocks M2.tl).bind fun c3 M3 => ?_
  refine M3.misc.bind fun c4 M4 => ?_
  refine (M4.go Fore.st own_whirl M4.tl).bind fun c5 M5 => ?_
  refine (M5.clock st).bind fun c6 M6 => ?_
  exact (M6.go (fun s h => h.after s) own_colour M6.tl).bind fun c7 M7 => M7.finish

#print axioms tail_by
end Smb.Level.Surface
