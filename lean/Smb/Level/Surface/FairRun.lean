import Smb.Level.Surface.FairPlace

/-!
# The first half of a frame, from `Sound` to `Midway`

`first_half`: from `$808F` with `Sound` and the slots as `Herd` says, a pause that touches nothing, or the enemies' turn with `Midway`, or he holds the pole or has gone into a
pipe (`$0E` = 3, 4 or 6). The slow check of his routine and the collision, `runOk`, is taken as a hypothesis; it is proved in `FairDeep`.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- He has left the state of play that is followed: a pipe, the pole, the castle. -/
def Elsewhere (r : Ram) : Prop := r 0x0E = 3 ∨ r 0x0E = 4 ∨ r 0x0E = 6

theorem sign_free (r : Ram) : signJ.need r := by
  refine ⟨True.intro, fun r' _ _ => ?_⟩
  by_cases h : 0x80 ≤ r' 0x9F
  · exact ⟨upC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simpa using h)⟩
  by_cases z : r' 0x9F = 0
  · exact ⟨zeroC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; simpa [VS.mem] using z⟩
  · have k : (decide (1 ≤ r' 0x9F) && decide (r' 0x9F < 0x80)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at h ⊢
      have : (r' 0x9F).toNat ≠ 0 := fun e => z (UInt8.toNat_inj.1 e)
      have : (0x80 : UInt8).toNat = 128 := rfl
      have : (1 : UInt8).toNat = 1 := rfl
      omega
    exact ⟨downC, by simp, fun d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 k⟩

theorem collides_free : ∀ s ∈ collides, ∀ r, s.2.1.need r := by
  intro s hs r
  simp only [collides, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sign_free r
  all_goals first | exact True.intro | trivial

theorem mem_mode : 0x0E ∈ flying.held := by native_decide
theorem collides_modes : ∀ j ∈ collides, 0x0E ∈ j.2.2.held ∧ ∀ x y, j.2.1.eff x y → x 0x0E ∈ ([3, 4, 8] : List UInt8) → y 0x0E ∈ ([3, 4, 8] : List UInt8) := by
  have same {x y : Ram} {fams : List Family} (c : (fams.all fun F => ([0x0E] : List UInt16).all fun a => decide (a < 0x800) && !inRanges F.writes a) = true) (d : Did fams x y)
      (q : x 0x0E ∈ ([3, 4, 8] : List UInt8)) : y 0x0E ∈ ([3, 4, 8] : List UInt8) := by
    obtain ⟨F, hF, _, _, _, _, same⟩ := d
    rw [clear_of same (List.all_eq_true.1 c F hF) 0x0E (by simp)]; exact q
  have mark (x y : Ram) (e' : y = x) (q : x 0x0E ∈ ([3, 4, 8] : List UInt8)) : y 0x0E ∈ ([3, 4, 8] : List UInt8) := e' ▸ q
  intro j hj
  simp only [collides, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨mem_mode, mark⟩
  · exact ⟨mem_mode, fun x y e => same (fams := upFam one9F 1) (by native_decide) e⟩
  · exact ⟨mem_mode, mark⟩
  · exact ⟨mem_mode, fun x y e => same (fams := upFam blockW 0) (by native_decide) e⟩
  · exact ⟨mem_mode, fun x y e => same (fams := upFam one9F 0xFE) (by native_decide) e⟩
  · exact ⟨mem_mode, fun x y e => same (fams := latePower) (by native_decide) e⟩
  · exact ⟨mem_mode, mark⟩
  · refine ⟨mem_mode, fun x y e _ => ?_⟩
    obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, _⟩ : Did landFam x y := e
    obtain rfl := List.mem_singleton.1 hF
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
    have : y 0x0E = g := by simpa [VS.mem] using post (0x0E, .set [g]) (by simp)
    rw [this]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> decide
  · exact ⟨mem_mode, mark⟩
  · exact ⟨mem_mode, fun x y e q => by rw [(show Push.Pushed x y from e).1 0x0E (by decide)]; exact q⟩
  · exact ⟨mem_mode, mark⟩
  · refine ⟨List.mem_cons_self, fun x y e _ => ?_⟩
    obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam x y := e
    obtain rfl := List.mem_singleton.1 hF
    obtain rfl := List.mem_singleton.1 hq
    obtain rfl := List.mem_singleton.1 hl
    have : y 0x0E = 4 := by simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)
    rw [this]; decide

/-- `$0E` behind the collision: play goes on, or a pipe, or the pole. -/
theorem collides_mode {r r' : Ram} (t : Trip false true flying (effs2 collides) r r') (h : r 0x0E = 8) : r' 0x0E ∈ ([3, 4, 8] : List UInt8) := by
  refine Trip.inv (fun r => r 0x0E ∈ ([3, 4, 8] : List UInt8)) (fun m hm x y s q => ?_) (fun j hj x y e q => ?_) t (by rw [h]; decide)
  · have k : 0x0E ∈ m.held := by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact mem_mode
      · simp only [effs2, List.map_map, List.mem_map, Function.comp] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        exact (collides_modes j hj).1
    show y 0x0E ∈ _; rw [s.1 _ k]; exact q
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact (collides_modes i hi).2 _ _ e q

/-- What the collision and the rest up to the enemies do, from `$B15A`. -/
def Collided (r e : Ram) : Prop := ∃ d, Trip false true flying (effs2 collides) r d ∧ gliding.Still d e

/-- **From behind his movement to the enemies.** -/
theorem collide_run (ok : runOk = true) {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (m : Has behindC c.p.ram) :
    Thru late.spec V c fun e => Here 0xAEF6 0xF9 .top e ∧ Has bodyC e.p.ram ∧ (∀ a ∈ saved, e.p.ram a = c.p.ram a) ∧ Collided c.p.ram e.p.ram := by
  refine (body_goes (l := homeC ++ bodyC) ok (by native_decide) collides_free (fun s hs => ?_) h m).bind fun d ⟨g, k, s, t⟩ => ?_
  · simp only [collides, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e4 := collides_mode t (by simpa [VS.mem] using m (0x0E, .set [8]) List.mem_cons_self)
  refine (body_goes (js := []) (st := (0x0E, .set [3, 4, 8]) :: (homeC ++ bodyC)) (l := bodyC) glide_ok body_plain (by simp) (by simp) g (fun x hx => ?_)).mono
    fun z ⟨g', k', s', t'⟩ => ⟨g', k', fun a ha => (s' a ha).trans (s a ha), d.p.ram, t, t'.2⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · simpa [VS.mem] using e4
  · exact k x hx

theorem Collided.herd {n0 n1 : Nat} {r e : Ram} (h : Collided r e) (H : Herd n0 n1 r) : Herd n0 n1 e := by
  obtain ⟨d, t, s⟩ := h
  exact (collides_mild.herd (held_in (by simp)) t H).same fun i hi => s.1 i (held_in (by simp) i (headKept_all hi))
theorem Collided.untouched {r e : Ram} (h : Collided r e) : Untouched r e := by
  obtain ⟨d, t, s⟩ := h
  exact (Untouched.trip collides_untouched (held_in (by simp)) t).trans (untouched_held fun i hi => s.1 i (held_in (by simp) i hi))
theorem Collided.place {r e : Ram} (h : Collided r e) : (Lower r e ∧ Aside r e) ∨ e 0x0E = 4 ∨ e 0x0E = 6 := by
  obtain ⟨d, t, s⟩ := h
  rcases collides_place t with ⟨w1, w2⟩ | w
  · have g1 : Lower d e ∧ Still d e := ⟨.of_same (still_cells s (by native_decide)), still_cells s (by native_decide)⟩
    exact .inl ⟨w1.trans g1.1, w2.imp (·.trans g1.2) fun ⟨x, y, h1, h2, h3⟩ => ⟨x, y, h1, h2, h3.trans g1.2⟩⟩
  · exact (s.2 (0x0E, .set [6]) (List.mem_singleton.2 rfl)).elim (fun e => .inr (.inl (e.trans w))) fun e => .inr (.inr (by simpa [VS.mem] using e))
/-- He stays `Aloft`, or he has gone elsewhere. -/
theorem Collided.riding {r0 r e : Ram} (h : Collided r e) (R : Riding r0 r) : (Riding r0 e ∧ e 0x0E = 8) ∨ Elsewhere e := by
  obtain ⟨d, t, s⟩ := h
  have G := collides_airy t R
  have q' := still_cells (l := vert ++ 0x1D :: calm) s (by native_decide)
  have go6 : e 0x0E = d 0x0E ∨ e 0x0E = 6 := (s.2 (0x0E, .set [6]) (List.mem_singleton.2 rfl)).imp id fun k => by simpa [VS.mem] using k
  rcases go6 with e6 | e6
  · rcases G with G | G
    · have A : Riding r0 e := ⟨G.aloft.kept (fun i hi => q' i (List.mem_append_left _ hi)) (.inl (q' _ (by simp))), by rw [e6]; exact G.mode,
        fun i hi => (q' i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))).trans (G.calm i hi)⟩
      exact G.mode.imp (fun e3 => ⟨A, e6.trans e3⟩) fun e3 => .inl (e6.trans e3)
    · exact .inr (.inr (.inl (e6.trans G)))
  · exact .inr (.inr (.inr e6))

/-- At the enemies, with what the first half did. -/
def Halfway (n0 n1 : Nat) (r : Ram) (d : Plan.Core) : Prop :=
  Here 0xAEF6 0xF9 .top d ∧ Has bodyC d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = r a) ∧ Herd n0 n1 d.p.ram ∧ (Midway d.p.ram ∨ Elsewhere d.p.ram) ∧ Ran r d.p.ram

theorem Untouched.downed {k : Foe} (hk : k = 0 ∨ k = 1) {r r' : Ram} (e : Untouched r r') (h : Downed k r) : Downed k r' := by
  have w : ∀ a ∈ wholeOf k, r' a = r a := fun a ha => e a (by
    rcases hk with rfl | rfl
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ ha)
  have go {l : Cells} (hl : ∀ d ∈ l, d.1 ∈ wholeOf k) (h : Has l r) : Has l r' := fun d hd => by rw [w d.1 (hl d hd)]; exact h d hd
  exact h.imp (go (by simp [offC, wholeOf])) (.imp (go (by simp [flagC, wholeOf])) (.imp (go (by simp [deadC, wholeOf])) (go (by simp [flatC, wholeOf]))))

/-- **From the call of the game to the enemies.** -/
theorem to_foes (ok : runOk = true) {n0 n1 : Nat} {c : Plan.Core} (h : Here 0x8175 0xFB .top c) (m : Has midC c.p.ram) (S : Midway c.p.ram) (H : Herd n0 n1 c.p.ram) :
    Thru late.spec V c (Halfway n0 n1 c.p.ram) := by
  have M : Has (playC ++ midC) c.p.ram := by
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · simp only [playC, stateC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · simpa [VS.mem] using S.play.mode
      · simpa [VS.mem] using S.play.freeze
      · simpa [VS.mem] using S.play.size
      · show (VS.set [0, 1, 2]).mem (c.p.ram 0x1D) = true
        rcases S.aloft.state with e | e | e <;> rw [e] <;> rfl
    · exact m d hd
  refine (body_goes (l := behindC) go_ok (by native_decide) (fun s hs r => by rw [List.mem_singleton.1 hs]; exact True.intro) (fun s hs => by rw [List.mem_singleton.1 hs]; simp) h M).bind
    fun d ⟨g, k, s, t⟩ => ?_
  obtain ⟨a, b, k1, k2, t⟩ := Trip.must t
  have f : Play.Stepped a b := k2
  have q := still_cells (l := vert ++ 0x1D :: clock) k1 (by native_decide)
  have t2 := still_flying t.2
  have t3 : ∀ i ∈ vert ++ clock, d.p.ram i = b i := still_cells t.2 (by native_decide)
  have qc : ∀ i ∈ clock, a i = c.p.ram i := fun i hi => q i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  have mv : ∀ i ∈ clock, b i = c.p.ram i := fun i hi => (clear_of (l := clock) f.same (by native_decide) i hi).trans (qc i hi)
  have ea : a 0x0E = 8 := (qc _ (by decide)).trans S.play.mode
  have za : a 0x70B = 0 := (qc _ (by decide)).trans S.play.size
  have Hd : Herd n0 n1 d.p.ram := by
    have H1 : Herd n0 n1 a := H.same fun i hi => k1.1 i (held_in (by simp) i (headKept_all hi))
    exact (H1.same (clear_of f.same moves_clear)).same fun i hi => t.2.1 i (held_in (by simp) i (headKept_all hi))
  have Ud : Untouched c.p.ram d.p.ram :=
    ((untouched_held fun i hi => k1.1 i (held_in (by simp) i hi)).trans (clear_of f.same (by native_decide))).trans (untouched_held fun i hi => t.2.1 i (held_in (by simp) i hi))
  have Aa : Aloft a := S.aloft.kept (fun i hi => q i (List.mem_append_left _ hi)) (.inl (q _ (by simp)))
  have R : Riding c.p.ram b := ⟨Aa.go (by rw [ea]; decide) za f.dry f, .inl ((mv _ (by decide)).trans S.play.mode), fun i hi => mv i (List.mem_cons_of_mem _ hi)⟩
  refine (collide_run ok g k).mono fun z ⟨g', k', s', C⟩ => ⟨g', k', fun a ha => (s' a ha).trans (s a ha), C.herd Hd, ?_, a, b, fun i hi _ => k1.1 i hi, f, ?_⟩
  · refine (C.riding (R.fly t.2)).imp (fun ⟨G, e8⟩ => ?_) id
    have U : Untouched c.p.ram z.p.ram := Ud.trans C.untouched
    refine ⟨G.aloft, ⟨e8, (G.calm _ (by decide)).trans S.play.freeze, (G.calm _ (by decide)).trans S.play.size⟩, ?_⟩
    rw [G.calm 0x791 (by decide)]
    exact S.armed.imp id fun ⟨a, b, c⟩ => ⟨a, U.downed (.inl rfl) b, U.downed (.inr rfl) c⟩
  · refine C.place.imp_left fun ⟨w1, w2⟩ => ⟨t2.1.trans w1, ?_⟩
    exact w2.imp (t2.2.trans ·) fun ⟨x, y, h1, h2, h3⟩ => ⟨x, y, t2.2.trans h1, h2, h3⟩

/-- **The first half of a frame**, from `$808F`: a pause that touches nothing of it, or the enemies' turn. -/
theorem first_half (ok : runOk = true) {n0 n1 : Nat} {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : late.Mem c.p.ram) (S : Sound c.p.ram) (H : Herd n0 n1 c.p.ram) :
    Thru late.spec [] c fun d => Pausing c.p.ram d ∨ Halfway n0 n1 c.p.ram d := by
  refine (way_to h hf h2 S.play.freeze mm).bind fun d T => ?_
  rcases T with T | T
  · exact Thru.here T.here.bad (T.mem.quiet late_limits) (.inl T)
  have e {l : List UInt16} (hl : (l.all fun a => idle.held.contains a && a != 0x791) = true) : ∀ a ∈ l, d.p.ram a = c.p.ram a := fun a ha => by
    have := List.all_eq_true.1 hl a ha
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at this
    exact T.same a this.1 this.2
  have hh := e (l := headKept.held) (by native_decide)
  have U : Untouched c.p.ram d.p.ram := untouched_held hh
  have ev := e (l := vert ++ [0x1D, 0x0E, 0x747, 0x70B]) (by native_decide)
  have M : Midway d.p.ram := by
    refine ⟨S.aloft.kept (fun i hi => ev i (List.mem_append_left _ hi)) (.inl (ev _ (by simp))),
      ⟨(ev _ (by simp)).trans S.play.mode, (ev _ (by simp)).trans S.play.freeze, (ev _ (by simp)).trans S.play.size⟩, ?_⟩
    rw [T.stomps]
    rcases S.quiet with q | q | ⟨q, a, b⟩
    · exact .inl (by rw [q]; rfl)
    · exact .inl (by rw [q]; rfl)
    · exact .inr ⟨by rw [q]; rfl, U.downed (.inl rfl) a, U.downed (.inr rfl) b⟩
  exact (Thru.drop (to_foes ok T.here T.cells M (H.same fun a ha => hh a (headKept_all ha)))).mono fun f ⟨a, b, s, H', M, a', b', e1, e2, e3⟩ =>
    .inr ⟨a, b, fun i hi => (s i hi).trans (T.saved i hi), H', M, a', b', fun i hi ne => (e1 i hi ne).trans (T.same i hi ne), e2, e3⟩

/-- A pause keeps `Sound`. -/
theorem Pausing.sound {r : Ram} {d : Plan.Core} (P : Pausing r d) (S : Sound r) : Sound d.p.ram := by
  have e : ∀ a ∈ vert ++ 0x1D :: clock, d.p.ram a = r a := still_cells P.still (by native_decide)
  have U : Untouched r d.p.ram := untouched_held fun a ha => P.still.1 a (held_in (by simp) a ha)
  refine ⟨S.aloft.kept (fun i hi => e i (List.mem_append_left _ hi)) (.inl (e _ (by decide))),
    ⟨(e _ (by decide)).trans S.play.mode, (e _ (by decide)).trans S.play.freeze, (e _ (by decide)).trans S.play.size⟩, ?_⟩
  rw [e 0x791 (by decide)]
  exact S.quiet.imp id (.imp id fun ⟨a, b, c⟩ => ⟨a, U.downed (.inl rfl) b, U.downed (.inr rfl) c⟩)

#print axioms collide_run
#print axioms to_foes
#print axioms first_half
#print axioms Pausing.sound
end Smb.Level.Surface.Falling
