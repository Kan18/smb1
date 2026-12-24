import Smb.Level.Surface.PoleSoon

/-! # How soon he can hold the flagpole: the search on the abstract steps, and the three theorems (`PoleSoon.lean` says what they are) -/
namespace Smb.Level.Surface.Soon
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleSoon Smb.Level.Play
open Smb.Exec.PoleRight (cells fill keys keyNo)
open Smb.Exec.PoleBase (Mode Way sv base push risesOn beside dir speedOkB bools speeds)
open Smb.Bound.Opening33 (X stepX stopped)
open Round (Sane Treads Ran)

/-- `s` is what the search sees of him. -/
structure Sees (c : Foot) (k : UInt8) (s : HS) : Prop where
  q : s.q = c.p / 16
  x : s.x = cells (ofX c.x)
  row : In c s.mode
  hit : Hit s.hit k

/-! ## A frame is one of the search's -/

theorem fall_ways {l : List LX} {p : LX} (h : p ∈ l) {b : AirS} (bw : b.w < 0x8000) : ∃ w, (p, w) ∈ fallWays l ∧ Fits w b := by
  have mem : ∀ x, x ∈ [(p, (⟨true, true, false, .falls⟩ : Way)), (p, ⟨false, true, false, .falls⟩), (p, ⟨true, false, false, .floor⟩)] → x ∈ fallWays l :=
    fun x hx => List.mem_flatMap.2 ⟨p, h, hx⟩
  rcases u16_split b.p 0xB000 with h | h
  · rcases u16_split b.p 0xA800 with k | k
    · exact ⟨⟨false, true, false, .falls⟩, mem _ (by simp), (decide_eq_false fun x => u16_absurd k x).symm, (decide_eq_true h).symm, (not_up bw).symm, h, bw⟩
    · exact ⟨⟨true, true, false, .falls⟩, mem _ (by simp), (decide_eq_true k).symm, (decide_eq_true h).symm, (not_up bw).symm, h, bw⟩
  · exact ⟨⟨true, false, false, .floor⟩, mem _ (by simp), (decide_eq_true (u16_a8 h).1).symm, (decide_eq_false fun x => u16_absurd x h).symm, (not_up bw).symm, h, bw⟩

/-- Where his routine leaves him at `$A5` or more. -/
theorem ways_at {c : Foot} {k : UInt8} {s : HS} (ok : Sane c.x) (l : Level c) (se : Sees c k s) {y : X} {m : Int} {b : AirS} (mv : Presses c k y m b)
    (low : 0xA500 ≤ b.p) : ∃ w, (cells (ofX y), w) ∈ ways tt s ∧ Fits w b := by
  have side := (l.moved mv.treads.moved).1
  obtain ⟨sq, x, mode, hit⟩ := s
  obtain ⟨hq, hx, row, kn⟩ := se
  simp only at hq hx row kn
  subst hq hx
  obtain ⟨⟨h1, h2, h3⟩, H2, H3⟩ := heights
  cases mv with
  | ground a s0 hy =>
    have t := ground_at ok kn a hy
    cases mode with
    | none => exact (u16_absurd row low).elim
    | some r =>
      have r0 : r = .floor := by cases r <;> first | rfl | exact absurd s0 row.1
      subst r0
      exact ⟨⟨true, false, false, .floor⟩, List.mem_append_left _ (List.mem_map.2 ⟨_, t, rfl⟩),
        (decide_eq_true (u16_a8 row.2.1).1).symm, (decide_eq_false fun x => u16_absurd x row.2.1).symm, (not_up row.2.2.2).symm, row.2.1, row.2.2.2⟩
  | jump a l0 s0 s5 p5 hy =>
    have t := air_at ok kn a l0 s5 hy
    cases mode with
    | none => exact (u16_absurd (leap_up p5 row _) low).elim
    | some r =>
      have r0 : r = .floor := by cases r <;> first | rfl | exact absurd s0 row.1
      subst r0
      have l := leap_floor row.2.1 row.2.2.1 c.x.xa
      refine ⟨⟨true, true, true, if 25 ≤ (cells (ofX c.x)).xa then .f1 else .s1⟩, List.mem_append_right _ (List.mem_map.2 ⟨_, t, rfl⟩), ?_⟩
      have e : (25 ≤ (cells (ofX c.x)).xa) = (25 ≤ c.x.xa) := Round.rep_fast c.x.xa
      by_cases q : 25 ≤ c.x.xa
      · rw [ite_eq_left q] at l
        rw [ite_eq_left (e ▸ q : 25 ≤ (cells (ofX c.x)).xa), l]
        exact ⟨(decide_eq_true h1).symm, (decide_eq_true h2).symm, (decide_eq_true h3).symm, rfl⟩
      · rw [ite_eq_right q] at l
        rw [ite_eq_right (fun z => q (e ▸ z) : ¬ 25 ≤ (cells (ofX c.x)).xa)]
        have u := (H3 _ l).1
        exact ⟨(decide_eq_true u.1).symm, (decide_eq_true u.2.1).symm, (decide_eq_true u.2.2).symm, l⟩
  | flight a l0 s0 s5 hi slow hy hb =>
    have t := air_at ok kn a l0 s5 hy
    have down (w : c.air.w < 0x8000) := down_way hb hi (slow w)
    cases mode with
    | none =>
      by_cases w : c.air.w < 0x8000
      · have bs := side row low
        obtain ⟨w', a1, a2⟩ := fall_ways t (down w).2
        refine ⟨w', ?_, a2⟩
        unfold ways; simp only [bs, ite_true]; exact a1
      · exact (u16_absurd (u16_le_lt (up_way hb hi w) row) low).elim
    | some r =>
      cases r with
      | floor => exact absurd row.1 s0
      | falls => exact fall_ways t (down row.2.2.2).2
      | f1 =>
        rw [row.2] at hb
        have u := H2 b hb
        exact ⟨⟨false, true, true, .f2⟩, List.mem_map.2 ⟨_, t, rfl⟩, (decide_eq_false fun x => u16_absurd u.2.1 x).symm,
          (decide_eq_true (u16_b0 u.2.1)).symm, (decide_eq_true u.2.2.1).symm, hb⟩
      | s1 =>
        have u := (H3 _ row.2).2 b hb
        exact ⟨⟨true, true, true, .s2⟩, List.mem_map.2 ⟨_, t, rfl⟩, (decide_eq_true u.1).symm,
          (decide_eq_true u.2.1).symm, (decide_eq_true u.2.2.1).symm, _, row.2, hb⟩
      | f2 => exact (u16_absurd ((H2 _ row.2).2.2.2 b hb) low).elim
      | s2 =>
        obtain ⟨a, ha, h2⟩ := row.2
        exact (u16_absurd (((H3 a ha).2 _ h2).2.2.2 b hb) low).elim

/-- Where his routine leaves him higher up. -/
theorem over_at {c : Foot} {k : UInt8} {s : HS} (ok : Sane c.x) (l : Level c) (se : Sees c k s) {y : X} {m : Int} {b : AirS} (mv : Presses c k y m b)
    (high : b.p < 0xA500) : cells (ofX y) ∈ over tt s := by
  obtain ⟨sq, x, mode, hit⟩ := s
  obtain ⟨hq, hx, row, kn⟩ := se
  simp only at hq hx row kn
  subst hq hx
  obtain ⟨⟨h1, h2, h3⟩, H2, H3⟩ := heights
  cases mv with
  | ground a s0 hy =>
    have t := ground_at ok kn a hy
    cases mode with
    | none => exact List.mem_append_left _ t
    | some r =>
      have r0 : r = .floor := by cases r <;> first | rfl | exact absurd s0 row.1
      subst r0
      exact (u16_absurd high (u16_a8 row.2.1).2).elim
  | jump a l0 s0 s5 p5 hy =>
    have t := air_at ok kn a l0 s5 hy
    cases mode with
    | none => exact List.mem_append_right _ t
    | some r =>
      have r0 : r = .floor := by cases r <;> first | rfl | exact absurd s0 row.1
      subst r0
      have l := leap_floor row.2.1 row.2.2.1 c.x.xa
      split at l
      · rw [l] at high; exact (u16_absurd high (u16_a5 h1)).elim
      · exact (u16_absurd high (u16_a5 (H3 _ l).1.1)).elim
  | flight a l0 s0 s5 hi slow hy hb =>
    have t := air_at ok kn a l0 s5 hy
    cases mode with
    | none => exact List.mem_append_right _ t
    | some r =>
      cases r with
      | floor => exact absurd row.1 s0
      | falls => exact (u16_absurd (u16_le_lt (down_way hb hi (slow row.2.2.2)).1 high) row.2.1).elim
      | f1 => rw [row.2] at hb; exact (u16_absurd high (H2 b hb).1).elim
      | s1 => exact (u16_absurd high (u16_a5 ((H3 _ row.2).2 b hb).1)).elim
      | f2 => exact t
      | s2 => exact t

theorem cut {v w : UInt8} {o : Bool} (hw : w = (if o then 0 else v) ∨ w = 0) : ∃ stop ∈ bools, w = if o || stop then 0 else v := by
  rcases hw with h | h
  · exact ⟨false, by decide, by rw [h, Bool.or_false]⟩
  · exact ⟨true, by decide, by rw [h, Bool.or_true]; rfl⟩

/-- **A frame is one of the search's**, or it ends far from the pole. -/
theorem sees_next {s s' : Spot} {h : HS} (ok : Sane s.foot.x) (l : Level s.foot) (se : Sees s.foot s.hit h) (near : h.q < 51100) (g : Goes s s') :
    s'.foot.p / 16 < 50200 ∨ ∃ u ∈ succ tt h, Sees s'.foot s'.hit u := by
  obtain ⟨c, k⟩ := s
  obtain ⟨c', k'⟩ := s'
  simp only at *
  cases g with
  | idle hp hs ha hx hv =>
    right
    have row {u : HS} (e : u.mode = h.mode) : In c' u.mode := by
      rw [e]
      have := se.row
      cases em : h.mode with
      | none => rw [em] at this; show c'.air.p < 0xA500; rw [ha]; exact this
      | some t => rw [em] at this; exact is_same hs ha this
    have q {u : HS} (e : u.q = h.q) : u.q = c'.p / 16 := by rw [e, hp]; exact se.q
    have mem {u : HS} (h' : u ∈ rests h) : u ∈ succ tt h := List.mem_append_left _ h'
    rcases hx with hx | hx
    · rcases hv with hv | hv
      · exact ⟨{ h with hit := 4 }, mem (.head _), q rfl, by rw [hx, hv]; exact se.x, row rfl, .inl rfl⟩
      · refine ⟨{ h with x := { h.x with v := 0 }, hit := 4 }, mem (.tail _ (.head _)), q rfl, ?_, row rfl, .inl rfl⟩
        show ({ h.x with v := 0 } : LX) = _
        rw [se.x, hx, hv]; rfl
    · rcases hv with hv | hv
      · refine ⟨{ h with x := stoppedL h.x h.x.v, hit := 4 }, mem (.tail _ (.tail _ (.tail _ (.head _)))), q rfl, ?_, row rfl, .inl rfl⟩
        show stoppedL h.x h.x.v = _
        rw [se.x, hx, hv]; rfl
      · refine ⟨{ h with x := stoppedL h.x 0, hit := 4 }, mem (.tail _ (.tail _ (.head _))), q rfl, ?_, row rfl, .inl rfl⟩
        show stoppedL h.x 0 = _
        rw [se.x, hx, hv]; rfl
  | @step y m b mv ld f top place mk =>
    simp only at mv ld f top place mk
    obtain ⟨ran, em⟩ := Round.treads_ran ok mv.treads
    have vs := sv_small ran.speed
    have hq := se.q
    rcases u16_split b.p 0xA500 with hb | low5
    · right
      obtain ⟨a5, hv⟩ := ld.high hb
      obtain ⟨stop, hs, ev⟩ := cut (o := false) (by simpa using hv)
      refine ⟨aloft h (cells (ofX y)) stop, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, over_at ok l se mv hb,
        List.mem_map.2 ⟨stop, hs, rfl⟩⟩)), ?_, ?_, a5, .inl rfl⟩
      · show h.q + sv y.v = c'.p / 16
        rw [place hb]; omega
      · show stoppedL (cells (ofX y)) (if stop then 0 else y.v) = _
        have ev : c'.x.v = if stop then 0 else y.v := by simpa using ev
        rw [← ev, ld.speeds]; rfl
    · obtain ⟨d1, d2, _⟩ := ld.far low5
      by_cases n1 : 3136 ≤ m / 256
      · right
        have n2 : m / 256 < 3200 := by omega
        obtain ⟨w, mem, fits⟩ := ways_at ok l se mv low5
        obtain ⟨t, is, _, tn⟩ := lands_is ld fits low5
        have pl := ld.near low5 n1 n2
        have mk := mk low5 n1 n2
        have et := tn n1 n2
        rw [← fits.1, ← fits.2.1, ← fits.2.2.1] at pl mk
        generalize ho : base (m / 256) w.low w.feet w.up y.v (rightOf y) = o at pl
        obtain ⟨pp, pv⟩ := pl
        obtain ⟨stop, hs, ev⟩ := cut pv
        have e1 : h.q + sv (cells (ofX y)).v = m / 16 := by show h.q + sv y.v = _; omega
        have e2 : m / 16 / 16 = m / 256 := by omega
        have eu : after h (cells (ofX y), w) stop = ⟨m / 16 + 16 * o.1, stoppedL (cells (ofX y)) c'.x.v, some t, (k' &&& 3).toNat⟩ := by
          unfold after
          simp only [e1, e2]
          show (⟨m / 16 + 16 * (base (m / 256) w.low w.feet w.up y.v (rightOf y)).1,
            stoppedL (cells (ofX y)) (if (base (m / 256) w.low w.feet w.up y.v (rightOf y)).2 || stop then 0 else y.v),
            some (if w.up && !risesOn (m / 256) true then .falls else w.to), mark (m / 256) w.low w.feet w.up (rightOf y)⟩ : HS) = _
          rw [ho, ← ev, ← et, ← mk]
        refine ⟨after h (cells (ofX y), w) stop, List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem, List.mem_map.2 ⟨stop, hs, rfl⟩⟩)), ?_⟩
        rw [eu]
        refine ⟨?_, ?_, is, .inr rfl⟩
        · show m / 16 + 16 * o.1 = c'.p / 16
          omega
        · show stoppedL (cells (ofX y)) c'.x.v = cells (ofX c'.x)
          rw [ld.speeds]; rfl
      · left; omega

/-- **At most 40 a frame.** -/
theorem goes_far {s s' : Spot} (ok : Sane s.foot.x) (g : Goes s s') (near : s.foot.p / 16 < 51100) :
    s'.foot.p / 16 ≤ s.foot.p / 16 + 40 ∨ s'.foot.p / 16 < 50200 := by
  cases g with
  | idle hp _ _ _ _ => left; rw [hp]; omega
  | @step y m b mv ld f top place mk =>
    obtain ⟨ran, em⟩ := Round.treads_ran ok mv.treads
    have vs := sv_small ran.speed
    rcases u16_split b.p 0xA500 with hb | low5
    · left; rw [place hb]; omega
    · obtain ⟨d1, d2, _⟩ := ld.far low5
      by_cases n1 : 3136 ≤ m / 256
      · left
        have pl := (ld.near low5 n1 (by omega)).1
        have pg : ∀ (px : Int) (l f u r : Bool) (v : UInt8), (base px l f u v r).1 ≤ 0 ∨ (base px l f u v r).1 = 1 ∧ (v = 0 ∨ 128 < v) := by
          intro px l f u r v
          have ps : ∀ r, (push r v).1 ≤ 0 ∨ (push r v).1 = 1 ∧ (v = 0 ∨ 128 < v) := by
            intro r; unfold push; repeat' split
            all_goals first | exact .inl (by decide) | exact .inr ⟨rfl, by assumption⟩
          unfold base; repeat' split
          all_goals first | exact ps _ | exact .inl (by decide)
        rcases pg (m / 256) (decide (0xA800 ≤ b.p)) (decide (b.p < 0xB000)) (decide (0x8000 ≤ b.w)) (rightOf y) y.v with h | ⟨h, v0⟩
        · omega
        · have : sv y.v ≤ 0 := by
            unfold sv
            rcases v0 with v0 | v0
            · rw [v0]; decide
            · have a : ¬ y.v < 128 := by bv_decide
              have := y.v.toNat_lt
              simp only [a, ite_false]; omega
          omega
      · right; omega

theorem Placed.next {s s' : Spot} (pl : Placed s.foot) (g : Goes s s') : Placed s'.foot := by
  obtain ⟨ok, l, q, t, is⟩ := pl
  have L := (l.next g.walks.steps).1
  have Q := Quick.next l q is g
  cases g with
  | idle hp hs ha hx hv =>
    refine ⟨?_, L, Q, t, ?_⟩
    · rcases hx with hx | hx
      · rcases hv with h | h
        · rw [hx, h]; exact ok
        · rw [hx, h]; exact ok.zero
      · rw [hx]; exact Round.stopped_sane ok.speed ok.face ok.md hv
    · cases t with
      | none => show s'.foot.air.p < 0xA500; rw [ha]; exact is
      | some t => exact is_same hs ha is
  | @step y m b mv ld f top place mk =>
    obtain ⟨ran, em⟩ := Round.treads_ran ok mv.treads
    rcases u16_split b.p 0xA500 with hb | low5
    · have k := ld.high hb
      exact ⟨by rw [ld.speeds]; exact Round.stopped_sane ran.speed ran.face ran.md k.2, L, Q, none, k.1⟩
    · obtain ⟨w, _, fits⟩ := ways_at (s := ⟨s.foot.p / 16, cells (ofX s.foot.x), t, 4⟩) ok l ⟨rfl, rfl, is, .inl rfl⟩ mv low5
      obtain ⟨t', is', _⟩ := lands_is ld fits low5
      exact ⟨by rw [ld.speeds]; exact Round.stopped_sane ran.speed ran.face ran.md (ld.far low5).2.2, L, Q, some t', is'⟩

end Smb.Level.Surface.Soon
