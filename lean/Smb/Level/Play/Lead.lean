import Smb.Level.Play.Walk
import Smb.Level.Play.Progress

/-!
# The level loader is never far ahead of the screen

`ahead` is how far the loader has got, in pixels, with the pixels it has yet to use (`Progress`). Scrolling adds the same
amount to it and to the screen's position, and a task of the loader does not add to it. So if it starts at most `k`
pixels ahead of the screen's left edge, it stays so (`Lead`). In 1-1 play begins with the screen at 0 and the loader at
most 384 pixels in.

Used the other way round: once the loader has got to a column, the screen is at least that far in less `k`, and Mario is
on the screen. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Sim Smb.Sum Stride
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Model.Play Smb.Bound.SpeedPlay
open Smb.Bound.Opening33 (raw source)

/-- The loader is at most `k` pixels ahead of the screen's left edge. -/
def Lead (k : Nat) (r : Ram) : Prop := ahead r ≤ Scroll.screen r + k

variable {k : Nat} {r r' : Ram}

theorem screen_congr (h : ∀ a ∈ loading.held, r' a = r a) : Scroll.screen r' = Scroll.screen r := by
  unfold Scroll.screen; rw [h 0x71A (by decide), h 0x71C (by decide)]

theorem Lead.congr (p : Lead k r) (h : ∀ a ∈ loading.held, r' a = r a) : Lead k r' := by
  unfold Lead; rw [ahead_congr h, screen_congr h]; exact p

/-- The count and the screen move together. -/
theorem Lead.both {u : UInt8} (p : Lead k r) (hu : u ≤ 3) (hs : Scroll.screen r + 3 < 65536)
    (h73 : r' 0x73D = r 0x73D + u) (hsc : Scroll.screen r' = (Scroll.screen r + u.toNat) % 65536)
    (o : ∀ i ∈ [0x71F, 0x725, 0x726], r' i = r i) : Lead k r' := by
  have hu : u.toNat ≤ 3 := UInt8.le_iff_toNat_le.1 hu
  unfold Lead at p ⊢
  rw [hsc, Nat.mod_eq_of_lt (by omega)]
  unfold ahead rest column at p ⊢
  rw [o 0x71F (by decide), o 0x725 (by decide), o 0x726 (by decide), h73, UInt8.toNat_add]
  have := Nat.mod_le ((r 0x73D).toNat + u.toNat) (2 ^ 8)
  omega

theorem Lead.scrolled (p : Lead k r) (h : Scroll.Scrolled r r') (hs : Scroll.screen r + 3 < 65536) : Lead k r' := by
  obtain ⟨u, hu, hsc, hd, other⟩ := h
  exact p.both hu hs hd hsc fun i hi => other i (by revert i hi; decide)

/-- A task of the loader does not add to `ahead`, and leaves the screen alone. -/
theorem Lead.loaded {fin : UInt8} {col : Nat} (p : Lead k r) (p1 : r 0x72C ≠ fin) (hb : ahead r < 16 * col)
    (h : Loaded fin col r r') : Lead k r' := by
  have a := (Behind.loaded (b := ahead r) (show Behind fin (ahead r) r from ⟨p1, Nat.le_refl _⟩) hb h).2
  have s : Scroll.screen r' = Scroll.screen r := by
    rcases h with h | ⟨e1, e2, _⟩
    · exact screen_congr h
    · unfold Scroll.screen; rw [e1, e2]
  unfold Lead at p ⊢; omega

theorem Lead.pushed (p : Lead k r) (h : Push.Pushed r r') : Lead k r' :=
  p.congr fun i hi => h.1 i (by revert i; decide)

/-- Adding to a position of two bytes. -/
theorem screen_add (p x a : UInt8) :
    256 * (p + (bif decide (x.toUInt16 + a.toUInt16 > 0xFF) then 1 else 0)).toNat + (x + a).toNat =
      (256 * p.toNat + x.toNat + a.toNat) % 65536 := by
  have hx := x.toNat_lt
  have ha := a.toNat_lt
  have hp := p.toNat_lt
  have e : decide (x.toUInt16 + a.toUInt16 > 0xFF) = decide (255 < x.toNat + a.toNat) := by
    simp only [gt_iff_lt, UInt16.lt_iff_toNat_lt, UInt16.toNat_add, UInt8.toNat_toUInt16]
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  rw [e]
  by_cases h : 255 < x.toNat + a.toNat
  · simp only [h, decide_true, cond_true, UInt8.toNat_add]
    have : (1 : UInt8).toNat = 1 := rfl
    rw [this]; omega
  · simp only [h, decide_false, cond_false, UInt8.toNat_add]
    have : (0 : UInt8).toNat = 0 := rfl
    rw [this]; omega

set_option maxRecDepth 20000 in
/-- Mario's routine scrolls by `u`, and adds `u` to the count. -/
theorem move_both (spring : r 0x70E = 0) (ok : speedOk (r 0x57) = true) (e : edge (hc r) = true) :
    ∃ u, u ≤ 3 ∧ moveRam r 0x73D = r 0x73D + u ∧
      Scroll.screen (moveRam r) = (Scroll.screen r + u.toNat) % 65536 := by
  let q := ctrl2Apply (raw (source r))
  have hq : hc q = mvC (hc r) (speed r) := by
    rw [Smb.Bound.SpeedPlay.hc_ctrl2Apply]
    show hc (mvConc (xPhysApply (source r))) = _
    rw [Smb.Bound.SpeedPlay.hc_mvConc _ (by rw [source_70E]; exact spring), Smb.Bound.SpeedPlay.hc_xPhysApply, source_hc]
    rfl
  have q73 : q 0x73D = r 0x73D := by
    have h := step_keep r 0x73D (by decide) (by decide) (by decide) (by decide)
    show raw (source r) 0x73D = _
    rw [← step_raw, h]
    simp (config := { decide := true }) [ctrlInApply]
  have q1A : q 0x71A = r 0x71A := by
    have h := step_keep r 0x71A (by decide) (by decide) (by decide) (by decide)
    show raw (source r) 0x71A = _
    rw [← step_raw, h]
    simp (config := { decide := true }) [ctrlInApply]
  have q1C : q 0x71C = r 0x71C := by
    have h := step_keep r 0x71C (by decide) (by decide) (by decide) (by decide)
    show raw (source r) 0x71C = _
    rw [← step_raw, h]
    simp (config := { decide := true }) [ctrlInApply]
  have m73 : moveRam r 0x73D = bif Smb.Routine.scrolls q then q 0x73D + Smb.Routine.scrAmt q else q 0x73D := by
    rw [moveRam_eq]
    show relApply (scrollApply q) 0x73D = _
    generalize q = q
    unfold scrollApply
    simp (config := { decide := true }) only [relApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
    cases Smb.Routine.scrolls q <;> simp (config := { decide := true })
  have m1C : moveRam r 0x71C = bif Smb.Routine.scrolls q then Smb.Routine.scrLeftX q else q 0x71C := by
    rw [moveRam_eq]
    show relApply (scrollApply q) 0x71C = _
    generalize q = q
    unfold scrollApply
    simp (config := { decide := true }) only [relApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
    cases Smb.Routine.scrolls q <;> simp (config := { decide := true })
  have m1A : moveRam r 0x71A = bif Smb.Routine.scrolls q then Smb.Routine.scrLeftPage q else q 0x71A := by
    rw [moveRam_eq]
    show relApply (scrollApply q) 0x71A = _
    generalize q = q
    unfold scrollApply
    simp (config := { decide := true }) only [relApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
    cases Smb.Routine.scrolls q <;> simp (config := { decide := true })
  have c := count_c (hc r) (speed r) (speed_ok ok) e
  rw [← hq] at c
  change (q 0x6FF + q 0x3A1 - 1) &&& 0x80 = 0 → q 0x6FF + q 0x3A1 ≤ 3 at c
  have lt1 := (r 0x71C).toNat_lt
  unfold Scroll.screen
  rw [m73, m1C, m1A, q73, q1A, q1C]
  cases hs : Smb.Routine.scrolls q
  · refine ⟨0, by decide, ?_, ?_⟩
    · simp
    · simp only [Bool.cond_false, UInt8.toNat_zero, Nat.add_zero]
      have := (r 0x71A).toNat_lt
      rw [Nat.mod_eq_of_lt (by omega)]
  · refine ⟨Smb.Routine.scrAmt q, ?_, rfl, ?_⟩
    · simp only [Smb.Routine.scrolls, Smb.Routine.scrPxs, Bool.and_eq_true, beq_iff_eq] at hs
      have c := c hs.2
      simp only [Smb.Routine.scrAmt, Smb.Routine.scrPxs]
      exact amount_le _ _ c
    · simp only [Bool.cond_true, Smb.Routine.scrLeftX, Smb.Routine.scrLeftPage, hs, q1A, q1C]
      exact screen_add _ _ _

/-- One run of Mario's routine keeps the loader within `k` of the screen. -/
theorem Lead.stepped (p : Lead k r) (s : Steer r) (st : Stepped r r') (hs : Scroll.screen r + 3 < 65536) : Lead k r' := by
  obtain ⟨u, hu, h73, hsc⟩ := move_both st.dry.spring s.speed s.edge
  have ag := st.agree (steady st.dry s)
  have o {i : UInt16} (l : i < 0x800) (hi : inRanges moveRanges i = false) := st.same i l hi
  refine p.both hu hs ((ag 0x73D (by decide)).trans h73) ?_ fun i hi => ?_
  · have e : Scroll.screen r' = Scroll.screen (moveRam r) := by
      unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
    rw [e, hsc]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact o (by decide) (by decide)

/-- The screen does not go left: the routine scrolls by `u ≥ 0`. -/
theorem screen_stepped (s : Steer r) (st : Stepped r r') (hs : Scroll.screen r + 3 < 65536) :
    Scroll.screen r ≤ Scroll.screen r' := by
  obtain ⟨u, hu, _, hsc⟩ := move_both st.dry.spring s.speed s.edge
  have ag := st.agree (steady st.dry s)
  have e : Scroll.screen r' = Scroll.screen (moveRam r) := by
    unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
  have hu : u.toNat ≤ 3 := UInt8.le_iff_toNat_le.1 hu
  rw [e, hsc, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Below the last page the screen has room for a scroll. -/
theorem screen_room (world : (hc r).L < 0xFF00) : Scroll.screen r + 3 < 65536 := by
  have h : r 0x71A < 0xFF := by
    simp only [hc, Smb.Bound.SpeedLink.HC.L, Smb.Bound.SpeedLink.pos16] at world
    generalize r 0x71A = a at world ⊢
    generalize r 0x71C = b at world
    bv_decide
  have h := UInt8.lt_iff_toNat_lt.1 h
  have := (r 0x71C).toNat_lt
  unfold Scroll.screen
  simp at h
  omega

/-- A property that every effect and every mode of a trail keeps holds at its end. -/
theorem Trail.inv {Q : Ram → Prop} : ∀ {m : Follow} {es : List ((Ram → Ram → Prop) × Follow)} {r r' : Ram},
    (∀ m' ∈ m :: es.map (·.2), ∀ x y, m'.Still x y → Q x → Q y) → (∀ e ∈ es, ∀ x y, e.1 x y → Q x → Q y) →
    Trail m es r r' → Q r → Q r'
  | m, [], r, r', hs, _, t, q => hs m List.mem_cons_self r r' t q
  | m, e :: es, r, r', hs, he, t, q => by
    rcases t with t | ⟨a, b, h1, h2, h3⟩
    · cases hsolo : m.solo
      · simp only [hsolo, Bool.cond_false] at t
        refine Trail.inv (fun m' hm' => hs m' ?_) (fun e' he' => he e' (List.mem_cons_of_mem _ he')) t q
        simp only [List.map_cons, List.mem_cons] at hm' ⊢
        rcases hm' with h | h
        · exact .inl h
        · exact .inr (.inr h)
      · simp only [hsolo, Bool.cond_true] at t
        exact hs m List.mem_cons_self _ _ t q
    · have qa := hs m List.mem_cons_self _ _ h1 q
      have qb := he e List.mem_cons_self _ _ h2 qa
      refine Trail.inv (fun m' hm' => hs m' ?_) (fun e' he' => he e' (List.mem_cons_of_mem _ he')) h3 qb
      simp only [List.map_cons, List.mem_cons] at hm' ⊢
      exact .inr hm'

section
variable {fin : UInt8} {col : Nat}

theorem held_of_mode {m : Follow} (hm : m = beforeMove ∨ m = colliding ∨ m = afterMove) {x y : Ram} (h : m.Still x y) :
    ∀ a ∈ loading.held, y a = x a := by
  rcases hm with rfl | rfl | rfl <;> exact fun a ha => h.1 a (by revert a; decide)

/-- **One frame in normal control**: the screen does not go left, and the loader stays within `k` of it. -/
theorem Lead.walk {b : Nat} (s : Steer r) (world : (hc r).L < 0xFF00) (p : Behind fin b r) (hb : b + 3 < 16 * col)
    (t : Trail beforeMove (walkEffs fin col) r r') :
    Scroll.screen r ≤ Scroll.screen r' ∧ (Lead k r → Lead k r') := by
  rcases t with t | ⟨a, b1, h1, h2, h3⟩
  · have h := held_of_mode (.inl rfl) t
    exact ⟨Nat.le_of_eq (screen_congr h).symm, fun q => q.congr h⟩
  · have la := held_of_mode (.inl rfl) h1
    have sa : Steer a := Coast.steer (r := r) ⟨fun i hi => h1.1 i (by revert i; decide), .inl (h1.1 _ (by decide)),
      fun c hc => .inl (h1.1 _ (by
        have : ∀ c ∈ colliding.loose.map (·.1), c ∈ beforeMove.held := by decide
        exact this _ (List.mem_map.2 ⟨c, hc, rfl⟩)))⟩ s
    have room : Scroll.screen a + 3 < 65536 := by rw [screen_congr la]; exact screen_room world
    have pb := (p.congr la).stepped sa h2
    let Q : Ram → Prop := fun x => Behind fin (b + 3) x ∧ Scroll.screen r ≤ Scroll.screen x ∧ (Lead k r → Lead k x)
    have q1 : Q b1 := ⟨pb, by rw [← screen_congr la]; exact screen_stepped sa h2 room,
      fun q => (q.congr la).stepped sa h2 room⟩
    have modes : ∀ m' ∈ colliding :: ((walkEffs fin col).drop 1).map (·.2), m' = beforeMove ∨ m' = colliding ∨ m' = afterMove := by
      intro m' hm'
      simp only [walkEffs, List.drop, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl | rfl | rfl <;> simp
    refine (Trail.inv (Q := Q) (fun m' hm' x y st q => ?_) (fun e he x y h q => ?_) h3 q1).2
    · have h := held_of_mode (modes m' hm') st
      exact ⟨q.1.congr h, by rw [screen_congr h]; exact q.2.1, fun l => (q.2.2 l).congr h⟩
    · simp only [walkEffs, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · have e : ∀ a ∈ loading.held, y a = x a := fun i hi => h.1 i (by revert i; decide)
        exact ⟨q.1.pushed h, by rw [screen_congr e]; exact q.2.1, fun l => (q.2.2 l).pushed h⟩
      · have h : y = x := h
        subst h; exact q
      · obtain ⟨hl, _⟩ := h
        have hb' : ahead x < 16 * col := Nat.lt_of_le_of_lt q.1.2 hb
        have sc : Scroll.screen y = Scroll.screen x := by
          rcases hl with h | ⟨e1, e2, _⟩
          · exact screen_congr h
          · unfold Scroll.screen; rw [e1, e2]
        exact ⟨q.1.loaded hb hl, by rw [sc]; exact q.2.1, fun l => (q.2.2 l).loaded q.1.1 hb' hl⟩

end

end Smb.Level.Play
