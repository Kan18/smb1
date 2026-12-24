import Smb.Level.Surface.NapTurn
import Smb.Level.Surface.ScoreFrame

/-!
# A flat goomba over a frame

`nap_frame`: in a frame of the area `late` with `$0E` not 3, 5 or 6, where the flat goombas in the slots 0 and 1 have at least 22 frames left (`D`, at most `21 * $796+k + $77F`), one frame less is left behind it, and none of
them is on its feet, unless it falls. As `score_frame`.
-/
namespace Smb.Level.Surface.Naps
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Score (deads)

variable {k : Foe} {r r' s : Ram} {c : Plan.Core} {C D : Nap → Nat → Prop} {u : Nap} {p : Nat}

/-- What is followed of the slots. -/
structure Slots (C D : Nap → Nat → Prop) (p : Nat) (r : Ram) : Prop where
  zero : Slot 0 C r
  one : Slot 1 D r
  others : Others p r

theorem Slots.same (h : Slots C D p r) (e : ∀ a ∈ bothL ++ calm, r' a = r a) : Slots C D p r' :=
  ⟨h.zero.kept fun i hi => e i (List.mem_append_left _ (both_zero i hi)), h.one.kept fun i hi => e i (List.mem_append_left _ (both_one i hi)), h.others.same fun i hi => e i (List.mem_append_right _ hi)⟩

/-! ## The head -/

theorem front_all {a : UInt16} (h : a ∈ bothL ++ calm) : a ∈ front.held := by
  have := List.all_eq_true.1 (by native_decide : ((bothL ++ calm).all fun a => front.held.contains a) = true) a h
  simpa using this

/-- The slots' cells without the sixth slot's. -/
def fiveL : List UInt16 := bothL ++ (looksBut 5 ++ [0x77F])
theorem Others.six_new (h : Others p r) (e : ∀ a ∈ looksBut 5 ++ [0x77F], r' a = r a) (v : Has (offC 5) r' ∨ Has itemK r') : Others p r' := by
  refine ⟨fun j hj => ?_, v, (phase_same (e 0x77F (List.mem_append_right _ (List.mem_singleton.2 rfl)))).trans h.phase⟩
  have m : ∀ a ∈ lookOf j, r' a = r a := fun a ha => e a (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_filter.2
    ⟨Score.rest_six j hj, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl <;> decide⟩, ha⟩))
  exact (h.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
    (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
theorem Slots.six_new (h : Slots C D p r) (e : ∀ a ∈ fiveL, r' a = r a) (v : Has (offC 5) r' ∨ Has itemK r') : Slots C D p r' :=
  ⟨h.zero.kept fun i hi => e i (List.mem_append_left _ (both_zero i hi)), h.one.kept fun i hi => e i (List.mem_append_left _ (both_one i hi)),
    h.others.six_new (fun i hi => e i (List.mem_append_right _ hi)) v⟩

/-- The cuts behind the timers do nothing to them, but that a power-up takes the sixth. -/
theorem Slots.walk {g e : Bool} (t : Trip g e front (effs2 (headJs.drop 2)) r r') (H : Slots C D p r) : Slots C D p r' := by
  refine Trip.inv (Slots C D p) (fun m' hm x y st q => ?_) (fun j hj x y ef q => ?_) t H
  · have hm : m' = front := by simpa [headJs, effs2] using hm
    subst hm; exact q.same fun a ha => st.1 a (front_all ha)
  · simp only [headJs, effs2, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · have ef : y = x := ef
      subst ef; exact q
    · obtain ⟨_, _, _, _, o⟩ : Scroll.Scrolled x y := ef
      refine q.same fun a ha => o a ?_
      have := List.all_eq_true.1 (by native_decide : ((bothL ++ calm).all fun a => !Scroll.moved.contains a) = true) a ha
      simpa using this
    · obtain ⟨F, hF, c, hc, _, ⟨l, hl, post⟩, same⟩ : Did latePower x y := ef
      obtain rfl := List.mem_singleton.1 hF
      obtain ⟨row, _, rfl⟩ := List.mem_map.1 hc
      obtain rfl := List.mem_singleton.1 hl
      refine q.six_new (clear_of same (by native_decide)) (.inr fun d hd => ?_)
      rw [List.mem_singleton.1 hd]
      have : y 0x1B = 0x2E := by simpa [VS.mem] using post (0x1B, .set [0x2E]) (by simp [powerNew])
      show (VS.set [0x2E, 0x30, 0x31]).mem (y 0x1B) = true
      rw [this]; rfl
    · obtain ⟨_, _, o⟩ : Sunk x y := ef
      exact q.same fun a ha => o a (by revert a; decide) (by revert a; decide)

variable {f0 f1 : Prop} {E F : Nat}

theorem Lies.less {f : Prop} {q : Nap} {i a b : Nat} (h : Lies f a p q i) (e : b ≤ a) : Lies f b p q i := ⟨h.1, fun l => Nat.le_trans e (h.2 l)⟩

/-- **The timers' loop** takes one frame from both. -/
theorem slot_napped {f : Prop} {q0 : Nat} (n : 22 ≤ E) (hk : k ∈ ([0, 1] : List Foe)) (h : Slot k (Early f E (phaseOf r)) r) (w : Napped r r') (hq : q0 = phaseOf r') : Slot k (Early f (E - 1) q0) r' := by
  subst hq
  have low : ∀ a ∈ [k.on, k.kind, k.state, k.speed], a < 0x800 ∧ inRanges clockRanges a = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> decide
  have same (a : UInt16) (ha : a ∈ [k.on, k.kind, k.state, k.speed]) : r' a = r a := w.same a (low a ha).1 (low a ha).2
  have tm : phaseOf r' + 1 = phaseOf r ∧ r' (napT k) = r (napT k) ∨ phaseOf r = 0 ∧ phaseOf r' = 0x14 ∧ r' (napT k) = Room.lower (r (napT k)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    have pick (h : r' (napT 0) = r (napT 0) ∧ r' (napT 1) = r (napT 1)) : r' (napT k) = r (napT k) := hk.elim (fun e => e ▸ h.1) (fun e => e ▸ h.2)
    have pick' (h : r' (napT 0) = Room.lower (r (napT 0)) ∧ r' (napT 1) = Room.lower (r (napT 1))) : r' (napT k) = Room.lower (r (napT k)) := hk.elim (fun e => e ▸ h.1) (fun e => e ▸ h.2)
    rcases w.timers with ⟨_, a, b⟩ | ⟨a, b, d⟩
    · exact .inl ⟨a, pick b⟩
    · exact .inr ⟨a, b, pick' d⟩
  obtain ⟨q, hq, mq, n1, n2⟩ := h
  have foot {l : List UInt8} (h : Has (footC k l) r) : Has (footC k l) r' := foot_cells h (same _ (by simp)) (same _ (by simp)) (same _ (by simp)) (.inl (same _ (by simp)))
  cases q with
  | walk => exact ⟨.walk, foot hq, mq, n1, fun e => (by cases e)⟩
  | dead => exact ⟨.dead, Has.same (l := deadC k) hq fun d hd => same _ (by simp only [deadC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp), mq, n1, fun e => (by cases e)⟩
  | off => exact ⟨.off, Has.same (l := offC k) hq fun d hd => same _ (by rw [List.mem_singleton.1 hd]; simp), mq, n1, fun e => (by cases e)⟩
  | flag => exact ⟨.flag, Has.same (l := flagC k) hq fun d hd => same _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp), mq, n1, fun e => (by cases e)⟩
  | fresh => exact absurd mq (by decide)
  | fell => exact absurd mq (by decide)
  | flat =>
    have t := flat_time hq
    have d := n2 rfl
    have ran {v : UInt8} (e : r' (napT k) = v) (a : 0 < v.toNat) (b : v.toNat ≤ 0x10) : Has (Nap.flat.cells k) r' := (foot hq.left).app fun d hd => by
      rw [List.mem_singleton.1 hd]
      exact mem_bytes.2 (by simp only [Bool.and_eq_true, decide_eq_true_eq]; rw [e]; exact ⟨UInt8.lt_iff_toNat_lt.2 a, UInt8.le_iff_toNat_le.2 b⟩)
    rcases tm with ⟨a, b⟩ | ⟨a, b, e⟩
    · exact ⟨.flat, ran b t.1 t.2, mq, n1, fun _ => by rw [b]; omega⟩
    · have ne : r (napT k) ≠ 0 := fun z => by rw [z] at t; exact absurd t.1 (by decide)
      have l : (Room.lower (r (napT k))).toNat + 1 = (r (napT k)).toNat := by
        unfold Room.lower
        rw [show (r (napT k) != 0) = true by simpa using ne]
        have := t.1
        simp only [ite_true]
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show 1 ≤ _; omega))]
        show _ - 1 + 1 = _; omega
      exact ⟨.flat, ran e (by omega) (by omega), mq, n1, fun _ => by rw [e]; omega⟩

theorem others_napped (h : Others p r) (w : Napped r r') : Others (phaseOf r') r' := by
  have low : ∀ a ∈ looks, a < 0x800 ∧ inRanges clockRanges a = false := by decide
  have e : ∀ a ∈ looks, r' a = r a := fun a ha => w.same a (low a ha).1 (low a ha).2
  refine ⟨fun k hk => ?_, ?_, rfl⟩
  · have e' : r' k.on = r k.on ∧ r' k.kind = r k.kind := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> exact ⟨e _ (by decide), e _ (by decide)⟩
    exact (h.rest k hk).imp (fun h => h.same (by simp [offC, e'.1])) (fun h => h.same (by simp [flagC, e'.1, e'.2]))
  · exact h.six.imp (fun h => h.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e _ (by decide)) (fun h => h.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e _ (by decide))

/-- The two slots in front of a frame, or at the enemies. -/
def Front (f0 f1 : Prop) (E F : Nat) (r : Ram) : Prop := ∃ p, Slots (Early f0 E p) (Early f1 F p) p r
theorem Front.less (h : Front f0 f1 E F r) {a b : Nat} (ha : a ≤ E) (hb : b ≤ F) : Front f0 f1 a b r :=
  let ⟨p, s⟩ := h
  ⟨p, let ⟨q, x, m, y⟩ := s.zero; ⟨q, x, m, y.less ha⟩, let ⟨q, x, m, y⟩ := s.one; ⟨q, x, m, y.less hb⟩, s.others⟩

theorem Front.head {g e : Bool} (n0 : 22 ≤ E) (n1 : 22 ≤ F) (t : Trip g e front (effs2 headJs) r r') (H : Front f0 f1 E F r) : Front f0 f1 (E - 1) (F - 1) r' := by
  obtain ⟨x, y, s1, e1, t⟩ := Trip.must t
  have e1 : y = x := e1
  subst e1
  have still {x y : Ram} (s : front.Still x y) (h : Front f0 f1 E F x) : Front f0 f1 E F y := let ⟨p, h⟩ := h; ⟨p, h.same fun a ha => s.1 a (front_all ha)⟩
  have H := still s1 H
  rcases Trip.opt t with t | ⟨x, z, s2, w, t⟩
  · obtain ⟨p, h⟩ := H
    exact Front.less ⟨p, h.walk t⟩ (Nat.sub_le _ _) (Nat.sub_le _ _)
  · obtain ⟨p, h⟩ := still s2 H
    have w : Napped x z := w
    obtain rfl := h.others.phase
    exact ⟨_, Slots.walk t ⟨slot_napped n0 (by decide) h.zero w rfl, slot_napped n1 (by decide) h.one w rfl, others_napped h.others w⟩⟩

/-- Behind a frame: one frame less, and what was flat is not on its feet. -/
def Behind (f0 f1 : Prop) (E F : Nat) (r : Ram) : Prop := ∃ p, Slots (Lies f0 (E - 1) p) (Lies f1 (F - 1) p) p r
theorem Front.behind (h : Front f0 f1 (E - 1) (F - 1) r) : Behind f0 f1 E F r :=
  let ⟨p, s⟩ := h
  ⟨p, let ⟨q, x, _, y⟩ := s.zero; ⟨q, x, y⟩, let ⟨q, x, _, y⟩ := s.one; ⟨q, x, y⟩, s.others⟩

/-! ## The loader -/

/-- A star flag in the slot is as good. -/
def Falls (C : Nap → Nat → Prop) : Prop := ∀ q n, C q n → C .flag n
theorem Lies.falls {f : Prop} : Falls (Lies f E p) := fun _ _ _ => ⟨fun _ e => (by cases e), fun e => (by cases e)⟩

theorem flag_slot (F : Falls C) (h : Slot k C r) (f : Has (flagC k) r') (e : r' (napT k) = r (napT k)) : Has (Nap.flag.cells k) r' ∧ C .flag (r' (napT k)).toNat := by
  obtain ⟨q, _, n⟩ := h
  exact ⟨f, by rw [e]; exact F q _ n⟩

theorem Slots.loaded (F : Falls C) (G : Falls D) (H : Slots C D p r) (d : Did lateFams r r') : Slots C D p r' := by
  obtain ⟨F', hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := d
  have five (s : ∀ a, a < 0x800 → inRanges (lateWrites ++ slotCellsOf 5) a = false → r' a = r a) (h : Has (offC 5) r' ∨ Has itemK r') : Slots C D p r' :=
    H.six_new (clear_of s (by native_decide)) h
  simp only [lateFams, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hF
  rcases hF with rfl | rfl | rfl | ⟨k, _, rfl⟩
  · obtain rfl := List.mem_singleton.1 hq
    simp only [poleEmpty, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact five same (.inl (Has.right post))
    · exact five same (.inl (Has.right post))
    · exact five same (.inr (Has.right post))
    · exact five same (.inr (Has.right post))
  · obtain rfl := List.mem_singleton.1 hq
    simp only [poleItem, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact five same (.inr (Has.right post))
  · exact H.same (clear_of same (by native_decide))
  · obtain rfl := List.mem_singleton.1 hq
    have new : Has (starNew k) r' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact Has.right post
    have flag : Has (flagC k) r' := fun d hd => by
      simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact new (onOf k, .set [1]) (by simp [starNew])
      · exact new (idOf k, .set [0x31]) (by simp [starNew])
    have f : (starFam k).writes = lateWrites ++ slotCellsOf k := rfl
    rw [f] at same
    have num : ∀ a ∈ timesL, r' a = r a := clear_of same (List.all_eq_true.1 (by native_decide : allSlots.all (fun k => timesL.all fun a =>
      decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true) k (List.mem_finRange k))
    have oth (j : Foe) (e : j ≠ k) : ∀ a ∈ [j.on, j.kind, j.state, j.speed], r' a = r a :=
      clear_of same (by
        have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : allSlots.all (fun k : Foe => allSlots.all fun j : Foe => j == k ||
          ([j.on, j.kind, j.state, j.speed] : List UInt16).all fun a => decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true) k (List.mem_finRange k)) j (List.mem_finRange j)
        simpa [e] using this)
    have slot (j : Foe) (e : j ≠ k) (n : napT j ∈ timesL) : ∀ a ∈ slotL j ++ [j.speed], r' a = r a := fun a ha => by
      simp only [slotL, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact oth j e _ (by simp)
      · exact oth j e _ (by simp)
      · exact oth j e _ (by simp)
      · exact num _ n
      · exact oth j e _ (by simp)
    refine ⟨?_, ?_, fun j hj => ?_, ?_, ?_⟩
    · by_cases e : (0 : Foe) = k
      · subst e; exact ⟨.flag, flag_slot F H.zero flag (num _ (by decide))⟩
      · exact H.zero.kept (slot 0 e (by decide))
    · by_cases e : (1 : Foe) = k
      · subst e; exact ⟨.flag, flag_slot G H.one flag (num _ (by decide))⟩
      · exact H.one.kept (slot 1 e (by decide))
    · by_cases e : j = k
      · subst e; exact .inr flag
      · exact (H.others.rest j hj).imp (fun h => h.same fun d hd => oth j e _ (by rw [List.mem_singleton.1 hd]; simp))
          (fun h => h.same fun d hd => oth j e _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp))
    · by_cases e : (5 : Foe) = k
      · subst e
        have k1 : r' 0x1B = 0x31 := by
          have : (VS.set [0x31]).mem (r' 0x1B) = true := flag (Foe.kind 5, .set [0x31]) (List.mem_cons_of_mem _ List.mem_cons_self)
          simpa only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] using this
        exact .inr fun d hd => by rw [List.mem_singleton.1 hd]; show (VS.set [0x2E, 0x30, 0x31]).mem (r' 0x1B) = true; rw [k1]; rfl
      · exact H.others.six.imp (fun h => h.same fun d hd => oth 5 e _ (by rw [List.mem_singleton.1 hd]; decide))
          (fun h => h.same fun d hd => oth 5 e _ (by rw [List.mem_singleton.1 hd]; decide))
    · exact (phase_same (num 0x77F (by decide))).trans H.others.phase

/-! ## The way to the end -/

theorem cl_mem (q : Nap) : q.cl ∈ ends := by cases q <;> decide

/-- What holds on that way: the slots, and slot 0's sort is one of `u`. -/
def Tailed (u : Nap) (C D : Nap → Nat → Prop) (p : Nat) (r : Ram) : Prop := (∃ q : Nap, q.cl = u ∧ Has (q.cells 0) r ∧ C q (r (napT 0)).toNat) ∧ Slot 1 D r ∧ Others p r

theorem Slots.tailed (h : Slots C D p r) : ∃ u ∈ ends, Tailed u C D p r := let ⟨q, a, b⟩ := h.zero; ⟨q.cl, cl_mem q, ⟨q, rfl, a, b⟩, h.one, h.others⟩
theorem Tailed.slots (h : Tailed u C D p r) : Slots C D p r := let ⟨⟨q, _, a, b⟩, o, x⟩ := h; ⟨⟨q, a, b⟩, o, x⟩

theorem Tailed.pre (h : Tailed u C D p r) : Has u.pre r := by
  obtain ⟨⟨q, rfl, hq, _⟩, _⟩ := h
  cases q with
  | off => exact fun _ h => absurd h List.not_mem_nil
  | flag => exact fun _ h => absurd h List.not_mem_nil
  | _ => exact fun d hd => by rw [List.mem_singleton.1 hd]; exact hq (Foe.state 0, _) (by simp [Nap.cells, footC, deadC, Nap.cl, Nap.states, deads])

theorem Tailed.still (h : Tailed u C D p r) (s : (back u).Still r r') : Tailed u C D p r' := by
  have held {l : List UInt16} (h : l.all (fun a => (bothL ++ calm).contains a && a != 0x1E) = true) : ∀ a ∈ l, r' a = r a := fun a ha => by
    have := List.all_eq_true.1 h a ha
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
    exact s.1 a (List.mem_filter.2 ⟨this.1, this.2⟩)
  have st : r' (Foe.state 0) = r (Foe.state 0) ∨ u.states.mem (r' (Foe.state 0)) = true := s.2 (0x1E, u.states) List.mem_cons_self
  obtain ⟨⟨q, rfl, hp, n⟩, o, x⟩ := h
  have e := held (l := [Foe.on 0, Foe.kind 0, napT 0, Foe.speed 0]) (by native_decide)
  have tm : r' (napT 0) = r (napT 0) := e _ (by simp)
  refine ⟨⟨q, rfl, fun d hd => ?_, by rw [tm]; exact n⟩, o.kept (held (by native_decide)), x.same (held (by native_decide))⟩
  have old := hp d hd
  have eq {a : UInt16} {v : VS} (m : d = (a, v)) (h : a ∈ [Foe.on 0, Foe.kind 0, napT 0, Foe.speed 0]) : d.2.mem (r' d.1) = true := by subst m; show v.mem (r' a) = true; rw [e a h]; exact old
  have sp (m : d = (Foe.state 0, q.cl.states)) : d.2.mem (r' d.1) = true := st.elim (fun st => by rw [m] at old ⊢; show VS.mem _ (r' (Foe.state 0)) = true; rw [st]; exact old) (fun st => by rw [m]; exact st)
  cases q <;> simp only [Nap.cells, footC, deadC, offC, flagC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  · rcases hd with h | h | h | h
    · exact eq h (by simp)
    · exact eq h (by simp)
    · exact sp h
    · exact eq h (by simp)
  · rcases hd with h | h | h | h | h
    · exact eq h (by simp)
    · exact eq h (by simp)
    · exact sp h
    · exact eq h (by simp)
    · exact eq h (by simp)
  · rcases hd with h | h | h | h | h
    · exact eq h (by simp)
    · exact eq h (by simp)
    · exact sp h
    · exact eq h (by simp)
    · exact eq h (by simp)
  · rcases hd with h | h | h | h
    · exact eq h (by simp)
    · exact eq h (by simp)
    · exact sp h
    · exact eq h (by simp)
  · rcases hd with h | h | h
    · exact eq h (by simp)
    · exact eq h (by simp)
    · exact sp h
  · exact eq hd (by simp)
  · rcases hd with h | h
    · exact eq h (by simp)
    · exact eq h (by simp)

theorem loaded_time {r r' : Ram} (d : Did lateFams r r') : r' (napT 0) = r (napT 0) := by
  obtain ⟨F, hF, q, hq, _, _, same⟩ := d
  have k := List.all_eq_true.1 (by native_decide : (lateFams.all fun F => !inRanges F.writes (napT 0)) = true) F hF
  exact same _ (by decide) (by simpa using k)

theorem Tailed.loaded (F : Falls C) (G : Falls D) (h : Tailed u C D p r) (d : Did lateFams r r') : Tailed u C D p r' := by
  have S := h.slots.loaded F G d
  obtain ⟨⟨q, rfl, hp, n⟩, _⟩ := h
  refine ⟨?_, S.one, S.others⟩
  have tm := loaded_time d
  rcases loaded_zero d with e | ⟨z, f⟩
  · refine ⟨q, rfl, Nap.near hp (fun a ha => ?_) (.inl (e _ (by simp [wholeOf]))), by rw [tm]; exact n⟩
    simp only [slotL, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact e _ (by simp [wholeOf])
    · exact e _ (by simp [wholeOf])
    · exact e _ (by simp [wholeOf])
    · exact tm
  · have no (h : (VS.set [1]).mem (r (Foe.on 0)) = true) : False := by
      have z : r (Foe.on 0) = 0 := z
      rw [z] at h; cases h
    have fl := flag_slot F ⟨q, hp, n⟩ f tm
    cases q with
    | off => exact ⟨.flag, rfl, fl⟩
    | flag => exact ⟨.flag, rfl, fl⟩
    | walk => exact (no (hp (Foe.on 0, .set [1]) (by simp [Nap.cells, footC]))).elim
    | fell => exact (no (hp (Foe.on 0, .set [1]) (by simp [Nap.cells, footC]))).elim
    | flat => exact (no (hp (Foe.on 0, .set [1]) (by simp [Nap.cells, footC]))).elim
    | fresh => exact (no (hp (Foe.on 0, .set [1]) (by simp [Nap.cells, footC]))).elim
    | dead => exact (no (hp (Foe.on 0, .set [1]) (by simp [Nap.cells, deadC]))).elim

/-! ## The frame -/

/-- The cells that must come through from `$808F` to the pause test. -/
def startCells : List UInt16 := front.cells ++ stRoam.map (·.1)
theorem nap_start : late.startOk startCells = true := by native_decide
theorem nap_gate : late.gateOk headHints startCells = true := by native_decide
theorem nap_within : (front.cells ++ stRoam.map (·.1)).all (startCells.contains ·) = true := by native_decide

/-- **The body of the handler**, from `$808F` to `$8178`. -/
theorem nap_body (K : Checks) (n0 : 22 ≤ E) (m0 : E ≤ 337) (n1 : 22 ≤ F) (m1 : F ≤ 337) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (hst : Has stRoam c.p.ram) (mm : late.Mem c.p.ram) (H : Front f0 f1 E F c.p.ram) : Thru late.spec [] c (late.Ran (fun _ r' => Behind f0 f1 E F r') c.p.ram) := by
  have ext := Area.routine late_loader
  have hl := late_limits
  have wi := nap_within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  refine (late.start nap_start h hf h2 mm).bind fun c1 R => ?_
  have w1' {a : UInt16} (ha : a ∈ startCells) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have g0 : late.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) hl ext _ _ _ _ nap_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) g0 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ startCells) : c2.p.ram a = c.p.ram a := (t.2.1 a ha).trans (w1' ha)
  have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
  have still : front.Still c.p.ram c2.p.ram := .of_same fun a ha => w2 (wi a (List.mem_append_left _ ha))
  have f2' : late.Fit (gateBox stRoam) c2 := by
    refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
    · rw [w2 (wi _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)))]; exact hst d hd
  refine (Thru.drop (Area.trip hl ext headJs _ _ _ _ K.head (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (Needs2.trivial (fun j hj r => by
      simp only [headJs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro) _))).bind fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t => exact Thru.here a.bad (d.quiet hl) ⟨a, b, d, e, s, (H.head n0 n1 t).behind⟩
  | fit l e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f3⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨g1, g2⟩ := Here.of_fit f3
  obtain ⟨p, M⟩ := H.head n0 n1 t
  refine (Thru.drop (slots_run K (by omega) (by omega) g1 (g2.unsort body_plain) M.zero M.one M.others)).bind fun c4 G => ?_
  obtain ⟨u, hu, G'⟩ := Slots.tailed ⟨G.zero, G.one, G.others⟩
  let Q := Tailed u (Lies f0 (E - 1) p) (Lies f1 (F - 1) p) p
  have q {m' : Follow} (hm : m' = back u) {x y : Ram} (st : m'.Still x y) (q : Q x) : Q y := by
    subst hm; exact Tailed.still q st
  refine (Thru.drop (Area.trip hl ext (tailJs u) _ _ _ _ (List.all_eq_true.1 K.tail u hu) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (G.here.fit (l := sorted (u.pre ++ turnC 5)) (Has.sort (G'.pre.app G.tl)))
    (Needs2.inv Q (fun m' hm x y st => q (by simpa [tailJs] using hm) st)
      (fun j hj x y ef k => by rw [List.mem_singleton.1 hj] at ef; exact Tailed.loaded Lies.falls Lies.falls k ef)
      (fun j hj x k => by rw [List.mem_singleton.1 hj]; exact k.2.2.six) G'))).mono fun c5 T => ?_
  cases T with
  | done a b d e s' t' =>
    refine ⟨a, b, d, e, fun i hi => ((s' i hi).trans (G.same i hi)).trans (s i hi), ?_⟩
    refine ⟨p, Tailed.slots (Trip.inv Q (fun m' hm x y st => q (by simpa [tailJs, effs2] using hm) st)
      (fun j hj x y ef k => by
        have hj : j = (.opt, lateLoadJ.eff, back u) := by simpa [tailJs, effs2] using hj
        subst hj; exact Tailed.loaded Lies.falls Lies.falls k ef) t' G')⟩
  | fit l e => cases e

/-- **A frame.** -/
theorem nap_frame (K : Checks) (n0 : 22 ≤ E) (m0 : E ≤ 337) (n1 : 22 ≤ F) (m1 : F ≤ 337) {c : Plan.Core} (he : Entry late.Between c) (hst : Has stRoam c.p.ram) (H : Front f0 f1 E F c.p.ram) :
    ∀ m c', Tick oneOne c m c' → Behind f0 f1 E F c'.p.ram := by
  suffices x : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => late.Between r ∧ Behind f0 f1 E F r) c' from fun m c' t => (x.2 m c' t).2.ram.2
  rw [← late_spec]
  have quiet : late.spec.out c.p.ram = false := he.ram.mem.quiet late_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := nap_body K n0 m0 n1 m1 (c := (Mach.run 5 t).core) head.here q5
    (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact hst) (by rw [ram5]; exact he.ram.mem) (by rw [ram5]; exact H)
  rw [ram5] at body
  intro j hcl
  rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨m, hm, s, d⟩
  · exact Or.inl stop
  · refine Or.inr ⟨m, hm, s, d.here, ⟨⟨d.mem, d.two, by rw [d.same _ (by decide)]; exact he.ram.decimal⟩, d.rel⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [d.same _ (by decide)]; exact he.frame.saved.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.2
    · have := VS.sub_sound late_low (d.mem.glob 0x778)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨i, hi, e⟩ := this
      rw [← e, UInt8.lt_iff_toNat_lt]
      simp; omega

#print axioms nap_body
#print axioms nap_frame
end Smb.Level.Surface.Naps
