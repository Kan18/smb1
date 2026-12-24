import Smb.Level.Surface.ScoreTurn

/-!
# The goombas' scores over a frame

`score_frame`: in a frame of the area `late` with `$0E` not 3, 5 or 6 the slots 0 and 1 stay within their counts (`Paid`): the count is one less if the points of the slot were added in this frame, that is, if the time of
its number went from `$2B` to `$2A`. As `late_frame`, but nothing is said of the goombas' places.
-/
namespace Smb.Level.Surface.Score
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

variable {k : Foe} {r r' s : Ram} {c : Plan.Core} {C D : Goon → Nat → Prop} {u : Goon}

/-- What is followed of the slots. -/
structure Slots (C D : Goon → Nat → Prop) (r : Ram) : Prop where
  zero : Slot 0 C r
  one : Slot 1 D r
  others : Others r

theorem Slots.same (h : Slots C D r) (e : ∀ a ∈ bothL ++ calm, r' a = r a) : Slots C D r' :=
  ⟨h.zero.kept fun i hi => e i (List.mem_append_left _ (both_zero i hi)), h.one.kept fun i hi => e i (List.mem_append_left _ (both_one i hi)), h.others.same fun i hi => e i (List.mem_append_right _ hi)⟩

/-! ## The head -/

theorem front_all {a : UInt16} (h : a ∈ bothL ++ calm) : a ∈ front.held := by
  have := List.all_eq_true.1 (by native_decide : ((bothL ++ calm).all fun a => front.held.contains a) = true) a h
  simpa using this

/-- The slots' cells without the sixth slot's. -/
def fiveL : List UInt16 := bothL ++ (looksBut 5 ++ [numT 2, numT 3, numT 4])
theorem Others.six_new (h : Others r) (e : ∀ a ∈ looksBut 5 ++ [numT 2, numT 3, numT 4], r' a = r a) (v : Has (offC 5) r' ∨ Has itemK r') : Others r' := by
  refine ⟨fun j hj => ?_, v, fun j hj => ?_⟩
  · have m : ∀ a ∈ lookOf j, r' a = r a := fun a ha => e a (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_filter.2
      ⟨rest_six j hj, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl <;> decide⟩, ha⟩))
    exact (h.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
      (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
  · have : r' (numT j) = r (numT j) := e _ (List.mem_append_right _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; rcases hj with rfl | rfl | rfl <;> simp))
    rw [this]; exact h.none j hj
theorem Slots.six_new (h : Slots C D r) (e : ∀ a ∈ fiveL, r' a = r a) (v : Has (offC 5) r' ∨ Has itemK r') : Slots C D r' :=
  ⟨h.zero.kept fun i hi => e i (List.mem_append_left _ (both_zero i hi)), h.one.kept fun i hi => e i (List.mem_append_left _ (both_one i hi)),
    h.others.six_new (fun i hi => e i (List.mem_append_right _ hi)) v⟩

/-- The cuts before the slots do nothing to them, but that a power-up takes the sixth. -/
theorem Slots.head {g e : Bool} (t : Trip g e front (effs2 headJs) r r') (H : Slots C D r) : Slots C D r' := by
  refine Trip.inv (Slots C D) (fun m' hm x y st q => ?_) (fun j hj x y ef q => ?_) t H
  · have hm : m' = front := by simpa [headJs, lateHead, effs2] using hm
    subst hm; exact q.same fun a ha => st.1 a (front_all ha)
  · simp only [headJs, lateHead, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · have ef : y = x := ef
      subst ef; exact q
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

/-! ## The loader -/

/-- A star flag in the slot is as good. -/
def Falls (C : Goon → Nat → Prop) : Prop := ∀ q n, C q n → C .flag n
theorem Paid.falls {z t w : Nat} : Falls (Paid z t w) := fun q n h => by
  have a : lift z q = 0 ∨ q.worth = 3 := by
    by_cases f : q.foot = true
    · exact .inr (foot_worth q f)
    · exact .inl (lift_low (.inr (by simpa using f)))
  have b : lift z q ≤ 1 := by unfold lift; split <;> omega
  have e : Goon.flag.worth = 0 := rfl
  have e' : lift z .flag = 0 := lift_low (.inr rfl)
  unfold Paid at *; omega

theorem flag_slot (F : Falls C) (h : Slot k C r) (f : Has (flagC k) r') (e : r' (numT k) = r (numT k)) : Has (Goon.flag.cells k) r' ∧ C .flag (r' (numT k)).toNat := by
  obtain ⟨q, hq, n⟩ := h
  exact ⟨f.app (late_iff.2 (by rw [e]; exact Goon.late_ hq)), by rw [e]; exact F q _ n⟩

theorem Slots.loaded (F : Falls C) (G : Falls D) (H : Slots C D r) (d : Did lateFams r r') : Slots C D r' := by
  obtain ⟨F', hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := d
  have five (s : ∀ a, a < 0x800 → inRanges (lateWrites ++ slotCellsOf 5) a = false → r' a = r a) (h : Has (offC 5) r' ∨ Has itemK r') : Slots C D r' :=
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
    have num : ∀ a ∈ numL, r' a = r a := clear_of same (List.all_eq_true.1 (by native_decide : allSlots.all (fun k => numL.all fun a =>
      decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true) k (List.mem_finRange k))
    have oth (j : Foe) (e : j ≠ k) : ∀ a ∈ [j.on, j.kind, j.state, j.speed], r' a = r a :=
      clear_of same (by
        have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : allSlots.all (fun k : Foe => allSlots.all fun j : Foe => j == k ||
          ([j.on, j.kind, j.state, j.speed] : List UInt16).all fun a => decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true) k (List.mem_finRange k)) j (List.mem_finRange j)
        simpa [e] using this)
    have slot (j : Foe) (e : j ≠ k) (n : numT j ∈ numL) : ∀ a ∈ slotL j ++ [j.speed], r' a = r a := fun a ha => by
      simp only [slotL, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact oth j e _ (by simp)
      · exact oth j e _ (by simp)
      · exact oth j e _ (by simp)
      · exact num _ n
      · exact oth j e _ (by simp)
    refine ⟨?_, ?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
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
    · have : r' (numT j) = r (numT j) := num _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl <;> decide)
      rw [this]; exact H.others.none j hj

/-! ## The way to the end -/

/-- The sorts that the way to the end tells apart. -/
def Goon.cl : Goon → Goon
  | .woke => .walk
  | .stuck => .flat
  | .limp => .dead
  | .flag => .off
  | q => q
theorem cl_mem (q : Goon) : q.cl ∈ ([.walk, .flat, .dead, .off] : List Goon) := by cases q <;> decide

/-- What holds on that way: the slots, and slot 0's sort is one of `u`. -/
def Tailed (u : Goon) (C D : Goon → Nat → Prop) (r : Ram) : Prop := (∃ p : Goon, p.cl = u ∧ Has (p.cells 0) r ∧ C p (r (numT 0)).toNat) ∧ Slot 1 D r ∧ Others r

theorem Slots.tailed (h : Slots C D r) : ∃ u ∈ ([.walk, .flat, .dead, .off] : List Goon), Tailed u C D r := let ⟨p, a, b⟩ := h.zero; ⟨p.cl, cl_mem p, ⟨p, rfl, a, b⟩, h.one, h.others⟩
theorem Tailed.slots (h : Tailed u C D r) : Slots C D r := let ⟨⟨p, _, a, b⟩, o, x⟩ := h; ⟨⟨p, a, b⟩, o, x⟩

theorem Tailed.pre (h : Tailed u C D r) : Has u.pre r := by
  obtain ⟨⟨p, rfl, hp, _⟩, _⟩ := h
  cases p with
  | off => exact fun _ h => absurd h List.not_mem_nil
  | flag => exact fun _ h => absurd h List.not_mem_nil
  | _ => exact fun d hd => by rw [List.mem_singleton.1 hd]; exact hp (Foe.state 0, _) (by simp [Goon.cells, footC, paceC, deadC, Goon.cl, Goon.states, deads])

theorem Tailed.still (h : Tailed u C D r) (s : (back u).Still r r') : Tailed u C D r' := by
  have held {l : List UInt16} (h : l.all (fun a => (bothL ++ calm).contains a && a != 0x1E) = true) : ∀ a ∈ l, r' a = r a := fun a ha => by
    have := List.all_eq_true.1 h a ha
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
    exact s.1 a (List.mem_filter.2 ⟨this.1, this.2⟩)
  have st : r' (Foe.state 0) = r (Foe.state 0) ∨ u.states.mem (r' (Foe.state 0)) = true := s.2 (0x1E, u.states) List.mem_cons_self
  obtain ⟨⟨p, rfl, hp, n⟩, o, x⟩ := h
  have e := held (l := [Foe.on 0, Foe.kind 0, numT 0, Foe.speed 0]) (by native_decide)
  have tm : r' (numT 0) = r (numT 0) := e _ (by simp)
  refine ⟨⟨p, rfl, fun d hd => ?_, by rw [tm]; exact n⟩, o.kept (held (by native_decide)), x.same (held (by native_decide))⟩
  have old := hp d hd
  have eq {a : UInt16} {v : VS} (m : d = (a, v)) (h : a ∈ [Foe.on 0, Foe.kind 0, numT 0, Foe.speed 0]) : d.2.mem (r' d.1) = true := by subst m; show v.mem (r' a) = true; rw [e a h]; exact old
  have sp (m : d = (Foe.state 0, p.cl.states)) : d.2.mem (r' d.1) = true := st.elim (fun st => by rw [m] at old ⊢; show VS.mem _ (r' (Foe.state 0)) = true; rw [st]; exact old) (fun st => by rw [m]; exact st)
  cases p <;> simp only [Goon.cells, footC, paceC, early, newC, some_, deadC, offC, flagC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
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
  · rcases hd with h | h | h | h
    · exact eq h (by simp)
    · exact eq h (by simp)
    · exact sp h
    · exact eq h (by simp)
  · rcases hd with h | h
    · exact eq h (by simp)
    · exact eq h (by simp)
  · rcases hd with h | h | h
    · exact eq h (by simp)
    · exact eq h (by simp)
    · exact eq h (by simp)

theorem loaded_num {r r' : Ram} (d : Did lateFams r r') : r' (numT 0) = r (numT 0) := by
  obtain ⟨F, hF, q, hq, _, _, same⟩ := d
  have k := List.all_eq_true.1 (by native_decide : (lateFams.all fun F => !inRanges F.writes (numT 0)) = true) F hF
  exact same _ (by decide) (by simpa using k)

theorem Tailed.loaded (F : Falls C) (G : Falls D) (h : Tailed u C D r) (d : Did lateFams r r') : Tailed u C D r' := by
  have S := h.slots.loaded F G d
  obtain ⟨⟨p, rfl, hp, n⟩, _⟩ := h
  refine ⟨?_, S.one, S.others⟩
  have tm := loaded_num d
  rcases loaded_zero d with e | ⟨z, f⟩
  · refine ⟨p, rfl, Goon.near hp (fun a ha => ?_) (.inl (e _ (by simp [wholeOf]))), by rw [tm]; exact n⟩
    simp only [slotL, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact e _ (by simp [wholeOf])
    · exact e _ (by simp [wholeOf])
    · exact e _ (by simp [wholeOf])
    · exact tm
  · have no (h : (VS.set [1]).mem (r (Foe.on 0)) = true) : False := by
      have z : r (Foe.on 0) = 0 := z
      rw [z] at h; cases h
    have fl := flag_slot F ⟨p, hp, n⟩ f tm
    cases p with
    | off => exact ⟨.flag, rfl, fl⟩
    | flag => exact ⟨.flag, rfl, fl⟩
    | walk => exact (no (hp (Foe.on 0, .set [1]) (by simp [Goon.cells, footC]))).elim
    | flat => exact (no (hp (Foe.on 0, .set [1]) (by simp [Goon.cells, footC]))).elim
    | woke => exact (no (hp (Foe.on 0, .set [1]) (by simp [Goon.cells, footC]))).elim
    | stuck => exact (no (hp (Foe.on 0, .set [1]) (by simp [Goon.cells, footC]))).elim
    | dead => exact (no (hp (Foe.on 0, .set [1]) (by simp [Goon.cells, deadC]))).elim
    | limp => exact (no (hp (Foe.on 0, .set [1]) (by simp [Goon.cells, deadC]))).elim

/-! ## The frame -/

/-- A count for each of the two slots. -/
def Owes (w : Nat) (q : Goon) (n : Nat) : Prop := q.worth + bit n ≤ w
/-- The slots at the start of a frame, and what may still come. -/
def Start (w0 w1 : Nat) (r : Ram) : Prop := Slots (Owes w0) (Owes w1) r
/-- `$1E+k` and `$12C+k` at the start of the frame. -/
def PaidIn (k : Foe) (w : Nat) (r : Ram) : Goon → Nat → Prop := Paid (r k.state).toNat (r (numT k)).toNat w
def Done (w0 w1 : Nat) (r r' : Ram) : Prop := Slots (PaidIn 0 w0 r) (PaidIn 1 w1 r) r'

theorem Goon.fits {q : Goon} (h : Has (q.cells k) r) : Fits (r k.state).toNat q := by
  have a (l : List UInt8) (h : Has (footC k l) r) : r k.state ∈ l := by simpa [VS.mem] using h (k.state, .set l) (by simp [footC, paceC])
  have up (h : Has (footC k [0, 1, 2, 3]) r) : (r k.state).toNat ≠ 4 := by
    have := a _ h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e <;> rw [e] <;> decide
  have lo (h : Has (footC k [4]) r) : (r k.state).toNat = 4 := by rw [List.mem_singleton.1 (a _ h)]; rfl
  cases q with
  | walk => exact ⟨fun _ => up h.left, (fun h => by cases h)⟩
  | woke => exact ⟨fun _ => up h.left, (fun h => by cases h)⟩
  | flat => exact ⟨(fun h => by cases h), fun _ => lo h.left⟩
  | stuck => exact ⟨(fun h => by cases h), fun _ => lo h.left⟩
  | _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- The cells that must come through from `$808F` to the pause test. -/
def startCells : List UInt16 := front.cells ++ stRoam.map (·.1)
theorem score_start : late.startOk startCells = true := by native_decide
theorem score_gate : late.gateOk headHints startCells = true := by native_decide
theorem score_within : (front.cells ++ stRoam.map (·.1)).all (startCells.contains ·) = true := by native_decide

theorem Start.done {w0 w1 : Nat} (h : Start w0 w1 r) (e : ∀ a ∈ front.held, r' a = r a) : Done w0 w1 r r' := by
  have h' : Slots (Owes w0) (Owes w1) r' := h.same fun a ha => e a (front_all ha)
  have p (k : Foe) (w : Nat) (h : Slot k (Owes w) r') (e : r' (numT k) = r (numT k)) : Slot k (PaidIn k w r) r' := by
    obtain ⟨q, a, b⟩ := h
    refine ⟨q, a, ?_⟩
    rw [e] at b ⊢
    unfold PaidIn Paid rung; unfold Owes at b
    split <;> omega
  exact ⟨p 0 w0 h'.zero (e _ (front_all (by decide))), p 1 w1 h'.one (e _ (front_all (by decide))), h'.others⟩

/-- **The body of the handler**, from `$808F` to `$8178`. -/
theorem score_body (K : Checks) {w0 w1 : Nat} {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (hst : Has stRoam c.p.ram) (mm : late.Mem c.p.ram) (H : Start w0 w1 c.p.ram) : Thru late.spec [] c (late.Ran (Done w0 w1) c.p.ram) := by
  have ext := Area.routine late_loader
  have hl := late_limits
  have wi := score_within
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at wi
  refine (late.start score_start h hf h2 mm).bind fun c1 R => ?_
  have w1' {a : UInt16} (ha : a ∈ startCells) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have f1 : late.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) hl ext _ _ _ _ score_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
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
      simp only [headJs, lateHead, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact True.intro) _))).bind fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t => exact Thru.here a.bad (d.quiet hl) ⟨a, b, d, e, s, H.done (paused (es := effs2 (headJs.drop 2)) t (by decide)).1⟩
  | fit l e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f3⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨g1, g2⟩ := Here.of_fit f3
  -- the times at `$AEF6` are those at the start
  have H' : Slots (Fresh (c.p.ram (Foe.state 0)).toNat (c.p.ram (numT 0)).toNat w0) (Fresh (c.p.ram (Foe.state 1)).toNat (c.p.ram (numT 1)).toNat w1) c.p.ram :=
    ⟨let ⟨q, a, b⟩ := H.zero; ⟨q, a, rfl, q.fits a, b⟩, let ⟨q, a, b⟩ := H.one; ⟨q, a, rfl, q.fits a, b⟩, H.others⟩
  have M := H'.head t
  refine (Thru.drop (slots_run K g1 (g2.unsort body_plain) M.zero M.one M.others)).bind fun c4 G => ?_
  obtain ⟨u, hu, G'⟩ := Slots.tailed ⟨G.zero, G.one, G.others⟩
  let Q := Tailed u (PaidIn 0 w0 c.p.ram) (PaidIn 1 w1 c.p.ram)
  have q {m' : Follow} (hm : m' = back u) {x y : Ram} (st : m'.Still x y) (q : Q x) : Q y := by
    subst hm; exact Tailed.still q st
  refine (Thru.drop (Area.trip hl ext (tailJs u) _ _ _ _ (List.all_eq_true.1 K.tail u hu) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (G.here.fit (l := sorted (u.pre ++ turnC 5)) (Has.sort (G'.pre.app G.tl)))
    (Needs2.inv Q (fun m' hm x y st => q (by simpa [tailJs] using hm) st)
      (fun j hj x y ef k => by rw [List.mem_singleton.1 hj] at ef; exact Tailed.loaded Paid.falls Paid.falls k ef)
      (fun j hj x k => by rw [List.mem_singleton.1 hj]; exact k.2.2.six) G'))).mono fun c5 T => ?_
  cases T with
  | done a b d e s' t' =>
    refine ⟨a, b, d, e, fun i hi => ((s' i hi).trans (G.same i hi)).trans (s i hi), ?_⟩
    exact Tailed.slots (Trip.inv Q (fun m' hm x y st => q (by simpa [tailJs, effs2] using hm) st)
      (fun j hj x y ef k => by
        have hj : j = (.opt, lateLoadJ.eff, back u) := by simpa [tailJs, effs2] using hj
        subst hj; exact Tailed.loaded Paid.falls Paid.falls k ef) t' G')
  | fit l e => cases e

/-- **A frame.** -/
theorem score_frame (K : Checks) {w0 w1 : Nat} {c : Plan.Core} (he : Entry late.Between c) (hst : Has stRoam c.p.ram) (H : Start w0 w1 c.p.ram) :
    ∀ m c', Tick oneOne c m c' → Done w0 w1 c.p.ram c'.p.ram := by
  suffices x : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => late.Between r ∧ Done w0 w1 c.p.ram r) c' from fun m c' t => (x.2 m c' t).2.ram.2
  rw [← late_spec]
  have quiet : late.spec.out c.p.ram = false := he.ram.mem.quiet late_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := score_body K (c := (Mach.run 5 t).core) head.here q5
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

#print axioms score_body
#print axioms score_frame
end Smb.Level.Surface.Score
