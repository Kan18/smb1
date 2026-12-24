import Smb.Level.Surface.LateLoadItem
import Smb.Level.Surface.LateTurnsRun
import Smb.Level.Play.EndingLoader

/-! # From the last turn to the end of the frame, with the loader's joint -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem families_append {A : Area} {h : String} {x : VS} {pc e : UInt16} {s : UInt8} {F G : List Family} (hF : A.familiesOk h x pc e s F = true)
    (hG : A.familiesOk h x pc e s G = true) : A.familiesOk h x pc e s (F ++ G) = true := by
  simp only [Area.familiesOk, Bool.and_eq_true, List.all_append] at hF hG ⊢
  exact ⟨hF.1, hF.2, hG.2⟩

def lateFams : List Family :=
  [⟨lateWrites ++ slotCellsOf 5, [poleEmpty]⟩] ++ ([⟨lateWrites ++ slotCellsOf 5, [poleItem]⟩] ++ ([⟨lateWrites, restCases⟩] ++ allSlots.map starFam))
theorem lateFams_ok : late.familiesOk lateLoad .top 0xAF8F 0xAF92 0xF9 lateFams = true :=
  families_append load_empty (families_append load_item (families_append load_rest load_star))

theorem late_on : (allSlots.all fun j => j.val == 5 || (gAt late.G (onOf j)).sub (.set [0, 1])) = true := by native_decide
theorem late_on_one {r : Ram} (m : late.Mem r) {j k : Slot} (h : j < k) (h0 : r (onOf j) ≠ 0) : r (onOf j) = 1 := by
  have := List.all_eq_true.1 late_on j (List.mem_finRange j)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  have := VS.sub_sound (this.resolve_left (by have : j.val < k.val := h; have := k.isLt; omega)) (m.glob (onOf j))
  simpa [VS.mem, h0] using this

/-- The loader, where the sixth slot is empty or has one of its three things. -/
def lateLoadJ : Joint late :=
  stretchJoint late lateFams_ok (loadWrites ++ slotWrites) none2 [none2, next6] (by native_decide) (by decide)
    (fun r => Has (offC 5) r ∨ Has itemK r) fun r m n h => by
      have h2 : Has none2 r := h
      by_cases a : r 0x72F = 0x60
      · by_cases b : r 0x732 = 2
        · by_cases c : r 0x71F = 0
          · obtain ⟨k, hj, hk⟩ := first_free fun j => r (onOf j)
            refine ⟨starFam k, by simp [lateFams, allSlots], _, List.mem_singleton.2 rfl, fun d hd => ?_⟩
            have hd := mem_sorted hd
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filter,
              decide_eq_true_eq] at hd
            rcases hd with ((⟨j, ⟨_, hlt⟩, rfl⟩ | hd) | hd) | rfl | rfl | rfl
            · simp [VS.mem, late_on_one m hlt (hj j hlt)]
            · split at hd
              · cases hd
              · rename_i h5
                rw [List.mem_singleton.1 hd]; simpa [VS.mem] using hk.resolve_left h5
            · exact h2 d hd
            · simp [VS.mem, c]
            · simp [VS.mem, a]
            · simp [VS.mem, b]
          · refine ⟨⟨lateWrites, restCases⟩, by simp [lateFams], _, List.mem_cons_of_mem _ List.mem_cons_self, fun d hd => ?_⟩
            rcases List.mem_append.1 hd with hd | hd
            · exact h2 d hd
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl
              · exact notIn_mem.2 (by simpa using c)
              · simp [VS.mem, a]
              · simp [VS.mem, b]
        · refine ⟨⟨lateWrites, restCases⟩, by simp [lateFams], _, List.mem_cons_self, fun d hd => ?_⟩
          rcases List.mem_append.1 hd with hd | hd
          · exact h2 d hd
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · simp [VS.mem, a]
            · exact notIn_mem.2 (by simpa using b)
      · have ha : (notIn [0x60]).mem (r 0x72F) = true := notIn_mem.2 (by simpa using a)
        have last : Has [(0x72F, notIn [0x60])] r := fun d hd => by rw [List.mem_singleton.1 hd]; exact ha
        rcases n with n | n
        · exact ⟨⟨lateWrites ++ slotCellsOf 5, [poleEmpty]⟩, by simp [lateFams], _, List.mem_singleton.2 rfl, ((h2.app n).app last).sort⟩
        · exact ⟨⟨lateWrites ++ slotCellsOf 5, [poleItem]⟩, by simp [lateFams], _, List.mem_singleton.2 rfl, ((h2.app n).app last).sort⟩

/-! ## What the loader does to the slots -/

/-- The slots' cells that a family leaves alone. -/
theorem clear_of {l : List UInt16} {w : List (UInt16 × UInt16)} {r r' : Ram} (s : ∀ a, a < 0x800 → inRanges w a = false → r' a = r a)
    (h : l.all (fun a => decide (a < 0x800) && !inRanges w a) = true) : ∀ a ∈ l, r' a = r a := fun a ha => by
  have := List.all_eq_true.1 h a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact s a this.1 this.2

theorem loaded_zero {r r' : Ram} (d : Did lateFams r r') : (∀ a ∈ wholeOf 0, r' a = r a) ∨ (r 0x0F = 0 ∧ Has (flagC 0) r') := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  simp only [lateFams, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hF
  rcases hF with rfl | rfl | rfl | ⟨k, _, rfl⟩
  · exact .inl (clear_of same (by native_decide))
  · exact .inl (clear_of same (by native_decide))
  · exact .inl (clear_of same (by native_decide))
  · obtain rfl := List.mem_singleton.1 hq
    by_cases e : (0 : Foe) = k
    · subst e
      have p : Has [(0x0F, .set [0])] r := by
        intro d hd
        obtain ⟨e, he, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 (by native_decide : ([(0x0F, .set [0])] : Cells).all (fun d =>
          (((starFam 0).cases.head (by simp [starFam])).pre).any fun e => e.1 == d.1 && e.2.sub d.2) = true) d hd)
        simp only [Bool.and_eq_true, beq_iff_eq] at k
        rw [← k.1]; exact VS.sub_sound k.2 (pre e he)
      have new : Has (starNew 0) r' := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Has.right post
      refine .inr ⟨by simpa [VS.mem] using p _ List.mem_cons_self, fun d hd => ?_⟩
      simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact new (onOf 0, .set [1]) (by simp [starNew])
      · exact new (idOf 0, .set [0x31]) (by simp [starNew])
    · refine .inl (clear_of same ?_)
      have := List.all_eq_true.1 (by native_decide : allSlots.all (fun k => (0 : Foe) == k ||
          (wholeOf 0).all fun a => decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true) k (List.mem_finRange k)
      have f : (starFam k).writes = lateWrites ++ slotCellsOf k := rfl
      rw [f]; simpa [e] using this

theorem Herd.loaded {n0 n1 : Nat} {r r' : Ram} (H : Herd n0 n1 r) (d : Did lateFams r r') : Herd n0 n1 r' := by
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := d
  have five (s : ∀ a, a < 0x800 → inRanges (lateWrites ++ slotCellsOf 5) a = false → r' a = r a) (h : Has (offC 5) r' ∨ Has itemK r') : Herd n0 n1 r' := by
    refine ⟨H.zero.same (clear_of s (by native_decide)), H.one.same (clear_of s (by native_decide)), fun k hk => ?_, h⟩
    have e := clear_of (l := lookOf k) s (List.all_eq_true.1 (by native_decide : ([2, 3, 4] : List Foe).all (fun k => (lookOf k).all fun a =>
      decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf 5) a) = true) k hk)
    exact (H.rest k hk).imp (fun h => h.same fun d hd => e _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
      (fun h => h.same fun d hd => e _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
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
    have oth (j : Foe) (e : j ≠ k) : ∀ a ∈ wholeOf j, r' a = r a :=
      clear_of same (by
        have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : allSlots.all (fun k => allSlots.all fun j => j == k ||
          (wholeOf j).all fun a => decide (a < 0x800) && !inRanges (lateWrites ++ slotCellsOf k) a) = true) k (List.mem_finRange k)) j (List.mem_finRange j)
        have f : (starFam k).writes = lateWrites ++ slotCellsOf k := rfl
        rw [f]; simpa [e] using this)
    refine ⟨?_, ?_, fun j hj => ?_, ?_⟩
    · by_cases e : (0 : Foe) = k
      · subst e; exact .flag flag
      · exact H.zero.same (oth 0 e)
    · by_cases e : (1 : Foe) = k
      · subst e; exact .flag flag
      · exact H.one.same (oth 1 e)
    · by_cases e : j = k
      · subst e; exact .inr flag
      · exact (H.rest j hj).imp (fun h => h.same fun d hd => oth j e _ (by rw [List.mem_singleton.1 hd]; simp [wholeOf]))
          (fun h => h.same fun d hd => oth j e _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [wholeOf]))
    · by_cases e : (5 : Foe) = k
      · subst e
        have k1 : r' 0x1B = 0x31 := by
          have : (VS.set [0x31]).mem (r' 0x1B) = true := flag (Foe.kind 5, .set [0x31]) (List.mem_cons_of_mem _ List.mem_cons_self)
          simpa only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] using this
        exact .inr fun d hd => by rw [List.mem_singleton.1 hd]; show (VS.set [0x2E, 0x30, 0x31]).mem (r' 0x1B) = true; rw [k1]; rfl
      · exact H.six.imp (fun h => h.same fun d hd => oth 5 e _ (by rw [List.mem_singleton.1 hd]; decide))
          (fun h => h.same fun d hd => oth 5 e _ (by rw [List.mem_singleton.1 hd]; decide))

/-! ## The way to the end

A hammer clears bit 3 of the state of the enemy that threw it (`$BAFC`), and the check does not know that there is none. In the slot's class the
state stays in its set, so the way is checked for each class of slot 0. -/

inductive Cl | still | dead | live
  deriving DecidableEq

def Cl.state : Cl → VS
  | .still => .top
  | .dead => .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]
  | .live => .set [0, 1, 2, 3, 4]
def Cl.pre : Cl → Cells
  | .still => []
  | c => [(0x1E, c.state)]
def Cl.Holds (c : Cl) (r : Ram) : Prop := match c with
  | .still => Has (offC 0) r ∨ Has (flagC 0) r
  | .dead => Has (deadC 0) r
  | .live => Has (liveC 0) r

def tailKept (c : Cl) : Follow := { held := allKept.held.filter (· != 0x1E), loose := [(0x1E, c.state)] }
def lateEnd (c : Cl) : List (Station late) := [(.opt, lateLoadJ, tailKept c)]
set_option maxRecDepth 100000 in
/-- From the last turn to the end of the frame. -/
theorem tail_still : late.tripOk (tailHints ++ slide ++ "\ntrack 1e\n") none none (tailKept .still) (cuts2 (lateEnd .still)) [turnBox 0xAF08 0xF9 5 (Cl.pre .still)] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem tail_dead : late.tripOk (tailHints ++ slide ++ "\ntrack 1e\n") none none (tailKept .dead) (cuts2 (lateEnd .dead)) [turnBox 0xAF08 0xF9 5 (Cl.pre .dead)] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem tail_live : late.tripOk (tailHints ++ slide ++ "\ntrack 1e\n") none none (tailKept .live) (cuts2 (lateEnd .live)) [turnBox 0xAF08 0xF9 5 (Cl.pre .live)] [] = true := by native_decide
theorem tail_ok : ∀ c : Cl, late.tripOk (tailHints ++ slide ++ "\ntrack 1e\n") none none (tailKept c) (cuts2 (lateEnd c)) [turnBox 0xAF08 0xF9 5 c.pre] [] = true
  | .still => tail_still | .dead => tail_dead | .live => tail_live

/-- What holds on the way: the slots, and slot 0's class. -/
def Tailed (c : Cl) (n0 n1 : Nat) (r : Ram) : Prop := Herd n0 n1 r ∧ c.Holds r

theorem Herd.tailed {n0 n1 : Nat} {r : Ram} (H : Herd n0 n1 r) : ∃ c : Cl, Tailed c n0 n1 r := by
  cases h : H.zero with
  | off w => exact ⟨.still, H, .inl w⟩
  | flag w => exact ⟨.still, H, .inr w⟩
  | dead w => exact ⟨.dead, H, w⟩
  | live w _ => exact ⟨.live, H, w⟩

theorem Tailed.still {c : Cl} {n0 n1 : Nat} {r r' : Ram} (t : Tailed c n0 n1 r) (s : (tailKept c).Still r r') : Tailed c n0 n1 r' := by
  have held {l : List UInt16} (h : l.all (fun a => allKept.held.contains a && a != 0x1E) = true) : ∀ a ∈ l, r' a = r a := fun a ha => by
    have := List.all_eq_true.1 h a ha
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
    exact s.1 a (List.mem_filter.2 ⟨this.1, this.2⟩)
  obtain ⟨H, k⟩ := t
  have look := held (l := lookOf 0) (by native_decide)
  have place := held (l := placeOf 0) (by native_decide)
  have speed : r' 0x58 = r 0x58 := held (l := [0x58]) (by native_decide) _ List.mem_cons_self
  have st := s.2 (0x1E, c.state) (List.mem_cons_self)
  have k' : c.Holds r' := by
    cases c with
    | still =>
      exact k.imp (fun h => h.same fun d hd => look _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
        (fun h => h.same fun d hd => look _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
    | dead =>
      intro d hd
      have old := k d hd
      simp only [deadC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · rw [look _ (by simp [lookOf])]; exact old
      · rw [look _ (by simp [lookOf])]; exact old
      · rcases st with st | st
        · have st : r' (Foe.state 0) = r (Foe.state 0) := st
          rw [st]; exact old
        · exact st
    | live =>
      intro d hd
      have old := k d hd
      simp only [liveC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [look _ (by simp [lookOf])]; exact old
      · rw [look _ (by simp [lookOf])]; exact old
      · rcases st with st | st
        · have st : r' (Foe.state 0) = r (Foe.state 0) := st
          rw [st]; exact old
        · exact st
      · have speed : r' (Foe.speed 0) = r (Foe.speed 0) := speed
        rw [speed]; exact old
  refine ⟨H.looks (held (by native_decide)) ?_ (H.one.same (held (by native_decide))), k'⟩
  cases c with
  | still => exact k'.elim .off .flag
  | dead => exact .dead k'
  | live => exact H.zero.of place (.inr (.inr (.inr ⟨k', k⟩)))

theorem Tailed.loaded {c : Cl} {n0 n1 : Nat} {r r' : Ram} (t : Tailed c n0 n1 r) (d : Did lateFams r r') : Tailed c n0 n1 r' := by
  refine ⟨t.1.loaded d, ?_⟩
  have k := t.2
  rcases loaded_zero d with e | ⟨z, f⟩
  · have sub {l : Cells} (hl : ∀ d ∈ l, d.1 ∈ wholeOf 0) (h : Has l r) : Has l r' := h.same fun d hd => e _ (hl d hd)
    cases c with
    | still => exact k.imp (sub (by simp [offC, wholeOf])) (sub (by simp [flagC, wholeOf]))
    | dead => exact sub (by simp [deadC, wholeOf]) k
    | live => exact sub (by simp [liveC, wholeOf]) k
  · have no (h : (VS.set [1]).mem (r 0x0F) = true) : False := by rw [z] at h; cases h
    cases c with
    | still => exact .inr f
    | dead => exact (no (k (Foe.on 0, .set [1]) List.mem_cons_self)).elim
    | live => exact (no (k (Foe.on 0, .set [1]) List.mem_cons_self)).elim

theorem Tailed.pre {c : Cl} {n0 n1 : Nat} {r : Ram} (t : Tailed c n0 n1 r) : Has c.pre r := by
  cases c with
  | still => exact fun _ h => absurd h List.not_mem_nil
  | dead => exact fun d hd => by rw [List.mem_singleton.1 hd]; exact t.2 (Foe.state 0, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | live => exact fun d hd => by rw [List.mem_singleton.1 hd]; exact t.2 (Foe.state 0, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

#print axioms lateLoadJ
#print axioms tail_ok
#print axioms Herd.loaded
#print axioms Tailed.still
#print axioms Tailed.loaded
end Smb.Level.Surface
