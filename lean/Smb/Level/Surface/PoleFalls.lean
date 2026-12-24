import Smb.Level.Surface.PoleSteps

/-!
# He does not fall past a row

Rows are 16 pixels high, and coming down on something solid he lands if his height is at most 4 pixels into its row. `Fair` is a set of heights and vertical
speeds in which no movement goes from one row to 5 pixels or more into the next (`Fair.short`). It is closed under everything that happens to them in play: his
routine (`Fair.ways`), the end of a rise at a ceiling or a block (`Fair.bump`, `Fair.block`, `Fair.brick`), a landing (`Fair.lands`), a jump (`leap_fair`), and a
stomp (`Fair.stomps`), which the ROM does only with `$9F` from 1 to `$7F` (`ChkForPlayerInjury`: `bmi`, `bne EnemyStomped`; the stomp timer allows it at any speed, but it is only set in the frame of another stomp).

For fall forces up to `$80` the speed stays below `$480`; for `$90`, the fast jump, the states modulo a row are the 602,632 of `fastJumps`, from the jump and from
standing with any fraction of a pixel. A stomp with `$9F` = 0 would be the one exception: then `$508` at `$xFF8` can be reached.
-/
namespace Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

/-- The height modulo a row. -/
def inRow (a : AirS) : AirS := { a with p := a.p &&& 0xFFF }
/-- His rise ends at a ceiling: `$9F` = 1. -/
def bumped (a : AirS) : AirS := { a with w := 0x100 ||| (a.w &&& 0xFF) }
/-- He lands: `$CE` goes down to its row, the speed to 0. -/
def landed (a : AirS) : AirS := { a with p := a.p &&& 0xF0FF, w := 0 }

/-- He hits a block from below (`PlayerHeadCollision`): `$9F` = 0. -/
def blocked (a : AirS) : AirS := { a with w := a.w &&& 0xFF }
/-- He breaks a brick: `$9F` = `$FE`. -/
def broke (a : AirS) : AirS := { a with w := 0xFE00 ||| (a.w &&& 0xFF) }
/-- He stomps an enemy: `$9F` = `$FC`. -/
def stomped (a : AirS) : AirS := { a with w := 0xFC00 ||| (a.w &&& 0xFF) }

def fastNext (a : AirS) : List AirS :=
  (airWays a).map inRow ++ inRow (landed a) :: (if a.w < 0x8000 then (if 0x100 ≤ a.w then [stomped a] else []) else [bumped a, blocked a, broke a])
def growFast : Nat → List AirS → Std.HashSet AirS → Std.HashSet AirS
  | 0, _, h => h
  | n + 1, l, h =>
    if l.isEmpty then h else
    let (next, h) := l.foldl (init := ([], h)) fun a s => (fastNext s).foldl (init := a) fun (l, h) t => if h.contains t then (l, h) else (t :: l, h.insert t)
    growFast n next h
/-- The fast jump, from its first movement. -/
def fast0 : AirS := inRow (airMove (leap 0 25) false)
/-- Standing, with the fall force of the fast jump. -/
def still0 (g : UInt8) (n : Nat) : AirS := ⟨n.toUInt16, 0, g, 0x90⟩
/-- The jump before that movement: while his size changes it can start in one frame, and the movement comes in a later one. -/
def leap0 : AirS := inRow (leap 0 25)
def fastSeeds : List AirS := fast0 :: leap0 :: ((List.range 256).map (still0 0x28) ++ (List.range 256).map (still0 0x90))
def fastJumps : Std.HashSet AirS := growFast 4000 fastSeeds (Std.HashSet.ofList fastSeeds)

def fastOk : Bool := fastSeeds.all fastJumps.contains &&
  fastJumps.toList.all fun a => a.d == 0x90 && (0x8000 ≤ a.w || a.p + a.w < 0x1500) && (fastNext a).all fastJumps.contains
theorem fast_ok : fastOk = true := by native_decide

inductive Fair (a : AirS) : Prop
  | slow : a.d ≤ 0x80 → a.g ≤ 0x80 → (0x8000 ≤ a.w ∨ a.w < 0x480) → Fair a
  | fast : fastJumps.contains (inRow a) = true → Fair a

theorem fast_facts {a : AirS} (h : fastJumps.contains a = true) :
    a.d = 0x90 ∧ (0x8000 ≤ a.w ∨ a.p + a.w < 0x1500) ∧ ∀ b ∈ fastNext a, fastJumps.contains b = true := by
  have k := fast_ok
  unfold fastOk at k
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 k).2 a (Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 h))
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩
theorem fast_seed {a : AirS} (h : a ∈ fastSeeds) : fastJumps.contains a = true :=
  List.all_eq_true.1 (Bool.and_eq_true_iff.1 fast_ok).1 a h

theorem row_move (a : AirS) (f : Bool) : inRow (airMove a f) = inRow (airMove (inRow a) f) := by
  have (p w : UInt16) : (p + w) &&& 0xFFF = ((p &&& 0xFFF) + w) &&& 0xFFF := by bv_decide
  unfold inRow airMove
  simp only [AirS.mk.injEq, and_true]
  exact this _ _

theorem row_ways {a b : AirS} (h : b ∈ airWays a) : inRow b ∈ fastNext (inRow a) := by
  unfold airWays at h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
  rw [row_move]
  exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨f, hf, rfl⟩, rfl⟩)

theorem slow_vel (w : UInt16) (g : UInt8) (h : g ≤ 0x80) (k : 0x8000 ≤ w ∨ w < 0x480) :
    0x8000 ≤ Smb.Routine.gravityVel 0 g 0 4 w ∨ Smb.Routine.gravityVel 0 g 0 4 w < 0x480 := by
  unfold Smb.Routine.gravityVel; bv_decide

/-- **His routine** keeps `Fair`. -/
theorem Fair.ways {a b : AirS} (f : Fair a) (h : b ∈ airWays a) : Fair b := by
  cases f with
  | fast k => exact .fast ((fast_facts k).2.2 _ (row_ways h))
  | slow d g w =>
    unfold airWays at h
    obtain ⟨f, _, rfl⟩ := List.mem_map.1 h
    have : (if f then a.d else a.g) ≤ 0x80 := by cases f <;> assumption
    exact .slow d this (slow_vel _ _ this w)

theorem small_w (w : UInt16) : 0x100 ||| (w &&& 0xFF) < 0x480 ∧ w &&& 0xFF < 0x480 ∧ 0x8000 ≤ 0xFE00 ||| (w &&& 0xFF) ∧ 0x8000 ≤ 0xFC00 ||| (w &&& 0xFF) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide
theorem u16_up {w : UInt16} (h : 0x8000 ≤ w) : ¬ w < 0x8000 := by bv_decide

theorem rises_next {a b : AirS} (up : 0x8000 ≤ a.w) (h : b = bumped a ∨ b = blocked a ∨ b = broke a) : b ∈ fastNext a := by
  refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
  rw [ite_eq_right (u16_up up)]; simpa using h

theorem Fair.bump {a : AirS} (f : Fair a) (up : 0x8000 ≤ a.w) : Fair (bumped a) := by
  cases f with
  | slow d g w => exact .slow d g (.inr (small_w _).1)
  | fast k => exact .fast ((fast_facts k).2.2 (inRow (bumped a)) (rises_next (a := inRow a) up (.inl rfl)))

theorem Fair.block {a : AirS} (f : Fair a) (up : 0x8000 ≤ a.w) : Fair (blocked a) := by
  cases f with
  | slow d g w => exact .slow d g (.inr (small_w _).2.1)
  | fast k => exact .fast ((fast_facts k).2.2 (inRow (blocked a)) (rises_next (a := inRow a) up (.inr (.inl rfl))))

theorem Fair.brick {a : AirS} (f : Fair a) (up : 0x8000 ≤ a.w) : Fair (broke a) := by
  cases f with
  | slow d g w => exact .slow d g (.inl (small_w _).2.2.1)
  | fast k => exact .fast ((fast_facts k).2.2 (inRow (broke a)) (rises_next (a := inRow a) up (.inr (.inr rfl))))

/-- **A stomp** keeps `Fair`. -/
theorem Fair.stomps {a : AirS} (f : Fair a) (dn : a.w < 0x8000) (one : 0x100 ≤ a.w) : Fair (stomped a) := by
  cases f with
  | slow d g w => exact .slow d g (.inl (small_w _).2.2.2)
  | fast k =>
    refine .fast ((fast_facts k).2.2 (inRow (stomped a)) (List.mem_append_right _ (List.mem_cons_of_mem _ ?_)))
    have dn : (inRow a).w < 0x8000 := dn
    have one : 0x100 ≤ (inRow a).w := one
    rw [ite_eq_left dn, ite_eq_left one]; exact List.mem_singleton.2 rfl

theorem row_landed (a : AirS) : inRow (landed (inRow a)) = inRow (landed a) := by
  have (p : UInt16) : ((p &&& 0xFFF) &&& 0xF0FF) &&& 0xFFF = (p &&& 0xF0FF) &&& 0xFFF := by bv_decide
  unfold inRow landed
  simp only [AirS.mk.injEq, and_true]
  exact this _

theorem Fair.lands {a : AirS} (f : Fair a) : Fair (landed a) := by
  cases f with
  | slow d g w => exact .slow d g (.inr (by show (0 : UInt16) < 0x480; decide))
  | fast k => exact .fast ((fast_facts k).2.2 _ (List.mem_append_right _ (by rw [row_landed]; exact List.mem_cons_self)))

theorem leap_fair_nat : ∀ n : Nat, n < 256 → (if 25 ≤ n.toUInt8 then inRow (airMove (leap 0 n.toUInt8) false) = fast0 else
    ((airMove (leap 0 n.toUInt8) false).d ≤ 0x80 ∧ (airMove (leap 0 n.toUInt8) false).g ≤ 0x80 ∧ 0x8000 ≤ (airMove (leap 0 n.toUInt8) false).w)) := by native_decide

theorem row_page (h : UInt16) (k : h &&& 0xF00 = 0) (w : UInt16) : (h &&& 0xFF00) + w &&& 0xFFF = ((0 &&& 0xFF00) + w) &&& 0xFFF := by bv_decide

/-- **A jump** starts `Fair`. -/
theorem leap_fair {h : UInt16} (k : h &&& 0xF00 = 0) (xa : UInt8) : Fair (airMove (leap h xa) false) := by
  have := leap_fair_nat xa.toNat xa.toNat_lt
  rw [show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat] at this
  split at this
  · refine .fast ?_
    have e : inRow (airMove (leap h xa) false) = inRow (airMove (leap 0 xa) false) := by
      unfold inRow airMove leap
      simp only [AirS.mk.injEq, and_true]
      exact row_page h k _
    rw [e, this]
    exact fast_seed List.mem_cons_self
  · exact .slow this.1 this.2.1 (.inl this.2.2)

theorem leap_wait_nat : ∀ n : Nat, n < 256 → (if 25 ≤ n.toUInt8 then inRow (leap 0 n.toUInt8) = leap0 else
    ((leap 0 n.toUInt8).d ≤ 0x80 ∧ (leap 0 n.toUInt8).g ≤ 0x80 ∧ 0x8000 ≤ (leap 0 n.toUInt8).w)) := by native_decide
theorem row_base (h : UInt16) (k : h &&& 0xF00 = 0) : (h &&& 0xFF00) &&& 0xFFF = (0 &&& 0xFF00) &&& 0xFFF := by bv_decide

/-- A jump that has not moved him yet is `Fair` too. -/
theorem leap_waits {h : UInt16} (k : h &&& 0xF00 = 0) (xa : UInt8) : Fair (leap h xa) := by
  have := leap_wait_nat xa.toNat xa.toNat_lt
  rw [show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat] at this
  split at this
  · refine .fast ?_
    have e : inRow (leap h xa) = inRow (leap 0 xa) := by
      unfold inRow leap
      simp only [AirS.mk.injEq, and_true]
      exact row_base h k
    rw [e, this]
    exact fast_seed (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact .slow this.1 this.2.1 (.inl this.2.2)

theorem short_slow (p w : UInt16) (h : w < 0x480) : (p &&& 0xFFF) + w < 0x1500 := by bv_decide

/-- **No movement down passes the first 5 pixels of a row.** -/
theorem Fair.short {a : AirS} (f : Fair a) (dn : a.w < 0x8000) : (a.p &&& 0xFFF) + a.w < 0x1500 := by
  have no : ¬ 0x8000 ≤ a.w := by revert dn; generalize a.w = v; bv_decide
  cases f with
  | slow d g w => exact short_slow _ _ (w.resolve_left no)
  | fast k => exact (fast_facts k).2.1.resolve_left no

/-- Standing on a row, with the gravities of any jump, is `Fair`. -/
theorem stands_fair {a : AirS} (w : a.w = 0) (row : a.p &&& 0xF00 = 0) (d : a.d ≤ 0x80 ∧ a.g ≤ 0x80 ∨ a.d = 0x90 ∧ (a.g = 0x28 ∨ a.g = 0x90)) : Fair a := by
  rcases d with d | ⟨d, g⟩
  · exact .slow d.1 d.2 (.inr (by rw [w]; decide))
  · refine .fast (fast_seed (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.2 ?_))))
    have n : (a.p &&& 0xFFF).toNat < 256 := by
      have : a.p &&& 0xFFF < 0x100 := by revert row; generalize a.p = p; intro row; bv_decide
      exact UInt16.lt_iff_toNat_lt.1 this
    have e (g : UInt8) (hg : a.g = g) : inRow a = still0 g (a.p &&& 0xFFF).toNat := by
      unfold inRow still0
      rw [show (a.p &&& 0xFFF).toNat.toUInt16 = a.p &&& 0xFFF from UInt16.ofNat_toNat, ← w, ← hg, ← d]
    rcases g with g | g
    · exact .inl (List.mem_map.2 ⟨_, List.mem_range.2 n, (e _ g).symm⟩)
    · exact .inr (List.mem_map.2 ⟨_, List.mem_range.2 n, (e _ g).symm⟩)

#print axioms Fair.stomps
#print axioms stands_fair

end Smb.Level.Surface
