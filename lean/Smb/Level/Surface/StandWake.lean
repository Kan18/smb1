import Smb.Level.Surface.FootRun
import Smb.Level.Surface.HitPath
import Smb.Level.Surface.RoverStep
import Smb.Level.Surface.UnitTrailTick
import Smb.Level.Play.StandCuts

/-!
# The frame in which an interruption ends

`Waking r`: he grows (`$0E` = 9) and `$747` is `$C5`, or he has a flower (`$C`) and `$747` is `$C1`. `DonePlayerTask` then gives control back (`$0E` = 8, `$747` = 0) before the enemies have their turn, so in
the rest of the frame they can touch him as in normal control.

* `to_foes`: up to the enemies (`$AEF6`) every cell of `allT` stays but `$0E`, `$747` and the frame counter; or the frame is paused, and nothing changes.
* `wake_tick`: one tick from there. The enemies hurt him (`Out`), or he is in normal control with place, height, speeds and state as they were (`Alike`), and so with `Rove`. His box has to be right of the goombas
  (`Beyond`), and `Herd n n` is asked for as in `rover_tick`. Any size; of `$754` and `$756` nothing is said here, for the enemies' half (`half_full`) says nothing of them.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play

theorem wake_tock : late.puts tockCells = true := by native_decide
/-- What stays up to the enemies. -/
def wakeL : List UInt16 := allT.filter fun a => a != 0x0E && a != 0x747 && a != 0x09
def wakeM : Follow := { held := 0x09 :: wakeL }
def wakeJs : List (Station late) := [(.must, pauseJoint late late_limits, headT), (.gate, tickJoint late late_limits wake_tock, wakeM)]
def stWake (e a : UInt8) : Cells := [(0x0E, .set [e]), (0x747, .set [a])]
def awakeC : Cells := bodyC ++ [(0x0E, .set [8]), (0x747, .set [0])]
def awakeBox : Box := { extEntry 0xAEF6 0xF9 with x := .top, cells := sorted awakeC }
def wakeOk (e a : UInt8) : Bool := late.tripOk steerR (some (0xAEF6, [awakeBox])) none headT (cuts2 wakeJs) [gateBox (stWake e a)] []

set_option maxRecDepth 100000 in
theorem wake_grown : wakeOk 9 0xC5 = true := by native_decide
set_option maxRecDepth 100000 in
theorem wake_flower : wakeOk 0xC 0xC1 = true := by native_decide

/-- The interruption ends in the next frame. -/
def Waking (r : Ram) : Prop := (r 0x0E = 9 ∧ r 0x747 = 0xC5) ∨ (r 0x0E = 0xC ∧ r 0x747 = 0xC1)

/-- At the enemies, in control again. -/
structure Awake (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  does : c.p.ram 0x0E = 8
  free : c.p.ram 0x747 = 0
  turn : c.p.ram 0x09 = r 0x09 + 1
  saved : ∀ a ∈ saved, c.p.ram a = r a
  same : ∀ a ∈ wakeL, c.p.ram a = r a

private theorem awake_plain : plain awakeC = true := by native_decide
private theorem wake_in : ∀ a ∈ wakeL, a ∈ allT ∧ a ≠ 0x747 ∧ a ≠ 0x09 := by
  intro a ha
  obtain ⟨h, k⟩ := List.mem_filter.1 ha
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at k
  exact ⟨h, k.1.2, k.2⟩

section
attribute [local irreducible] late cells all ticks

/-- **From the start of the frame to the enemies**, or a paused frame. -/
theorem to_foes {e a : UInt8} (ok : wakeOk e a = true) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (e0 : c.p.ram 0x0E = e) (e7 : c.p.ram 0x747 = a) :
    Thru late.spec [] c fun c' => late.Ran (fun r r' => ∀ i ∈ allT, r' i = r i) c.p.ram c' ∨ Awake c.p.ram c' := by
  refine (late.start time_start h hf h2 m).bind fun c1 R => ?_
  have f1 : late.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ time_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e' box same t =>
    obtain rfl := Option.some.inj e'
    obtain ⟨y, hy, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    have w2 : ∀ i ∈ allT, c2.p.ram i = c.p.ram i := fun i hi => (t.2.1 i hi).trans (R.same i (List.mem_append_right _ hi))
    have s2 : ∀ i ∈ saved, c2.p.ram i = c.p.ram i := fun i hi => (same i hi).trans (R.same i (List.mem_append_left _ hi))
    have f3 : late.Fit (gateBox (stWake e a)) c2 := by
      refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
      · simp only [stWake, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · show (VS.set [e]).mem (c2.p.ram 0x0E) = true
          rw [w2 _ (by native_decide), e0]; simp [VS.mem]
        · show (VS.set [a]).mem (c2.p.ram 0x747) = true
          rw [w2 _ (by native_decide), e7]; simp [VS.mem]
    refine (Thru.drop (Area.trip late_limits (Area.routine late_loader) wakeJs _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f3
      (Needs2.trivial (fun j hj r => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact True.intro
        · rw [List.mem_singleton.1 hj]; exact True.intro) _))).mono fun c' T => ?_
    cases T with
    | done a b m e s t =>
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      rcases Trip.gate t with t | ⟨_, _, _, _, t⟩
      · exact .inl ⟨a, b, m, e, fun i hi => (s i hi).trans (s2 i hi), fun i hi => ((h1.trans t).1 i hi).trans (w2 i hi)⟩
      · cases t.1
    | fit l e' box s t =>
      obtain rfl := Option.some.inj e'
      obtain ⟨b, hb, f'⟩ := box
      obtain rfl := List.mem_singleton.1 hb
      obtain ⟨h, k⟩ := Here.of_fit (x := .top) f'
      have k : Has awakeC c'.p.ram := k.unsort awake_plain
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      obtain ⟨p, q, h3, d, t⟩ := Trip.goes t
      have d : Tocked p q := d
      have st : ∀ i ∈ allT, p i = c.p.ram i := fun i hi => ((h1.trans h3).1 i hi).trans (w2 i hi)
      refine .inr ⟨h, k.left, by simpa [VS.mem] using k.right (0x0E, .set [8]) (by simp), by simpa [VS.mem] using k.right (0x747, .set [0]) (by simp), ?_,
        fun i hi => (s i hi).trans (s2 i hi), fun i hi => ?_⟩
      · rw [t.2.1 0x09 List.mem_cons_self, d.2.2.1, st _ allT_nine]
      · obtain ⟨m, n7, n9⟩ := wake_in i hi
        rw [t.2.1 i (List.mem_cons_of_mem _ hi), d.2.2.2 i n7 n9, st i m]
end

/-- His box is the one made for a place `m`, and he is right of the goombas. -/
def Beyond (r : Ram) : Prop := ∃ m, Stands r m ∧ 3006 ≤ (Smb.Routine.EnemyBox.at16 (r 0x6D) (r 0x86)).toNat

def boxCells : List UInt16 := [0x4AC, 0x4AE, 0x71A, 0x71B, 0x71C, 0x71D, 0x6D, 0x86]
theorem Beyond.same {r r' : Ram} (h : Beyond r) (e : ∀ i ∈ boxCells, r' i = r i) : Beyond r' := by
  obtain ⟨m, ⟨b, sn, w, ri, lv⟩, f⟩ := h
  have ed : edge16 r' = edge16 r := by simp only [edge16]; rw [e 0x71A (by decide), e 0x71C (by decide)]
  refine ⟨m, ⟨?_, by rw [ed]; exact sn, ?_, ?_, lv⟩, ?_⟩
  · unfold HisBox at b ⊢
    rw [ed, e 0x4AC (by decide), e 0x4AE (by decide)]; exact b
  · rw [e 0x6D (by decide), e 0x86 (by decide)]; exact w
  · rw [ed, e 0x71B (by decide), e 0x71D (by decide)]; exact ri
  · rw [e 0x6D (by decide), e 0x86 (by decide)]; exact f

/-- **What the frame does.** -/
inductive Woke (n : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ i ∈ allT, r' i = r i)
  | hurt (herd : Herd (n + 1) (n + 1) r') (turn : r' 0x09 = r 0x09 + 1) (out : Hits.Out r')
  | goes (herd : Herd (n + 1) (n + 1) r') (turn : r' 0x09 = r 0x09 + 1) (does : r' 0x0E = 8) (free : r' 0x747 = 0) (alike : Alike r r') (stomp : r' 0x791 = r 0x791)

private theorem path_wake : ∀ i ∈ 0xB5 :: Soon.pathCells, i ∈ wakeL := by native_decide
private theorem box_wake : ∀ i ∈ boxCells, i ∈ wakeL := by native_decide
private theorem foe_wake : ∀ i ∈ allKept.held, i ∈ wakeL := by native_decide
private theorem path_full : ∀ i ∈ 0xB5 :: Soon.pathCells, i ∈ Hits.full := by native_decide

/-- **The end of the interruption.** -/
theorem wake_tick {n : Nat} (hn : n ≤ 401) {c : Plan.Core} (E : Entry late.Between c) (w : Waking c.p.ram) (H : Herd n n c.p.ram) (b : Beyond c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => late.Between r ∧ Woke n c.p.ram r) c' := by
  refine late_tick (R := Woke n) E fun d h hf e => ?_
  rw [← e] at w H b
  have start : Thru late.spec [] d fun c' => late.Ran (fun r r' => ∀ i ∈ allT, r' i = r i) d.p.ram c' ∨ Awake d.p.ram c' := by
    have two : d.p.ram 0x340 = 0 ∨ d.p.ram 0x773 = 6 := by rw [e]; exact E.ram.two
    have m : late.Mem d.p.ram := by rw [e]; exact E.ram.mem
    rcases w with ⟨a, z⟩ | ⟨a, z⟩
    · exact to_foes wake_grown h hf two m a z
    · exact to_foes wake_flower h hf two m a z
  refine start.bind fun c1 k => ?_
  rcases k with R | A
  · exact Thru.here R.here.bad (R.mem.quiet late_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, .paused R.rel⟩
  obtain ⟨m, st, far⟩ := b.same fun i hi => A.same i (box_wake i hi)
  refine (Thru.drop (Thru.both (Hits.half_full hn hn A.here A.body (H.same fun i hi => A.same i (foe_wake i hi)) ⟨A.does, st, far⟩) (nine_kept A.here A.body A.does)
    (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1))).mono fun c2 ⟨R, _, nine⟩ =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (A.saved i hi), ?_⟩
  obtain ⟨H', o | k⟩ := R.rel
  · exact .hurt H' (nine.trans A.turn) o
  have p (i : UInt16) (hi : i ∈ 0xB5 :: Soon.pathCells) : c2.p.ram i = d.p.ram i := (k i (path_full i hi)).trans (A.same i (path_wake i hi))
  exact .goes H' (nine.trans A.turn) ((k 0x0E (by native_decide)).trans A.does) ((k 0x747 (by native_decide)).trans A.free)
    ⟨p _ List.mem_cons_self, fun i hi => p i (List.mem_cons_of_mem _ hi)⟩
    ((k 0x791 (by native_decide)).trans (A.same _ (by native_decide)))

/-- So he keeps `Rove` and `Airy` if nothing hurts him. -/
theorem Alike.airy {r r' : Ram} (h : Alike r r') (a : Falling.Airy r) : Falling.Airy r' :=
  a.keeps (fun i hi => h.2 i (by revert i; decide)) (.inl (h.2 _ (by decide)))
theorem Alike.aloft {r r' : Ram} (h : Alike r r') (a : Falling.Aloft r) : Falling.Aloft r' := ⟨h.airy a.toAiry, by rw [h.2 0x1D (by decide)]; exact a.state⟩

#print axioms wake_tick
end Smb.Level.Surface.Steer
