import Smb.Level.Surface.LateTurnRun0
import Smb.Level.Surface.LateTurn1A
import Smb.Level.Surface.LateTurn1B
import Smb.Level.Surface.LateTurn1C

/-! # Slot 1's turn: it can defeat the goomba in slot 0 only if that one is not there any more, so slot 0 stays as it is -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def zeroKept : List UInt16 := lookOf 0 ++ [0x1E] ++ placeOf 0
def classes0 : List Cells := [liveC 0, deadC 0, offC 0, flagC 0]

theorem run1_all {C : Cells} (h : C ∈ classes0) : ∃ hints, late.familiesOk hints (.set [1]) 0xC8E0 0xC8FA 0xF7
    (famOf (turnStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0 ++ placeOf 1)
      [tailCase (turnC 1) (liveC 1 ++ C) [offC 1 ++ C, liveC 1 ++ C, deadC 1 ++ C]]) = true := by
  simp only [classes0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨_, run1_live_live⟩
  · exact ⟨_, run1_live_dead⟩
  · exact ⟨_, run1_live_off⟩
  · exact ⟨_, run1_live_flag⟩

theorem dead1_all {C : Cells} (h : C ∈ classes0) : ∃ hints, late.familiesOk hints (.set [1]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0)
      [tailCase (turnC 1) (deadC 1 ++ C) [offC 1 ++ C, deadC 1 ++ C]]) = true := by
  simp only [classes0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨_, turn1_dead_live⟩
  · exact ⟨_, turn1_dead_dead⟩
  · exact ⟨_, turn1_dead_off⟩
  · exact ⟨_, turn1_dead_flag⟩

/-- Slot 0's class, and that it says all while the place stays. -/
theorem Walker.classed {n : Nat} {r : Ram} (w : Walker n r 0) : ∃ C ∈ classes0, Has C r ∧
    ∀ r', Has C r' → (∀ a ∈ placeOf 0, r' a = r a) → Walker n r' 0 := by
  cases w with
  | off w => exact ⟨offC 0, by simp [classes0], w, fun _ h _ => .off h⟩
  | flag w => exact ⟨flagC 0, by simp [classes0], w, fun _ h _ => .flag h⟩
  | dead w => exact ⟨deadC 0, by simp [classes0], w, fun _ h _ => .dead h⟩
  | live w p => exact ⟨liveC 0, by simp [classes0], w, fun _ h e => .live h (p.same e)⟩

/-- What the end of slot 1's turn says. -/
structure Turned1 (n0 n1 : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAF08 0xF9 (.set [(1 : Foe).x]) c
  tl : Has (turnC 1) c.p.ram
  zero : Walker n0 c.p.ram 0
  one : Walker n1 c.p.ram 1
  looks : ∀ a ∈ looks, c.p.ram a = r a
  same : ∀ a ∈ saved, c.p.ram a = r a

/-- **Slot 1's turn.** -/
theorem turn1_run {n0 n1 : Nat} (hn : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [(1 : Foe).x]) c)
    (t : Has (turnC 1) c.p.ram) (z : Walker n0 c.p.ram 0) (w : Walker n1 c.p.ram 1) : Thru late.spec V c (Turned1 n0 (n1 + 1) c.p.ram) := by
  have still {cs : List Case} {pre : Cells} {posts : List Cells}
      (hp : late.familiesOk (turnR [1]) (.set [1]) 0xAF05 0xAF08 0xF9 (famOf (bodyStack ++ looks ++ wholeOf 0) cs) = true)
      (hc : tailCase (turnC 1) pre posts ∈ cs) (hv : Has pre c.p.ram) (q : ∀ l ∈ posts, ∀ r', Has l r' → Walker (n1 + 1) r' 1) :
      Thru late.spec V c (Turned1 n0 (n1 + 1) c.p.ram) := by
    refine (across hp (by native_decide) hc h (hv.app t).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact ⟨h', post.right, z.same fun a ha => same a (List.mem_append_right _ ha), q l' hl' _ post.left,
      fun a ha => same a (List.mem_append_left _ (List.mem_append_right _ ha)),
      fun a ha => same a (List.mem_append_left _ (List.mem_append_left _ (saved_stack ha)))⟩
  cases w with
  | off w => exact still turn1_still List.mem_cons_self w (by simp only [List.forall_mem_singleton]; exact fun _ => .off)
  | flag w => exact still turn1_still (List.mem_cons_of_mem _ List.mem_cons_self) w (by simp only [List.forall_mem_singleton]; exact fun _ => .flag)
  | dead w =>
    obtain ⟨C, hC, z0, z1⟩ := z.classed
    obtain ⟨hints, hp⟩ := dead1_all hC
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) h ((w.app z0).app t).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    have p0 : ∀ a ∈ placeOf 0, c'.p.ram a = c.p.ram a := fun a ha => same a (List.mem_append_right _ ha)
    have lk : ∀ a ∈ Surface.looks, c'.p.ram a = c.p.ram a := fun a ha => same a (by revert a; decide)
    have sv : ∀ a ∈ saved, c'.p.ram a = c.p.ram a := fun a ha => same a (by revert a; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · exact ⟨h', post.right, z1 _ post.left.right p0, .off post.left.left, lk, sv⟩
    · exact ⟨h', post.right, z1 _ post.left.right p0, .dead post.left.left, lk, sv⟩
  | live w p =>
    refine (in_run (k := 1) (by decide) h t w).bind ?_
    rintro c1 ⟨h1, b1, t1, kept, s1⟩
    have w1 : Has (liveC 1) c1.p.ram := w.same fun d hd => kept _ (by revert d; decide)
    have p1 : Strolled n1 c1.p.ram 1 := p.same fun a ha => kept a (by revert a; decide)
    have z' : Walker n0 c1.p.ram 0 := z.same fun a ha => kept a (by revert a; decide)
    have k1 : ∀ a ∈ Surface.looks, c1.p.ram a = c.p.ram a := fun a ha => kept a (by revert a; decide)
    obtain ⟨C, hC, z0, z1⟩ := z'.classed
    obtain ⟨hints, hp⟩ := run1_all hC
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) h1 ((w1.app z0).app t1).sort).bind ?_
    rintro c2 ⟨h2, ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    have p2 : Strolled n1 c2.p.ram 1 := p1.same fun a ha => same a (List.mem_append_right _ ha)
    have b2 : Has backC c2.p.ram := b1.same fun d hd => same _ (by revert d; decide)
    have zz (hz : Has C c2.p.ram) : Walker n0 c2.p.ram 0 := z1 _ hz fun a ha => same a (List.mem_append_left _ (List.mem_append_right _ ha))
    have fin (hz : Has C c2.p.ram) (o : Has (offC 1) c2.p.ram ∨ Has (deadC 1) c2.p.ram ∨ (Has (liveC 1) c2.p.ram ∧ Strolled n1 c2.p.ram 1)) :
        Thru late.spec V c2 (Turned1 n0 (n1 + 1) c.p.ram) := by
      refine (rest_run (k := 1) (by decide) hn h2 b2 post.right o).mono fun c3 T => ?_
      have hr : ∀ a ∈ Surface.looks ++ wholeOf 0, c3.p.ram a = c2.p.ram a := T.others
      exact ⟨T.here, T.tl, (zz hz).same fun a ha => hr a (List.mem_append_right _ ha), T.self,
        fun a ha => ((hr a (List.mem_append_left _ ha)).trans (same a (by revert a; decide))).trans (k1 a ha),
        fun a ha => ((T.same a ha).trans (same a (by revert a; decide))).trans (s1 a ha)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl
    · exact fin post.left.right (.inl post.left.left)
    · exact fin post.left.right (.inr (.inr ⟨post.left.left, p2⟩))
    · exact fin post.left.right (.inr (.inl post.left.left))

#print axioms turn1_run

end Smb.Level.Surface
