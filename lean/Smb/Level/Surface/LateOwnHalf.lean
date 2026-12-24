import Smb.Level.Surface.LateOwnEnd
import Smb.Level.Surface.LateOwnGrip0
import Smb.Level.Surface.LateOwnGrip1B
import Smb.Level.Surface.LateOwnDead1A
import Smb.Level.Surface.LateOwnDead1B
import Smb.Level.Surface.LateOwnDead1C
import Smb.Level.Surface.LateNear

/-!
# The second half of a frame leaves Mario alone

From `$AEF6`, where `GameEngine` begins behind his own routine, to the handler's end at `$8178`, in the area `late`:
`half_grip` while he holds the pole (`$0E` = 4), `half_ctrl` while he is under control (`$0E` = 8). `Spared` says what is left of him.

On the pole nothing is asked of his place, the screen or the enemies' places: `PlayerEnemyCollision` leaves at once unless `$0E` is 8. Under control he is to
stand to the right of both goombas (`Stands`, pixel 3006 or more, at most 401 movements), the sixth slot is to have no power-up, and the game timer is not
to run out.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Routine Smb.Routine.EnemyBox

/-! ## A checked stretch as a turn -/

theorem zero_by {hints : String} {pc e : UInt16} {s : UInt8} {kept kept' : List UInt16} {pre : Cells} {posts : List Cells} {C : Ram → Prop}
    (hp : stepOk hints 0 pc e s kept pre posts = true) (low : (keeps ++ kept).all (· < 0x800) = true)
    (sub : ((kept' ++ wholeOf 1).all fun a => kept.contains a) = true) (hC : ∀ l ∈ posts, ∀ r, Has l r → C r) {c : Plan.Core}
    (h : Here pc s (.set [(0 : Foe).x]) c) (t : Has (turnC 0) c.p.ram) (p : Has pre c.p.ram) : Thru late.spec V c (TurnBy e s 0 kept' C c.p.ram) := by
  refine (across hp low (List.mem_singleton.2 rfl) h (p.app t).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  have m : ∀ a ∈ kept' ++ wholeOf 1, c'.p.ram a = c.p.ram a := fun a ha => same a (List.mem_append_right _ (mem_of sub ha))
  exact ⟨h', post.right, hC l' hl' _ post.left, fun a ha => same a (List.mem_append_left _ ha), fun a ha => m a (List.mem_append_left _ ha),
    fun _ w => w.same fun a ha => m a (List.mem_append_right _ ha)⟩

theorem one_by {hints : String} {pc e : UInt16} {s : UInt8} {kept kept' : List UInt16} {pre : Cells} {ps : List Cells} {C : Ram → Prop} {q : Cls}
    (hp : stepOk hints 1 pc e s kept (pre ++ q.cells 0) (ps.map (· ++ q.cells 0)) = true) (low : (keeps ++ kept).all (· < 0x800) = true)
    (sub : ((kept' ++ placeOf 0).all fun a => kept.contains a) = true) (hC : ∀ l ∈ ps, ∀ r, Has l r → C r) {c : Plan.Core}
    (h : Here pc s (.set [(1 : Foe).x]) c) (t : Has (turnC 1) c.p.ram) (p : Has pre c.p.ram) (z : Has (q.cells 0) c.p.ram) :
    Thru late.spec V c (TurnBy e s 1 kept' C c.p.ram) := by
  refine (across hp low (List.mem_singleton.2 rfl) h ((p.app z).app t).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
  have m : ∀ a ∈ kept' ++ placeOf 0, c'.p.ram a = c.p.ram a := fun a ha => same a (List.mem_append_right _ (mem_of sub ha))
  exact ⟨h', post.right, hC l0 hl0 _ post.left.left, fun a ha => same a (List.mem_append_left _ ha), fun a ha => m a (List.mem_append_left _ ha),
    fun _ w => Walker.like (k := 0) w (fun a ha => m a (List.mem_append_right _ ha)) z post.left.right id⟩

/-! ## On the pole -/

theorem grip_dead1_all (q : Cls) : gripDead1 q = true := by
  have h := grip_dead1
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases q
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · exact grip_dead1_live
theorem grip_live1_all (q : Cls) : ∃ hints, gripLive1 hints q = true := by
  have h := grip_live1
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases q
  · exact ⟨_, h.1⟩
  · exact ⟨_, h.2.1⟩
  · exact ⟨_, h.2.2⟩
  · exact ⟨_, grip_live1_live⟩

theorem grip_has {r : Ram} (e : r 0x0E = 4) : Has gripC r := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]

theorem quiet_grip (N : Nat) : Quiet (fun r => r 0x0E = 4) N where
  stable s g := (s _ (by native_decide)).trans g
  live := by
    intro k hk n m c _ h _ t l _ o g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · refine zero_by grip_live0 (by native_decide) (by native_decide) ?_ h t ((grip_has g).app l)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ h => .inr (.inr h), fun _ h => .inr (.inl h)⟩
    · obtain ⟨q, z⟩ := Walker.cls (k := 0) o
      obtain ⟨hints, hp⟩ := grip_live1_all q
      refine one_by (ps := [offC 1, liveC 1, deadC 1]) hp (by native_decide) (by native_decide) ?_ h t ((grip_has g).app l) z
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ h => .inr (.inr h), fun _ h => .inr (.inl h)⟩
  dead := by
    intro k hk m c h t l o g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · refine zero_by grip_dead0 (by native_decide) (by native_decide) ?_ h t ((grip_has g).app l)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ => .inr⟩
    · obtain ⟨q, z⟩ := Walker.cls (k := 0) o
      refine one_by (ps := [offC 1, deadC 1]) (grip_dead1_all q) (by native_decide) (by native_decide) ?_ h t ((grip_has g).app l) z
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ => .inr⟩

/-! ## Under control -/

/-- He is under control, right of the goombas, and his box is the one made for the place `m` in this frame. -/
structure Right (m : UInt16) (r : Ram) : Prop where
  does : r 0x0E = 8
  stands : Stands r m
  far : 3006 ≤ (at16 (r 0x6D) (r 0x86)).toNat

theorem Right.same {m : UInt16} {r r' : Ram} (s : ∀ a ∈ keeps, r' a = r a) (g : Right m r) : Right m r' := by
  have e {a : UInt16} (ha : (keeps.contains a) = true) : r' a = r a := s a (by simpa using ha)
  obtain ⟨g1, ⟨b, sn, w, ri, lv⟩, f⟩ := g
  have ed : edge16 r' = edge16 r := by simp only [edge16]; rw [e (a := 0x71A) (by native_decide), e (a := 0x71C) (by native_decide)]
  refine ⟨(e (by native_decide)).trans g1, ⟨?_, by rw [ed]; exact sn, ?_, ?_, lv⟩, ?_⟩
  · unfold HisBox at b ⊢
    rw [ed, e (a := 0x4AC) (by native_decide), e (a := 0x4AE) (by native_decide)]; exact b
  · rw [e (a := 0x6D) (by native_decide), e (a := 0x86) (by native_decide)]; exact w
  · rw [ed, e (a := 0x71B) (by native_decide), e (a := 0x71D) (by native_decide)]; exact ri
  · rw [e (a := 0x6D) (by native_decide), e (a := 0x86) (by native_decide)]; exact f

theorem ctrl_has {r : Ram} (e : r 0x0E = 8) : Has ctrlC r := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]
theorem highs_all (u : UInt8) : ∃ b, (highs b).mem u = true := by
  have := List.all_eq_true.1 (by native_decide : (every.all fun u => ([0, 1, 2] : List (Fin 3)).any fun b => (highs b).mem u) = true) u (mem_every u)
  obtain ⟨b, _, h⟩ := List.any_eq_true.1 this
  exact ⟨b, h⟩
theorem three (b : Fin 3) : b ∈ ([0, 1, 2] : List (Fin 3)) := by revert b; decide
theorem ctrl_dead1 (b : Fin 3) (q : Cls) : deadOk1 b q = true := by
  match b with
  | 0 => exact List.all_eq_true.1 ctrl_dead1_0 q q.mem_all
  | 1 => exact List.all_eq_true.1 ctrl_dead1_1 q q.mem_all
  | 2 => exact List.all_eq_true.1 ctrl_dead1_2 q q.mem_all

theorem quiet_ctrl (m : UInt16) : Quiet (Right m) 401 where
  stable := Right.same
  live := by
    intro k hk n j c hn h b t l p o g
    have hi := p.high
    have sp : 2 * foeSpot c.p.ram k ≤ 5584 + 401 := by rw [foeSpot_fine]; omega
    unfold foeSpot at sp
    have f := g.far
    refine (beside hk (n := j) h (b.app t) l (fun e => by subst e; exact o) g.stands ?_ ?_).mono fun c' A =>
      ⟨A.here, A.tl.right, A.cls, fun a ha => A.same a (List.mem_append_right _ ha), A.kept, A.other⟩
    · rw [UInt8.lt_iff_toNat_lt]; show _ < 64; omega
    · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, at16_nat, show (14 : UInt16).toNat = 14 from rfl]; omega
  dead := by
    intro k hk j c h t l o g
    have hb {k : Foe} {b : Fin 3} (e : (highs b).mem (c.p.ram (Foe.high k)) = true) : Has [(Foe.high k, highs b)] c.p.ram := fun d hd => by
      rw [List.mem_singleton.1 hd]; exact e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · obtain ⟨b, e⟩ := highs_all (c.p.ram (Foe.high 0))
      refine zero_by (List.all_eq_true.1 ctrl_dead0 b (three b)) (by native_decide) (by native_decide) ?_ h t (((ctrl_has g.does).app (hb e)).app l)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ => .inr⟩
    · obtain ⟨b, e⟩ := highs_all (c.p.ram (Foe.high 1))
      obtain ⟨q, z⟩ := Walker.cls (k := 0) o
      refine one_by (ps := [offC 1, deadC 1]) (ctrl_dead1 b q) (by native_decide) (by native_decide) ?_ h t (((ctrl_has g.does).app (hb e)).app l) z
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ => .inr⟩

/-! ## The two halves' joint: the theorems -/

/-- **On the pole his state behind the frame is what his own part of the frame made of it.** From `$AEF6` to `$8178`, whatever the enemies do and wherever they
are: all of `own` is as it was, but that `$0E` may go to 5; the game timer stands; the slots are as `late_frame` says. -/
theorem half_grip {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n0 n1 c.p.ram) (co : Coins c.p.ram) (g : c.p.ram 0x0E = 4) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n0 + 1) (n1 + 1) r' ∧ Spared r r') c.p.ram) :=
  (slots_by (quiet_grip 5000) (Nat.le_refl _) h0 h1 h b H g (.inr (.inr g))).bind fun _ ⟨G, o⟩ =>
    (tail_by G o co (.inl g)).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel⟩

/-- **Under control**: the same, but the game timer may go down by a unit. -/
theorem half_ctrl {n0 n1 : Nat} (h0 : n0 ≤ 401) (h1 : n1 ≤ 401) {m : UInt16} {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n0 n1 c.p.ram) (co : Coins c.p.ram) (g : Right m c.p.ram) (tm : TimeLeft c.p.ram) (np : c.p.ram 0x14 = 0 ∨ c.p.ram 0x1B ≠ 0x2E) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n0 + 1) (n1 + 1) r' ∧ Spared r r') c.p.ram) :=
  (slots_by (quiet_ctrl m) (by decide) h0 h1 h b H g (np.imp_right .inl)).bind fun _ ⟨G, o⟩ =>
    (tail_by G o co (.inr ⟨g.does, tm⟩)).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel⟩

#print axioms half_grip
#print axioms half_ctrl
end Smb.Level.Surface
