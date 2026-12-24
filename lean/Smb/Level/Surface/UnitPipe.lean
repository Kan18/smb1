import Smb.Level.Surface.LateOwnHalf
import Smb.Level.Surface.UnitPipeA
import Smb.Level.Surface.UnitPipeC

/-!
# While he goes into a pipe or falls into a hole, the enemies' half leaves him alone

`half_pipe`: from `$AEF6` with `$0E` = 3 or 6 to `$8178` all his cells (`own`, with `$0E`) are as they were. It is `half_grip` with the checks of `UnitPipeA`, `B` and `C`.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- He is in a pipe or falls into a hole. -/
def Piped (r : Ram) : Prop := r 0x0E = 3 ∨ r 0x0E = 6
theorem Piped.has {r : Ram} (h : Piped r) : Has pipeC r := fun d hd => by
  rw [List.mem_singleton.1 hd]; rcases h with e | e <;> simp [VS.mem, e]

theorem pipe_dead1_all (q : Cls) : pipeDead1 q = true := List.all_eq_true.1 pipe_dead1 q (by cases q <;> simp)
theorem pipe_live1_all (q : Cls) : ∃ hints, pipeLive1 hints q = true := by
  cases q
  · exact ⟨_, List.all_eq_true.1 pipe_live1 .off (by simp)⟩
  · exact ⟨_, List.all_eq_true.1 pipe_live1 .flag (by simp)⟩
  · exact ⟨_, List.all_eq_true.1 pipe_live1 .dead (by simp)⟩
  · exact ⟨_, pipe_live1_live⟩

theorem quiet_pipe (N : Nat) : Quiet Piped N where
  stable s g := by unfold Piped; rw [s _ (by native_decide)]; exact g
  live := by
    intro k hk n m c _ h _ t l _ o g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · refine zero_by pipe_live0 (by native_decide) (by native_decide) ?_ h t (g.has.app l)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ h => .inr (.inr h), fun _ h => .inr (.inl h)⟩
    · obtain ⟨q, z⟩ := Walker.cls (k := 0) o
      obtain ⟨hints, hp⟩ := pipe_live1_all q
      refine one_by (ps := [offC 1, liveC 1, deadC 1]) hp (by native_decide) (by native_decide) ?_ h t (g.has.app l) z
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ h => .inr (.inr h), fun _ h => .inr (.inl h)⟩
  dead := by
    intro k hk m c h t l o g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · refine zero_by pipe_dead0 (by native_decide) (by native_decide) ?_ h t (g.has.app l)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ => .inr⟩
    · obtain ⟨q, z⟩ := Walker.cls (k := 0) o
      refine one_by (ps := [offC 1, deadC 1]) (pipe_dead1_all q) (by native_decide) (by native_decide) ?_ h t (g.has.app l) z
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fun _ => .inl, fun _ => .inr⟩

/-- A power-up in the sixth slot does nothing to him. -/
theorem six_pipe {n0 n1 : Nat} {c : Plan.Core} {r : Ram} (np : Piped r) (g : GoesBy 0xAF05 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c) :
    Thru late.spec V c fun c' => Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c' ∧ ∀ a ∈ keeps, c'.p.ram a = r a := by
  have go {pre : Cells} {posts : List Cells} (hp : stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5) pre posts = true)
      (hv : Has pre c.p.ram) (q : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC 5) r' ∨ Has itemK r') :
      Thru late.spec V c fun c' => Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) n0 n1 r c' ∧ ∀ a ∈ keeps, c'.p.ram a = r a := by
    refine (across hp (by native_decide) (List.mem_singleton.2 rfl) g.here (hv.app g.tl).sort).mono ?_
    rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    have m {l : List UInt16} (hl : (l.all fun a => (keeps ++ (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5)).contains a) = true) :
      ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_of hl ha)
    refine ⟨⟨h', post.right, ⟨g.herd.zero.same (m (by native_decide)), g.herd.one.same (m (by native_decide)), fun j hj => ?_, q l' hl' _ post.left⟩,
      fun a ha => (m (l := saved) (by native_decide) a ha).trans (g.same a ha)⟩, fun a ha => (m (l := keeps) (by native_decide) a ha).trans (g.own a ha)⟩
    have m : ∀ a ∈ lookOf j, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (ks := [2, 3, 4]) (l := lookOf)
      (m := fun _ => keeps ++ (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5)) (by native_decide) hj ha)
    exact (g.herd.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
      (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
  by_cases w : NoPower r
  · exact six_by w g
  have on : ¬ Has (offC 5) c.p.ram := fun h => w (.inl ((g.five 0x14 (by decide)).symm.trans (by simpa [VS.mem] using h (0x14, .set [0]) (List.mem_singleton.2 rfl))))
  have k : r 0x1B = 0x2E := Classical.byContradiction fun h => w (.inr (.inl h))
  refine go pipe_six ((np.has.same fun d hd => ?_).app fun d hd => ?_) ?_
  · rw [List.mem_singleton.1 hd]; exact g.own _ (by native_decide)
  · simp only [itemC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact six_on g.here.mem on
    · show (VS.set [0x2E]).mem (c.p.ram 0x1B) = true
      rw [g.five 0x1B (by decide), k]; rfl
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨fun _ => .inl, fun r' h => .inr fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]
    have : r' 0x1B = 0x2E := by simpa [VS.mem] using h (0x1B, .set [0x2E]) (by simp [itemC])
    show (VS.set [0x2E, 0x30, 0x31]).mem (r' 0x1B) = true
    rw [this]; rfl

/-- **The fireballs and the six turns** (`slots_by`). -/
theorem slots_pipe {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core}
    (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n0 n1 c.p.ram) (g : Piped c.p.ram) :
    Thru late.spec V c fun c' => Goes 0xAF08 (.set [(5 : Foe).x]) (turnC 5) (n0 + 1) (n1 + 1) c.p.ram c' ∧ ∀ a ∈ keeps, c'.p.ram a = c.p.ram a := by
  have Q := quiet_pipe 5000
  have hN := Nat.le_refl 5000
  refine (fire_by h b H).bind fun c1 g1 => ?_
  refine Thru.bind (Q := GoesBy 0xAF05 (.set [(0 : Foe).x]) (turnC 0) n0 n1 c.p.ram) ?_ fun c2 g2 => ?_
  · refine (way (l := bodyC) (l' := [] ++ turnC 0) own_first g1.here g1.tl).mono ?_
    rintro c' ⟨h', t', kept, s⟩
    exact ⟨⟨h', Has.unsort (l := turnC 0) t' mid_plain, g1.herd.same fun a ha => kept a (List.mem_append_right _ ha), fun a ha => (s a ha).trans (g1.same a ha)⟩,
      fun a ha => (kept a (List.mem_append_left _ ha)).trans (g1.own a ha), fun a ha => (kept a (mem_of (by native_decide) ha)).trans (g1.five a ha)⟩
  refine Thru.bind (Q := GoesBy 0xAF08 (.set [(0 : Foe).x]) (turnC 0) (n0 + 1) n1 c.p.ram) ((turn_by Q (k := 0) (by decide) h0 hN g2.here g2.tl g2.herd.zero
    g2.herd.one (Q.stable g2.own g)).mono fun c' T => ⟨⟨T.here, T.tl, g2.herd.looks (fun a ha => T.kept a (List.mem_append_right _ ha)) T.cls.1 T.cls.2,
      fun a ha => (T.kept a (List.mem_append_left _ ha)).trans (g2.same a ha)⟩, fun a ha => (T.own a ha).trans (g2.own a ha),
      fun a ha => (T.kept a (List.mem_append_right _ (mem_of (by native_decide) ha))).trans (g2.five a ha)⟩) fun c3 g3 => ?_
  refine (next_by (k := 0) (by decide) g3).bind fun c4 g4 => ?_
  refine Thru.bind (Q := GoesBy 0xAF08 (.set [(1 : Foe).x]) (turnC 1) (n0 + 1) (n1 + 1) c.p.ram) ((turn_by Q (k := 1) (by decide) h1 hN g4.here g4.tl g4.herd.one
    g4.herd.zero (Q.stable g4.own g)).mono fun c' T => ⟨⟨T.here, T.tl, g4.herd.looks (fun a ha => T.kept a (List.mem_append_right _ ha)) T.cls.2 T.cls.1,
      fun a ha => (T.kept a (List.mem_append_left _ ha)).trans (g4.same a ha)⟩, fun a ha => (T.own a ha).trans (g4.own a ha),
      fun a ha => (T.kept a (List.mem_append_right _ (mem_of (by native_decide) ha))).trans (g4.five a ha)⟩) fun c5 g5 => ?_
  refine (next_by (k := 1) (by decide) g5).bind fun c6 g6 => ?_
  refine (still_run_by (k := 2) (by decide) g6).bind fun c7 g7 => ?_
  refine (next_by (k := 2) (by decide) g7).bind fun c8 g8 => ?_
  refine (still_run_by (k := 3) (by decide) g8).bind fun c9 g9 => ?_
  refine (next_by (k := 3) (by decide) g9).bind fun c10 g10 => ?_
  refine (still_run_by (k := 4) (by decide) g10).bind fun c11 g11 => ?_
  exact (next_by (k := 4) (by decide) g11).bind fun c12 g12 => six_pipe g g12


/-- **From `$AEF6` to `$8178`**: he and the timer as they were, the slots as `late_frame` says. -/
theorem half_pipe {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n0 n1 c.p.ram) (co : Coins c.p.ram) (g : Piped c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n0 + 1) (n1 + 1) r' ∧ Spared r r' ∧ r' 0x0E = r 0x0E) c.p.ram) := by
  refine (slots_pipe h0 h1 h b H g).bind fun c0 ⟨G, o⟩ => ?_
  have F0 : Fore c.p.ram c0.p.ram := Fore.st o ⟨fun _ _ => rfl, co⟩
  have pp {x : Ram} (f : Fore c.p.ram x) : Has pipeC x := g.has.same fun d hd => by rw [List.mem_singleton.1 hd]; exact f.1 _ (by native_decide)
  refine Thru.bind (Q := Midway (Fore c.p.ram) 0xAF10 (n0 + 1) (n1 + 1) c.p.ram) ((piece own_floatey bodyC_plain G.here G.tl).mono fun c1 ⟨h1, t1, m1, s1⟩ =>
    ⟨h1, t1, G.herd.same fun a ha => m1 a (List.mem_append_right _ ha), fun a ha => (s1 a ha).trans (G.same a ha),
      F0.st fun a ha => m1 a (List.mem_append_left _ ha)⟩) fun c1 M1 => ?_
  refine (M1.go Fore.st own_draw M1.tl).bind fun c2 M2 => ?_
  refine (M2.go Fore.st own_blocks M2.tl).bind fun c3 M3 => ?_
  refine M3.misc.bind fun c4 M4 => ?_
  refine (M4.go Fore.st own_whirl M4.tl).bind fun c5 M5 => ?_
  refine (M5.go Fore.st pipe_flag (M5.tl.app (pp M5.him))).bind fun c6 M6 => ?_
  refine (M6.go Fore.st pipe_timer (M6.tl.app (pp M6.him))).bind fun c7 M7 => ?_
  have M8 : Midway (Spared c.p.ram) 0xAF38 (n0 + 1) (n1 + 1) c.p.ram c7 := ⟨M7.here, M7.tl, M7.herd, M7.same,
    fun a ha _ => M7.him.1 a (List.mem_append_right _ ha), .inl (M7.him.1 _ (by native_decide)), .inl fun a ha => M7.him.1 a (List.mem_append_left _ ha), M7.him.2⟩
  refine (M8.go (fun s h => h.after s) own_colour M8.tl).bind fun c8 M9 => M9.finish.mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.1, R.rel.2, ?_⟩
  exact R.rel.2.does.resolve_right fun e => by rcases g with g | g <;> · rw [g] at e; exact absurd e.1 (by decide)

#print axioms half_pipe
end Smb.Level.Surface.Steer
