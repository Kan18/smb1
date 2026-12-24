import Smb.Level.Surface.HitFresh
import Smb.Level.Surface.HitTouch
import Smb.Level.Surface.LateOwnRun

/-!
# The parts of a turn as runs

`still_by`, `move_by` and `rest_by` are as in `LateOwnRun.lean`, with `his` cells for `keeps` there. New: `fresh_by`, a goomba just stomped, and what the
cuts of a turn that end his control do (`leave_trip`).
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem still_by {k : Foe} (hk : k ∈ ([0, 1, 2, 3, 4] : List Foe)) {q : Cells} (hq : q ∈ [offC k, flagC k]) {c : Plan.Core} (h : Here 0xAF05 0xF9 (.set [k.x]) c)
    (t : Has (turnC k) c.p.ram) (w : Has q c.p.ram) : Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧ Has q c'.p.ram ∧
      ∀ a ∈ his ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k), c'.p.ram a = c.p.ram a := by
  refine (across (List.all_eq_true.1 (List.all_eq_true.1 own_still k hk) q hq) (low_ofs (ks := [0, 1, 2, 3, 4]) (l := fun k =>
    his ++ (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k)) (by native_decide) hk)
    (List.mem_singleton.2 rfl) h (w.app t).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨h', post.right, post.left, same⟩

/-- A live goomba moves (`move_by` with `his`). -/
theorem move_by {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xC8FA 0xF7 (.set [k.x]) c)
    (b : Has backC c.p.ram) (t : Has (turnC k) c.p.ram) (l : Has (liveC k) c.p.ram) (p : Strolled n c.p.ram k) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧ Walker (n + 1) c'.p.ram k ∧
      (∀ a ∈ his ++ (looks ++ wholeOf (1 - k)), c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  refine (Area.trip late_limits (Area.routine late_loader) (ownStations k) _ _ _ _ (List.all_eq_true.1 own_move k hk) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (h.fit ((b.app l).app t).sort) (Needs2.trivial (fun j hj r => by rw [List.mem_singleton.1 hj]; exact True.intro) _)).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact (t.not_whole (by simp [effs2, ownStations])).elim
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    have place : Strolled (n + 1) c'.p.ram k ∧ ∀ a ∈ his ++ (looks ++ wholeOf (1 - k)), c'.p.ram a = c.p.ram a := by
      have plc {r r' : Ram} (s : (ownMove k).Still r r') : ∀ a ∈ placeOf k, r' a = r a := fun a ha =>
        s.1 a (List.mem_append_right _ (List.mem_append_right _ ha))
      have oth {r r' : Ram} (s : (ownMove k).Still r r') : ∀ a ∈ his ++ (looks ++ wholeOf (1 - k)), r' a = r a := fun a ha =>
        s.1 a ((List.mem_append.1 ha).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_append_left _ h))
      rcases t with ⟨_, _, s⟩ | ⟨e, _⟩ | ⟨a, b, s1, ⟨⟨k', hk', d⟩, v⟩, _, s2⟩
      · refine ⟨?_, oth s⟩
        have q := p.same (plc s)
        exact ⟨by have := q.low; omega, by have := q.high; omega⟩
      · cases e
      · obtain rfl := List.mem_singleton.1 hk'
        have v : a k'.speed = 8 ∨ a k'.speed = 0xF8 := by simpa [VS.mem] using v (k'.speed, .set [8, 0xF8]) (by simp [goingC])
        refine ⟨((p.same (plc s1)).drift hn d v).same (plc s2), fun i hi => (oth s2 i hi).trans (Eq.trans ?_ (oth s1 i hi))⟩
        have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => (his ++ (looks ++ wholeOf (1 - k))).all fun a =>
          decide (a < 0x800) && !inRanges (driftRanges k) a) = true) k' hk) i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
        exact d.same i this.1 this.2
    obtain ⟨y, hy, f⟩ := box
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 : Has (offC k ++ turnC k) c'.p.ram := h2.unsort (Bool.and_eq_true_iff.1 (List.all_eq_true.1 ends_plain k hk)).1
      exact ⟨h1, h2.right, .off h2.left, place.2, same⟩
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 : Has (liveC k ++ turnC k) c'.p.ram := h2.unsort (Bool.and_eq_true_iff.1 (List.all_eq_true.1 ends_plain k hk)).2
      exact ⟨h1, h2.right, .live h2.left place.1, place.2, same⟩

/-- **From behind the collision to the end of the turn**, whatever became of the goomba. -/
theorem rest_by {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xC8FA 0xF7 (.set [k.x]) c)
    (b : Has backC c.p.ram) (t : Has (turnC k) c.p.ram) (w : Has (offC k) c.p.ram ∨ Has (deadC k) c.p.ram ∨ (Has (liveC k) c.p.ram ∧ Strolled n c.p.ram k)) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧ Walker (n + 1) c'.p.ram k ∧
      (∀ a ∈ his ++ (looks ++ wholeOf (1 - k)), c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  have go {pre : Cells} {posts : List Cells}
      (hp : stepOk (turnR [k.val]) k 0xC8FA 0xD6D5 0xF7 (8 :: turnStack ++ looks ++ wholeOf (1 - k)) pre posts = true) (hv : Has pre c.p.ram)
      (q : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC k) r' ∨ Has (deadC k) r') : Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧
        Has (turnC k) c'.p.ram ∧ Walker (n + 1) c'.p.ram k ∧ (∀ a ∈ his ++ (looks ++ wholeOf (1 - k)), c'.p.ram a = c.p.ram a) ∧
        ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
    refine (across hp (low_ofs (ks := [0, 1]) (l := fun k => his ++ (8 :: turnStack ++ looks ++ wholeOf (1 - k))) (by native_decide) hk)
      (List.mem_singleton.2 rfl) h (hv.app t).sort).bind ?_
    rintro c1 ⟨h1, ⟨l, hl, post⟩, same⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    have b1 : Has backC c1.p.ram := b.same fun d hd => same _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (by
      simp only [backC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [turnStack]))))
    refine (way (List.all_eq_true.1 own_back k hk) h1 (b1.app post.right)).mono ?_
    rintro c2 ⟨h2, t2, kept, s⟩
    have w2 : Has (offC k) c2.p.ram ∨ Has (deadC k) c2.p.ram := (q l' hl' _ post.left).imp
      (fun h => h.same fun d hd => kept _ (mem_ofs (ks := [0, 1]) (l := fun k => (offC k).map (·.1)) (m := fun _ => ownAll.held) (by native_decide) hk (List.mem_map_of_mem hd)))
      (fun h => h.same fun d hd => kept _ (mem_ofs (ks := [0, 1]) (l := fun k => (deadC k).map (·.1)) (m := fun _ => ownAll.held) (by native_decide) hk (List.mem_map_of_mem hd)))
    exact ⟨h2, Has.unsort (l := turnC k) t2 (turn_plain1 hk), w2.elim .off .dead, fun a ha => (kept a (mem_ofs (ks := [0, 1])
      (l := fun k => his ++ (looks ++ wholeOf (1 - k))) (m := fun _ => ownAll.held) (by native_decide) hk ha)).trans (same a (mem_ofs (ks := [0, 1])
      (l := fun k => his ++ (looks ++ wholeOf (1 - k))) (m := fun k => his ++ (8 :: turnStack ++ looks ++ wholeOf (1 - k))) (by native_decide) hk ha)),
      fun a ha => (s a ha).trans (same a (mem_ofs (ks := [0, 1]) (l := fun _ => saved) (m := fun k => his ++ (8 :: turnStack ++ looks ++ wholeOf (1 - k)))
        (by native_decide) hk ha))⟩
  have hr := List.all_eq_true.1 own_rest k hk
  simp only [Bool.and_eq_true] at hr
  rcases w with w | w | ⟨w, p⟩
  · exact go hr.1 w (by simp only [List.forall_mem_singleton]; exact fun _ => .inl)
  · exact go hr.2 w (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨fun _ => .inl, fun _ => .inr⟩)
  · exact move_by hk hn h b t w p

/-- **The same for one just stomped**: it stays flat, or it is erased. -/
theorem fresh_by {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {c : Plan.Core} (h : Here 0xC8FA 0xF7 (.set [k.x]) c) (b : Has backC c.p.ram) (t : Has (turnC k) c.p.ram)
    (l : Has (flatC k ++ freshT k) c.p.ram) : Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧
      (Has (flatC k) c'.p.ram ∨ Has (offC k) c'.p.ram) ∧ (∀ a ∈ (freshFollow k).held, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  refine (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ (List.all_eq_true.1 own_fresh k hk) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (h.fit ((b.app l).app t).sort) trivial).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, f⟩ := box
    have pl := List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => plain (flatC k ++ turnC k) && plain (offC k ++ turnC k)) = true) k hk
    rw [Bool.and_eq_true] at pl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 := h2.unsort pl.1
      exact ⟨h1, h2.right, .inl h2.left, t.2.1, same⟩
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 := h2.unsort pl.2
      exact ⟨h1, h2.right, .inr h2.left, t.2.1, same⟩

/-! ## The cuts at which he gets out of control -/

/-- He is hurt, killed, or has taken a power-up. -/
def Out (r : Ram) : Prop := outV.mem (r 0x0E) = true
theorem Out.ne {r : Ram} (h : Out r) : r 0x0E ≠ 8 := fun e => by unfold Out at h; rw [e] at h; revert h; decide
theorem Out.of {r r' : Ram} (h : Out r) (e : r' 0x0E = r 0x0E ∨ Out r') : Out r' := e.elim (fun e => by unfold Out; rw [e]; exact h) id

theorem out_did {r r' : Ram} (d : Did outFam r r') : Out r' ∧ ∀ a, a < 0x800 → inRanges outW a = false → r' a = r a := by
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨post (0x0E, outV) (List.mem_singleton.2 rfl), same⟩

/-- Through such cuts, `n` of them: it was none, or he is out of control and `B` is as it was. -/
theorem leave_trip {g e : Bool} {B : List UInt16} (hB : B.all (fun a => decide (a < 0x800) && !inRanges outW a) = true) :
    ∀ (n : Nat) {m : Follow} {r r' : Ram}, (∀ a ∈ B, a ∈ m.held) → Trip g e m (List.replicate n (.opt, Did outFam, away B)) r r' →
      m.Still r r' ∨ (Out r' ∧ ∀ a ∈ B, r' a = r a)
  | 0, _, _, _, _, t => .inl t.2
  | n + 1, m, r, r', hm, t => by
    rcases (show Trip g e m ((.opt, Did outFam, away B) :: List.replicate n (.opt, Did outFam, away B)) r r' from t).opt with t | ⟨a, b, s, d, t⟩
    · exact leave_trip hB n hm t
    · obtain ⟨o, w⟩ := out_did d
      have ab : ∀ i ∈ B, b i = r i := fun i hi => by
        have := List.all_eq_true.1 hB i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
        exact (w i this.1 this.2).trans (s.1 i (hm i hi))
      rcases leave_trip hB n (m := away B) (fun _ h => h) t with s2 | ⟨o2, k⟩
      · exact .inr ⟨o.of (s2.2 (0x0E, outV) (List.mem_singleton.2 rfl)), fun i hi => (s2.1 i hi).trans (ab i hi)⟩
      · exact .inr ⟨o2, fun i hi => (k i hi).trans (ab i hi)⟩

#print axioms rest_by
#print axioms fresh_by
#print axioms leave_trip
end Smb.Level.Surface.Hits
