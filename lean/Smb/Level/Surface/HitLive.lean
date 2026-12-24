import Smb.Level.Surface.HitMove
import Smb.Level.Surface.HitMeet1
import Smb.Level.Surface.HitMeet2
import Smb.Level.Surface.HitKin
import Smb.Level.Surface.FairClass
import Smb.Level.Surface.LateOwnHalf

/-!
# A live goomba's turn while he is under control, wherever the two are

From `$C8E0` to the turn's end at `$AF08`. `Fate` says what may have happened to him: he is out of control, or nothing, or a stomp.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Downed)

/-- `$9F` from 1 to `$7F` and no stomp yet, or the second stomp of a frame. -/
def Struck (r r' : Ram) : Prop := (∀ a ∈ rest, r' a = r a) ∧ r' 0x9F = 0xFC ∧ r' 0x791 = r 0x791 + 1 ∧
  ((r 0x791 = 0 ∧ 1 ≤ r 0x9F ∧ r 0x9F < 0x80) ∨ (r 0x791 = 1 ∧ r 0x9F = 0xFC))
def Fate (k : Foe) (r r' : Ram) : Prop := Out r' ∨ (∀ a ∈ his, r' a = r a) ∨ (¬ Downed k r ∧ Struck r r' ∧ Downed k r' ∧ (Downed (1 - k) r → Downed (1 - k) r'))

/-! ## The classes -/

theorem live_flat {k : Foe} {r : Ram} (h : Has (flatC k) r) : Has (liveC k) r := by
  intro d hd
  simp only [liveC, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact h (k.on, .set [1]) (by simp [flatC])
  · exact h (k.kind, .set [6]) (by simp [flatC])
  · exact VS.sub_sound (by decide : (VS.set [4]).sub (.set [0, 1, 2, 3, 4]) = true) (h (k.state, .set [4]) (by simp [flatC]))
  · exact h (k.speed, .set [8, 0xF8]) (by simp [flatC])
theorem live_rest {k : Foe} {r : Ram} (h : Has (restC k) r) : Has (liveC k) r := by
  intro d hd
  simp only [liveC, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact h (k.on, .set [1]) (by simp [restC])
  · exact h (k.kind, .set [6]) (by simp [restC])
  · exact VS.sub_sound (by decide : (VS.set [2, 3, 4]).sub (.set [0, 1, 2, 3, 4]) = true) (h (k.state, .set [2, 3, 4]) (by simp [restC]))
  · exact h (k.speed, .set [8, 0xF8]) (by simp [restC])
theorem live_walk {k : Foe} {r : Ram} (h : Has (walkC k) r) : Has (liveC k) r := by
  intro d hd
  simp only [liveC, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact h (k.on, .set [1]) (by simp [walkC])
  · exact h (k.kind, .set [6]) (by simp [walkC])
  · exact VS.sub_sound (by decide : (VS.set [0, 1]).sub (.set [0, 1, 2, 3, 4]) = true) (h (k.state, .set [0, 1]) (by simp [walkC]))
  · exact h (k.speed, .set [8, 0xF8]) (by simp [walkC])

theorem part_live {k : Foe} {r : Ram} (h : Has (liveC k) r) : Has (flatC k) r ∨ (¬ Downed k r ∧ (Has (walkC k) r ∨ Has (halfC k) r)) := by
  have h1 := h (k.on, .set [1]) (by simp [liveC])
  have h2 := h (k.kind, .set [6]) (by simp [liveC])
  have h3 : (VS.set [0, 1, 2, 3, 4]).mem (r k.state) = true := h (k.state, .set [0, 1, 2, 3, 4]) (by simp [liveC])
  have h4 := h (k.speed, .set [8, 0xF8]) (by simp [liveC])
  have e1 : r k.on = 1 := by simpa [VS.mem] using h1
  have e2 : r k.kind = 6 := by simpa [VS.mem] using h2
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h3
  have mk {v : VS} (hv : v.mem (r k.state) = true) : Has [(k.on, .set [1]), (k.kind, .set [6]), (k.state, v), (k.speed, .set [8, 0xF8])] r := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  have no (n : r k.state ≠ 4) (n' : r k.state < 5) : ¬ Downed k r := by
    rintro (d | d | d | d)
    · have : r k.on = 0 := by simpa [VS.mem] using d (k.on, .set [0]) (by simp [offC])
      rw [e1] at this; cases this
    · have : r k.kind = 0x31 := by simpa [VS.mem] using d (k.kind, .set [0x31]) (by simp [flagC])
      rw [e2] at this; cases this
    · have s : (VS.set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]).mem (r k.state) = true := d (k.state, _) (by simp [deadC])
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at s
      rcases s with e | e | e | e | e | e | e | e <;> rw [e] at n' <;> revert n' <;> decide
    · exact n (by simpa [VS.mem] using d (k.state, .set [4]) (by simp [Smb.Level.Surface.Falling.flatC]))
  rcases h3 with e | e | e | e | e
  · exact .inr ⟨no (by rw [e]; decide) (by rw [e]; decide), .inl (mk (by rw [e]; decide))⟩
  · exact .inr ⟨no (by rw [e]; decide) (by rw [e]; decide), .inl (mk (by rw [e]; decide))⟩
  · exact .inr ⟨no (by rw [e]; decide) (by rw [e]; decide), .inr (mk (by rw [e]; decide))⟩
  · exact .inr ⟨no (by rw [e]; decide) (by rw [e]; decide), .inr (mk (by rw [e]; decide))⟩
  · exact .inl (mk (by rw [e]; decide))

theorem Kin.downed {k : Foe} {q : Kin} {r : Ram} (h : Has (q.cells k) r) (n : q ≠ .live) : Downed k r := by
  cases q
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact absurd rfl n
  · exact .inr (.inr (.inr h))
theorem Walker.kin {m : Nat} {k : Foe} {r : Ram} (w : Walker m r k) : ∃ q : Kin, Has (q.cells k) r ∧ (Downed k r → q ≠ .live) := by
  by_cases d : Downed k r
  · rcases d with d | d | d | d
    · exact ⟨.off, d, fun _ => by decide⟩
    · exact ⟨.flag, d, fun _ => by decide⟩
    · exact ⟨.dead, d, fun _ => by decide⟩
    · exact ⟨.flat, d, fun _ => by decide⟩
  · cases w with
    | off h => exact ⟨.off, h, fun _ => by decide⟩
    | flag h => exact ⟨.flag, h, fun _ => by decide⟩
    | dead h => exact ⟨.dead, h, fun _ => by decide⟩
    | live h _ => exact ⟨.live, h, fun e => absurd e d⟩
theorem Walker.alike {m : Nat} {k : Foe} {r r' : Ram} (w : Walker m r k) (e : ∀ a ∈ placeOf k, r' a = r a) {q p : Kin} (h : Has (q.cells k) r)
    (h' : Has (p.cells k) r') (l : p = .live ∨ p = .flat → q = .live ∨ q = .flat) : Walker m r' k := by
  refine w.of e ?_
  have lv {r : Ram} {q : Kin} (h : Has (q.cells k) r) (l : q = .live ∨ q = .flat) : Has (liveC k) r := by
    rcases l with rfl | rfl
    · exact h
    · exact live_flat h
  cases p with
  | off => exact .inl h'
  | flag => exact .inr (.inl h')
  | dead => exact .inr (.inr (.inl h'))
  | live => exact .inr (.inr (.inr ⟨h', lv h (l (.inl rfl))⟩))
  | flat => exact .inr (.inr (.inr ⟨live_flat h', lv h (l (.inr rfl))⟩))

theorem Downed.same {k : Foe} {r r' : Ram} (h : Downed k r) (e : ∀ a ∈ wholeOf k, r' a = r a) : Downed k r' := by
  have sub {l : Cells} (hl : ∀ d ∈ l, d.1 ∈ wholeOf k) (h : Has l r) : Has l r' := h.same fun d hd => e _ (hl d hd)
  rcases h with h | h | h | h
  · exact .inl (sub (by simp [offC, wholeOf]) h)
  · exact .inr (.inl (sub (by simp [flagC, wholeOf]) h))
  · exact .inr (.inr (.inl (sub (by simp [deadC, wholeOf]) h)))
  · exact .inr (.inr (.inr (sub (by simp [Smb.Level.Surface.Falling.flatC, wholeOf]) h)))

/-! ## Within the turn -/

/-- At `pc` in slot `k`'s turn: what is kept since `r`, his cells apart. -/
structure Mid (pc : UInt16) (k : Foe) (r : Ram) (c : Plan.Core) : Prop where
  here : Here pc 0xF7 (.set [k.x]) c
  tl : Has (missTail k) c.p.ram
  kept : ∀ a ∈ turnStack ++ looks ++ placeOf k, c.p.ram a = r a
  one : k = 0 → ∀ a ∈ wholeOf 1, c.p.ram a = r a
  other : ∀ m, Walker m r (1 - k) → Walker m c.p.ram (1 - k)
  down : Downed (1 - k) r → Downed (1 - k) c.p.ram

theorem Mid.trans {pc pc' : UInt16} {k : Foe} {r : Ram} {c c' : Plan.Core} (h : Mid pc k r c) (g : Mid pc' k c.p.ram c') : Mid pc' k r c' :=
  ⟨g.here, g.tl, fun a ha => (g.kept a ha).trans (h.kept a ha), fun e a ha => (g.one e a ha).trans (h.one e a ha), fun m w => g.other m (h.other m w),
    fun d => g.down (h.down d)⟩

theorem one_whole {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) (e : k = 0) : wholeOf 1 = wholeOf (1 - k) := by subst e; rfl

theorem Mid.whole {pc : UInt16} {k : Foe} {r : Ram} {c : Plan.Core} (h : Here pc 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram)
    (kept : ∀ a ∈ turnStack ++ looks ++ placeOf k, c.p.ram a = r a) (o : ∀ a ∈ wholeOf (1 - k), c.p.ram a = r a) : Mid pc k r c :=
  ⟨h, t, kept, fun e => by subst e; exact o, fun _ w => w.same o, fun d => Downed.same d o⟩

theorem miss_step {hints : String} {k : Foe} {pc e : UInt16} {kept : List UInt16} {pre : Cells} {posts : List Cells}
    (hp : late.familiesOk hints (.set [k.x]) pc e 0xF7 (famOf kept [tailCase (missTail k) pre posts]) = true) (low : kept.all (· < 0x800) = true)
    {c : Plan.Core} (h : Here pc 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram) (p : Has pre c.p.ram) :
    Thru late.spec V c fun c' => Here e 0xF7 (.set [k.x]) c' ∧ Has (missTail k) c'.p.ram ∧ (∃ l ∈ posts, Has l c'.p.ram) ∧ ∀ a ∈ kept, c'.p.ram a = c.p.ram a := by
  refine (across hp low (List.mem_singleton.2 rfl) h (p.app t).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact ⟨h', post.right, ⟨l', hl', post.left⟩, same⟩

theorem near_all {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) : nearAll k = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact near0
  · exact near1

theorem near_by {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {q : Cells} (hq : q ∈ [walkC k, halfC k, flatC k]) {c : Plan.Core} (h : Here 0xC8E0 0xF7 (.set [k.x]) c)
    (t : Has (missTail k) c.p.ram) (z : c.p.ram 0x0E = 8) (l : Has q c.p.ram) : Thru late.spec V c fun c' => Mid 0xC8F1 k c.p.ram c' ∧
      (∀ a ∈ his, c'.p.ram a = c.p.ram a) ∧ (Has (goneC k ++ unseenC k) c'.p.ram ∨ Has q c'.p.ram) := by
  obtain ⟨b, e⟩ := highs_all (c.p.ram (Foe.high k))
  have hb : Has [(Foe.high k, highs b)] c.p.ram := fun d hd => by rw [List.mem_singleton.1 hd]; exact e
  have hp := List.all_eq_true.1 (List.all_eq_true.1 (near_all hk) q hq) b (three b)
  refine (miss_step hp (low_ofs (ks := [0, 1]) (l := fun k => his ++ turnStack ++ looks ++ placeOf k ++ wholeOf (1 - k)) (by native_decide) hk) h t
    (((ctrl_has z).app hb).app l)).mono ?_
  rintro c' ⟨h', t', ⟨l', hl', post⟩, same⟩
  have s {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a => (his ++ turnStack ++ looks ++ placeOf k ++ wholeOf (1 - k)).contains a) = true) :
      ∀ a ∈ l k, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (m := fun k => his ++ turnStack ++ looks ++ placeOf k ++ wholeOf (1 - k)) hl hk ha)
  refine ⟨Mid.whole h' t' (s (l := fun k => turnStack ++ looks ++ placeOf k) (by native_decide)) (s (l := fun k => wholeOf (1 - k)) (by native_decide)),
    s (l := fun _ => his) (by native_decide), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with rfl | rfl
  · exact .inl post
  · exact .inr post

theorem meet_all (q : Kin) : ∃ hints, meetAll hints 1 (q.cells 0) = true := by
  cases q
  · exact ⟨_, meet1_off⟩
  · exact ⟨_, meet1_flag⟩
  · exact ⟨_, meet1_dead⟩
  · exact ⟨_, meet1_live⟩
  · exact ⟨_, meet1_flat⟩

theorem meet_step {hints : String} {k : Foe} {q C : Cells} {posts : List Cells} (hp : meetOk hints k q C posts = true) (hk : k ∈ ([0, 1] : List Foe))
    {c : Plan.Core} (h : Here 0xC8F1 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram) (l : Has q c.p.ram) (o : Has C c.p.ram)
    (ot : ∀ r' : Ram, (∀ a ∈ otherKept k, r' a = c.p.ram a) → Has C r' → (k = 0 → ∀ a ∈ wholeOf 1, r' a = c.p.ram a) ∧
      (∀ m, Walker m c.p.ram (1 - k) → Walker m r' (1 - k)) ∧ (Downed (1 - k) c.p.ram → Downed (1 - k) r')) :
    Thru late.spec V c fun c' => Mid 0xC8F7 k c.p.ram c' ∧ (∀ a ∈ his, c'.p.ram a = c.p.ram a) ∧ ∃ l ∈ posts, Has l c'.p.ram := by
  refine (miss_step hp (low_ofs (ks := [0, 1]) (l := meets) (by native_decide) hk) h t (l.app o)).mono ?_
  rintro c' ⟨h', t', ⟨l', hl', post⟩, same⟩
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
  have s {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a => (meets k).contains a) = true) :
      ∀ a ∈ l k, c'.p.ram a = c.p.ram a := fun a ha => same a (mem_ofs (m := meets) hl hk ha)
  obtain ⟨o1, o2, o3⟩ := ot _ (s (l := otherKept) (by native_decide)) post.right
  exact ⟨⟨h', t', s (l := fun k => turnStack ++ looks ++ placeOf k) (by native_decide), o1, o2, o3⟩, s (l := fun _ => his) (by native_decide), l0, hl0, post.left⟩

/-- **To the collision call** (`$C8F7`): his cells are as they were; the slot is empty and out of sight, defeated, or live; and it walks only if it was not
flat before. -/
theorem to_touch {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {j : Nat} {c : Plan.Core} (h : Here 0xC8E0 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram)
    (z : c.p.ram 0x0E = 8) (l : Has (liveC k) c.p.ram) (o : Walker j c.p.ram (1 - k)) : Thru late.spec V c fun c' => Mid 0xC8F7 k c.p.ram c' ∧
      (∀ a ∈ his, c'.p.ram a = c.p.ram a) ∧ (Has (offC k ++ unseenC k) c'.p.ram ∨ Has (deadC k) c'.p.ram ∨ Has (restC k) c'.p.ram ∨
        (Has (walkC k) c'.p.ram ∧ ¬ Downed k c.p.ram)) := by
  obtain ⟨q, hq, lq, nd⟩ : ∃ q ∈ [walkC k, halfC k, flatC k], Has q c.p.ram ∧ (q = flatC k ∨ (q ∈ [walkC k, halfC k] ∧ ¬ Downed k c.p.ram)) := by
    rcases part_live l with l | ⟨n, l | l⟩
    · exact ⟨_, by simp, l, .inl rfl⟩
    · exact ⟨_, by simp, l, .inr ⟨by simp, n⟩⟩
    · exact ⟨_, by simp, l, .inr ⟨by simp, n⟩⟩
  refine (near_by hk hq h t z lq).bind fun c1 ⟨M, s1, w1⟩ => ?_
  obtain ⟨hints, C, hC, oC, ot⟩ : ∃ hints C, meetAll hints k C = true ∧ Has C c1.p.ram ∧ ∀ r' : Ram, (∀ a ∈ otherKept k, r' a = c1.p.ram a) → Has C r' →
      (k = 0 → ∀ a ∈ wholeOf 1, r' a = c1.p.ram a) ∧ (∀ m, Walker m c1.p.ram (1 - k) → Walker m r' (1 - k)) ∧ (Downed (1 - k) c1.p.ram → Downed (1 - k) r') := by
    have o1 := M.other j o
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, [], meet0, fun _ h => absurd h List.not_mem_nil, fun r' e _ => ⟨fun _ => e, fun _ w => Walker.same (k := 1) w e, fun d => Downed.same (k := 1) d e⟩⟩
    · obtain ⟨q, hq, n⟩ := Walker.kin (k := 0) o1
      obtain ⟨hints, hp⟩ := meet_all q
      exact ⟨hints, _, hp, hq, fun r' e hr => ⟨fun e => absurd e (by decide), fun _ w => Walker.alike (k := 0) w (fun a ha => e a (List.mem_append_right _ ha)) hq hr id,
        fun d => Kin.downed (k := 0) hr (n d)⟩⟩
  unfold meetAll at hC
  simp only [Bool.and_eq_true] at hC
  obtain ⟨⟨m1, m2⟩, m3⟩ := hC
  have fin {posts : List Cells} {q : Cells} (hp : meetOk hints k q C posts = true) (l : Has q c1.p.ram)
      (f : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC k ++ unseenC k) r' ∨ Has (deadC k) r' ∨ Has (restC k) r' ∨ (Has (walkC k) r' ∧ ¬ Downed k c.p.ram)) :
      Thru late.spec V c1 fun c' => Mid 0xC8F7 k c.p.ram c' ∧ (∀ a ∈ his, c'.p.ram a = c.p.ram a) ∧ (Has (offC k ++ unseenC k) c'.p.ram ∨ Has (deadC k) c'.p.ram ∨
        Has (restC k) c'.p.ram ∨ (Has (walkC k) c'.p.ram ∧ ¬ Downed k c.p.ram)) :=
    (meet_step hp hk M.here M.tl l oC ot).mono fun c' ⟨M', s', l', hl', p⟩ => ⟨M.trans M', fun a ha => (s' a ha).trans (s1 a ha), f l' hl' _ p⟩
  rcases w1 with w1 | w1
  · exact fin m1 w1 (by simp only [List.forall_mem_singleton]; exact fun _ => .inl)
  · rcases nd with rfl | ⟨hm, nd⟩
    · exact fin m2 w1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun _ h => .inr (.inr (.inl h)), fun _ h => .inr (.inl h)⟩)
    · exact fin (List.all_eq_true.1 m3 q hm) w1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun _ h => .inr (.inr (.inr ⟨h, nd⟩)), fun _ h => .inr (.inr (.inl h)), fun _ h => .inr (.inl h)⟩)

/-! ## The collision -/

/-- Behind the call: nothing happened to him, or he is out of control; or a stomp, and the goomba is flat. `N`: what is known where a stomp is possible. -/
def Met (N : Prop) (k : Foe) (r r' : Ram) : Prop := ((Out r' ∨ ∀ a ∈ his, r' a = r a) ∧ (Has (offC k) r' ∨ Has (deadC k) r' ∨ Has (liveC k) r')) ∨
  (N ∧ Struck r r' ∧ Has (flatC k ++ freshT k) r')

theorem beyond_mid {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {r : Ram} {c : Plan.Core} (h : Here 0xC8FA 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram)
    (s : ∀ a ∈ beyond k, c.p.ram a = r a) : Mid 0xC8FA k r c :=
  Mid.whole h t (fun a ha => s a (mem_ofs (ks := [0, 1]) (l := fun k => turnStack ++ looks ++ placeOf k) (m := beyond) (by native_decide) hk ha))
    fun a ha => s a (mem_ofs (ks := [0, 1]) (l := fun k => wholeOf (1 - k)) (m := beyond) (by native_decide) hk ha)

theorem before_still {k : Foe} {r r' : Ram} (s : (before k).Still r r') : (Out r' ∨ ∀ a ∈ his, r' a = r a) ∧ ∀ a ∈ beyond k, r' a = r a := by
  refine ⟨?_, fun a ha => s.1 a (List.mem_append_right _ ha)⟩
  rcases s.2 (0x0E, outV) (List.mem_singleton.2 rfl) with e | e
  · refine .inr fun a ha => ?_
    by_cases z : a = 0x0E
    · subst z; exact e
    · exact s.1 a (List.mem_append_left _ (List.mem_filter.2 ⟨ha, by simpa using z⟩))
  · exact .inl e

/-- A goomba that walks, as its check says. -/
theorem walk_trip {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {w : Way} {js : List (Station late)} (hp : walkOk k w js = true) (hj : ∀ j ∈ js, j.1 = .opt ∧ ∀ r, j.2.1.need r)
    {c : Plan.Core} (h : Here 0xC8F7 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram) (l : Has (walkC k) c.p.ram) (y : Has w.cells c.p.ram) :
    Thru late.spec V c fun c' => Here 0xC8FA 0xF7 (.set [k.x]) c' ∧ Has (missTail k) c'.p.ram ∧ Trip false true (before k) (effs2 js) c.p.ram c'.p.ram ∧
      (Has (walkC k) c'.p.ram ∨ Has (flatC k ++ freshT k) c'.p.ram ∨ Has (deadC k) c'.p.ram) := by
  have pre : Has ((backC ++ (walkC k ++ w.cells)) ++ turnC k) c.p.ram := ((t.left).app (l.app y)).app t.right
  refine (Area.trip late_limits (Area.routine late_loader) js _ _ _ _ hp (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (h.fit pre.sort) (Needs2.trivial (fun j h => (hj j h).2) _)).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t =>
    refine (t.not_whole fun s hs e => ?_).elim
    obtain ⟨j, h, rfl⟩ := List.mem_map.1 hs
    rw [(hj j h).1] at e; cases e
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, f⟩ := box
    have pl := List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => plain ((backC ++ walkC k) ++ turnC k) &&
      (plain ((backC ++ (flatC k ++ freshT k)) ++ turnC k) && plain ((backC ++ deadC k) ++ turnC k))) = true) k hk
    simp only [Bool.and_eq_true] at pl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 := h2.unsort pl.1
      exact ⟨h1, h2.left.left.app h2.right, t, .inl h2.left.right⟩
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 := h2.unsort pl.2.1
      exact ⟨h1, h2.left.left.app h2.right, t, .inr (.inl h2.left.right)⟩
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 := h2.unsort pl.2.2
      exact ⟨h1, h2.left.left.app h2.right, t, .inr (.inr h2.left.right)⟩

theorem met_live {k : Foe} {r : Ram} (h : Has (walkC k) r ∨ Has (flatC k ++ freshT k) r ∨ Has (deadC k) r) : Has (offC k) r ∨ Has (deadC k) r ∨ Has (liveC k) r := by
  rcases h with h | h | h
  · exact .inr (.inr (live_walk h))
  · exact .inr (.inr (live_flat h.left))
  · exact .inr (.inl h)

theorem leaves_by {N : Prop} {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {w : Way} (hp : walkOk k w (leaves (away (beyond k))) = true)
    {c : Plan.Core} (h : Here 0xC8F7 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram) (l : Has (walkC k) c.p.ram) (y : Has w.cells c.p.ram) :
    Thru late.spec V c fun c' => Mid 0xC8FA k c.p.ram c' ∧ Met N k c.p.ram c'.p.ram := by
  refine (walk_trip hk hp (fun j hj => by
    simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact ⟨rfl, fun _ => True.intro⟩) h t l y).mono ?_
  rintro c' ⟨h', t', tr, cl⟩
  rcases leave_trip (B := beyond k) (List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => (beyond k).all fun a =>
      decide (a < 0x800) && !inRanges outW a) = true) k hk) 2 (fun a ha => List.mem_append_right _ ha) tr with s | ⟨o, s⟩
  · obtain ⟨s1, s2⟩ := before_still s
    exact ⟨beyond_mid hk h' t' s2, .inl ⟨s1, met_live cl⟩⟩
  · exact ⟨beyond_mid hk h' t' s, .inl ⟨.inl o, met_live cl⟩⟩

/-- What a stomp does. -/
theorem stomp_did {k : Foe} {r r' : Ram} (d : Did (stompFam k) r r') : r' 0x791 = r 0x791 + 1 ∧ Has (stomped k) r' ∧ ∀ a, a < 0x800 → inRanges (stompW k) a = false → r' a = r a := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := d
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hq
  obtain rfl := List.mem_singleton.1 hl
  have e : r 0x791 = v := by simpa [VS.mem] using pre (0x791, .set [v]) (List.mem_singleton.2 rfl)
  have e' : r' 0x791 = v + 1 := by simpa [VS.mem] using post (0x791, .set [v + 1]) List.mem_cons_self
  exact ⟨by rw [e', e], fun d hd => post d (List.mem_cons_of_mem _ hd), same⟩

theorem stompJ_opt {k : Foe} : ∀ j ∈ stomps k, j.1 = .opt ∧ ∀ r, j.2.1.need r := by
  intro j hj
  rw [List.mem_singleton.1 hj]
  refine ⟨rfl, fun r => ?_⟩
  show (stompJ k).need r
  unfold stompJ
  split <;> exact True.intro
theorem stompJ_eff {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) : (stompJ k).eff = Did (stompFam k) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> rfl

theorem stomps_by {N : Prop} (nd : N) {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {w : Way} (hp : walkOk k w (stomps k) = true)
    {c : Plan.Core} (h : Here 0xC8F7 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram) (l : Has (walkC k) c.p.ram) (y : Has w.cells c.p.ram)
    (dn : (c.p.ram 0x791 = 0 ∧ 1 ≤ c.p.ram 0x9F ∧ c.p.ram 0x9F < 0x80) ∨ (c.p.ram 0x791 = 1 ∧ c.p.ram 0x9F = 0xFC)) :
    Thru late.spec V c fun c' => Mid 0xC8FA k c.p.ram c' ∧ Met N k c.p.ram c'.p.ram := by
  refine (walk_trip hk hp stompJ_opt h t l y).mono ?_
  rintro c' ⟨h', t', tr, cl⟩
  rcases (show Trip false true (before k) [(.opt, (stompJ k).eff, behind k)] c.p.ram c'.p.ram from tr).opt with ⟨_, s⟩ | ⟨a, b, s, d, ⟨_, s'⟩⟩
  · obtain ⟨s1, s2⟩ := before_still s
    exact ⟨beyond_mid hk h' t' s2, .inl ⟨s1, met_live cl⟩⟩
  · obtain ⟨s1, s2⟩ := before_still s
    rw [stompJ_eff hk] at d
    obtain ⟨d1, d2, d3⟩ := stomp_did d
    have out {l : Foe → List UInt16} (hl : ([0, 1] : List Foe).all (fun k => (l k).all fun a => decide (a < 0x800) && !inRanges (stompW k) a) = true) :
        ∀ i ∈ l k, b i = a i := fun i hi => by
      have := List.all_eq_true.1 (List.all_eq_true.1 hl k hk) i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact d3 i this.1 this.2
    have be {i : UInt16} (hi : i ∈ his) : c'.p.ram i = b i := s'.1 i (List.mem_append_left _ (List.mem_append_left _ hi))
    refine ⟨beyond_mid hk h' t' fun i hi => ((s'.1 i (List.mem_append_left _ (List.mem_append_right _ hi))).trans (out (l := beyond) (by native_decide) i hi)).trans (s2 i hi), ?_⟩
    have cs : ∀ d ∈ (k.state, VS.set [4]) :: freshT k, d.2.mem (c'.p.ram d.1) = true := fun d hd => by
      have : d.1 ∈ [k.state, timerOf k] := by
        simp only [freshT, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> simp
      rw [s'.1 d.1 (List.mem_append_right _ this)]
      exact d2 d (List.mem_cons_of_mem _ hd)
    have st4 : c'.p.ram k.state = 4 := by simpa [VS.mem] using cs _ List.mem_cons_self
    have fl : Has (flatC k ++ freshT k) c'.p.ram := by
      rcases cl with g | g | g
      · have := g (k.state, .set [0, 1]) (by simp [walkC])
        simp only [st4] at this; exact absurd this (by decide)
      · exact g
      · have := g (k.state, .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]) (by simp [deadC])
        simp only [st4] at this; exact absurd this (by decide)
    rcases s1 with o | s1
    · refine .inl ⟨.inl (o.of (.inl ?_)), .inr (.inr (live_flat fl.left))⟩
      exact (be (by decide)).trans (out (l := fun _ => [0x0E]) (by native_decide) _ (by simp))
    · refine .inr ⟨nd, ⟨fun i hi => ((be (mem_of (by native_decide) hi)).trans (out (l := fun _ => rest) (by native_decide) i hi)).trans (s1 i (mem_of (by native_decide) hi)), ?_, ?_, dn⟩, fl⟩
      · rw [be (by decide)]; simpa [VS.mem] using d2 (0x9F, .set [0xFC]) List.mem_cons_self
      · rw [be (by decide), d1, s1 _ (by decide)]

/-- **The collision call**, whatever the slot holds by then and wherever the two are. -/
theorem touch_by {N : Prop} {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {c : Plan.Core} (h : Here 0xC8F7 0xF7 (.set [k.x]) c) (t : Has (missTail k) c.p.ram) (z : c.p.ram 0x0E = 8)
    (l : Has (offC k ++ unseenC k) c.p.ram ∨ Has (deadC k) c.p.ram ∨ Has (restC k) c.p.ram ∨
      (Has (walkC k) c.p.ram ∧ (c.p.ram 0x791 = 0 ∨ (c.p.ram 0x791 = 1 ∧ c.p.ram 0x9F = 0xFC)) ∧ N)) :
    Thru late.spec V c fun c' => Mid 0xC8FA k c.p.ram c' ∧ Met N k c.p.ram c'.p.ram := by
  have idle {q : Cells} {posts : List Cells} (hp : idleOk k q posts = true) (l : Has q c.p.ram)
      (f : ∀ l ∈ posts, ∀ r', Has l r' → Has (offC k) r' ∨ Has (deadC k) r' ∨ Has (liveC k) r') :
      Thru late.spec V c fun c' => Mid 0xC8FA k c.p.ram c' ∧ Met N k c.p.ram c'.p.ram :=
    (miss_step hp (low_ofs (ks := [0, 1]) (l := fun k => his ++ beyond k) (by native_decide) hk) h t ((ctrl_has z).app l)).mono fun c' ⟨h', t', ⟨l', hl', p⟩, s⟩ =>
      ⟨beyond_mid hk h' t' fun a ha => s a (List.mem_append_right _ ha), .inl ⟨.inr fun a ha => s a (List.mem_append_left _ ha), f l' hl' _ p⟩⟩
  rcases l with l | l | l | ⟨l, q, nd⟩
  · exact idle (List.all_eq_true.1 touch_gone k hk) l (by simp only [List.forall_mem_singleton]; exact fun _ => .inl)
  · exact idle (List.all_eq_true.1 touch_dead k hk) l (by simp only [List.forall_mem_singleton]; exact fun _ h => .inr (.inl h))
  · exact idle (List.all_eq_true.1 touch_rest k hk) l (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨fun _ h => .inr (.inr (live_rest h)), fun _ h => .inr (.inl h)⟩)
  · have cs {v u : VS} (e1 : v.mem (c.p.ram 0x9F) = true) (e2 : u.mem (c.p.ram 0x791) = true) : Has [(0x0E, .set [8]), (0x9F, v), (0x791, u)] c.p.ram := by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, z]
      · exact e1
      · exact e2
    rcases q with q | ⟨q, v⟩
    · have q' : (VS.set [0]).mem (c.p.ram 0x791) = true := by simp [VS.mem, q]
      by_cases v0 : c.p.ram 0x9F = 0
      · exact leaves_by hk (List.all_eq_true.1 walk_flat k hk) h t l (cs (by simp [VS.mem, v0]) q')
      · by_cases v1 : 0x80 ≤ c.p.ram 0x9F
        · exact leaves_by hk (List.all_eq_true.1 walk_up k hk) h t l (cs (mem_bytes.2 (by simpa using v1)) q')
        · have v2 : 1 ≤ c.p.ram 0x9F ∧ c.p.ram 0x9F < 0x80 := by
            generalize c.p.ram 0x9F = u at *; bv_decide
          exact stomps_by nd hk (List.all_eq_true.1 walk_down k hk) h t l (cs (mem_bytes.2 (by simpa using v2)) q') (.inl ⟨q, v2⟩)
    · exact stomps_by nd hk (List.all_eq_true.1 walk_twice k hk) h t l (cs (by simp [VS.mem, v]) (by simp [VS.mem, q])) (.inr ⟨q, v⟩)

/-! ## The turn from `$C8E0` on -/

/-- Slot `k`'s turn is over; `n` movements before it. -/
structure Turned (k : Foe) (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAF08 0xF9 (.set [k.x]) c
  tl : Has (turnC k) c.p.ram
  self : Walker (n + 1) c.p.ram k
  one : k = 0 → ∀ a ∈ wholeOf 1, c.p.ram a = r a
  other : ∀ m, Walker m r (1 - k) → Walker m c.p.ram (1 - k)
  kept : ∀ a ∈ saved ++ looks, c.p.ram a = r a
  fate : Fate k r c.p.ram

theorem saved_turn {a : UInt16} (h : a ∈ saved) : a ∈ turnStack := by revert a; decide

theorem Struck.congr {r r1 r2 r3 : Ram} (h : Struck r1 r2) (e : ∀ a ∈ his, r1 a = r a) (e' : ∀ a ∈ his, r3 a = r2 a) : Struck r r3 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have w {a : UInt16} (ha : a ∈ rest) : a ∈ his := mem_of (by native_decide) ha
  exact ⟨fun a ha => ((e' a (w ha)).trans (h1 a ha)).trans (e a (w ha)), (e' _ (by decide)).trans h2, by rw [e' _ (by decide), h3, e _ (by decide)],
    by rw [← e 0x791 (by decide), ← e 0x9F (by decide)]; exact h4⟩

/-- From behind the call on, but for a goomba just stomped. -/
theorem rest_turn {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} (hn : n ≤ 5000) {r : Ram} {c2 : Plan.Core} (h : Here 0xC8FA 0xF7 (.set [k.x]) c2)
    (t : Has (missTail k) c2.p.ram) (kept : ∀ a ∈ turnStack ++ looks ++ placeOf k, c2.p.ram a = r a) (one : k = 0 → ∀ a ∈ wholeOf 1, c2.p.ram a = r a)
    (other : ∀ m, Walker m r (1 - k) → Walker m c2.p.ram (1 - k)) (cl : Has (offC k) c2.p.ram ∨ Has (deadC k) c2.p.ram ∨ Has (liveC k) c2.p.ram)
    (p2 : Strolled n c2.p.ram k) (f : Out c2.p.ram ∨ ∀ a ∈ his, c2.p.ram a = r a) : Thru late.spec V c2 (Turned k n r) := by
  refine (rest_by hk hn h t.left t.right (cl.imp_right (·.imp_right fun l => ⟨l, p2⟩))).mono ?_
  rintro c3 ⟨h3, t3, w3, k3, s3⟩
  have hs : ∀ a ∈ his, c3.p.ram a = c2.p.ram a := fun a ha => k3 a (List.mem_append_left _ ha)
  have wh : ∀ a ∈ wholeOf (1 - k), c3.p.ram a = c2.p.ram a := fun a ha => k3 a (List.mem_append_right _ (List.mem_append_right _ ha))
  refine ⟨h3, t3, w3, fun e a ha => (wh a (by subst e; exact ha)).trans (one e a ha), fun m w => (other m w).same wh, fun a ha => ?_, ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact (s3 a ha).trans (kept a (List.mem_append_left _ (List.mem_append_left _ (saved_turn ha))))
    · exact (k3 a (List.mem_append_right _ (List.mem_append_left _ ha))).trans (kept a (List.mem_append_left _ (List.mem_append_right _ ha)))
  · exact f.elim (fun f => .inl (f.of (.inl (hs _ (by decide))))) fun f => .inr (.inl fun a ha => (hs a ha).trans (f a ha))

theorem live_by {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n j : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xC8E0 0xF7 (.set [k.x]) c)
    (t : Has (missTail k) c.p.ram) (z : c.p.ram 0x0E = 8) (l : Has (liveC k) c.p.ram) (p : Strolled n c.p.ram k) (o : Walker j c.p.ram (1 - k))
    (q : c.p.ram 0x791 = 0 ∨ (c.p.ram 0x791 = 1 ∧ c.p.ram 0x9F = 0xFC) ∨ Downed k c.p.ram) : Thru late.spec V c (Turned k n c.p.ram) := by
  refine (to_touch hk h t z l o).bind fun c1 ⟨M1, s1, l1⟩ => ?_
  have q1 (nd : ¬ Downed k c.p.ram) : c1.p.ram 0x791 = 0 ∨ (c1.p.ram 0x791 = 1 ∧ c1.p.ram 0x9F = 0xFC) := by
    rw [s1 0x791 (by decide), s1 0x9F (by decide)]
    exact q.imp_right fun q => q.resolve_right nd
  refine (touch_by hk M1.here M1.tl ((s1 _ (by decide)).trans z) (l1.imp_right (·.imp_right (·.imp_right fun ⟨w, nd⟩ => ⟨w, q1 nd, nd⟩)))).bind fun c2 ⟨M2, met⟩ => ?_
  have M := M1.trans M2
  have p2 : Strolled n c2.p.ram k := p.same fun a ha => M.kept a (List.mem_append_right _ ha)
  rcases met with ⟨f, cl⟩ | ⟨nd, st, fl⟩
  · exact rest_turn hk hn M.here M.tl M.kept M.one M.other cl p2 (f.imp_right fun f a ha => (f a ha).trans (s1 a ha))
  · refine (fresh_by hk M.here M.tl.left M.tl.right fl).mono ?_
    rintro c3 ⟨h3, t3, w3, k3, s3⟩
    have k3 {l : Foe → List UInt16} (hl : (([0, 1] : List Foe).all fun k => (l k).all fun a => (freshFollow k).held.contains a) = true) :
        ∀ a ∈ l k, c3.p.ram a = c2.p.ram a := fun a ha => k3 a (mem_ofs (m := fun k => (freshFollow k).held) hl hk ha)
    have wh := k3 (l := fun k => wholeOf (1 - k)) (by native_decide)
    have p3 := p2.same (k3 (l := placeOf) (by native_decide))
    refine ⟨h3, t3, ?_, fun e a ha => (wh a (by subst e; exact ha)).trans (M.one e a ha), fun m w => (M.other m w).same wh, fun a ha => ?_, ?_⟩
    · exact w3.elim (fun w => .live (live_flat w) ⟨by have := p3.low; omega, by have := p3.high; omega⟩) .off
    · rcases List.mem_append.1 ha with ha | ha
      · exact (s3 a ha).trans (M.kept a (List.mem_append_left _ (List.mem_append_left _ (saved_turn ha))))
      · exact (k3 (l := fun _ => looks) (by native_decide) a ha).trans (M.kept a (List.mem_append_left _ (List.mem_append_right _ ha)))
    · exact .inr (.inr ⟨nd, st.congr s1 (k3 (l := fun _ => his) (by native_decide)), w3.elim (fun w => .inr (.inr (.inr w))) .inl, fun d => Downed.same (M.down d) wh⟩)

#print axioms live_by
end Smb.Level.Surface.Hits
