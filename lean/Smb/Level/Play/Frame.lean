import Smb.Level.Play.Sinks

/-!
# Any frame

`Area.Checks.frame`: from `Before F n` with the loader and the screen in their bounds, a run of the handler goes well and leads
to `Before F (n + 1)`. The cases are those of `Checks`: which routine runs for Mario, how far the timer `$747` is, whether a
change of size has begun and whether its count moves in this frame. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX)

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N n b l : Nat}

/-- What a frame leads to. -/
def Next (w : Prop) (A : Area) (F : Nat → X → Nat → Prop) (s0 n b l : Nat) (r : Ram) : Prop := Before F (n + 1) r ∧ Truck w A.listEnd (b + 3) s0 (l + 3) r

/-- A frame from its head and its tail. -/
theorem Area.Checks.step (K : A.Checks k) {st : Cells} {last : List Box} {m1 m2 : Follow} {js1 js2 : List (Station A)} {P Q : Ram → Prop}
    {B L : Nat} (head : k.head st last m1 js1) (tail : k.tail last m2 js2) (w : (m1.cells ++ st.map (·.1)).all allCells.contains = true)
    {c : Plan.Core} (he : Entry A.Between c) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (n1 : Needs2 m1 js1 c.p.ram)
    (p1 : ∀ r', Trip true false m1 (effs2 js1) c.p.ram r' → P r')
    (H : ∀ s, Knows last s → Trip false true m1 (effs2 js1) c.p.ram s → Truck k.watch A.listEnd B s0 L s ∧ Q s)
    (hN : ∀ s, Truck k.watch A.listEnd B s0 L s → Needs2 m2 js2 s)
    (E : ∀ s r', Knows last s → Trip true true m2 (effs2 js2) s r' → Truck k.watch A.listEnd B s0 L s → Q s → P r')
    (k1 : Keeping m1 js1) (k2 : Keeping m2 js2) (sk : Sinks c.p.ram) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Entry (fun r => A.Between r ∧ P r ∧ Sinks r) c' := by
  have kd : A.Kinds allCells st (0xAEF6, last) m1 js1 m2 js2 := ⟨K.start, K.gate, head, tail, w, K.ext, K.low⟩
  obtain ⟨h1, h2⟩ := kd.route he hst n1 fun s _ kn t => hN s (H s kn t).1
  refine ⟨h1, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := h2 m c' t
  refine ⟨m1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with h | ⟨s, kn, t1, t2⟩
  · exact ⟨p1 _ h, k1.trip h sk⟩
  · exact ⟨E s _ kn t2 (H s kn t1).1 (H s kn t1).2, k2.trip t2 (k1.trip t1 sk)⟩

/-- A paused frame. -/
theorem paused (R : Runner k.lane N F) (hn : n < N) {r r' : Ram} (h : waiting.Still r r') (B : Before F n r) (T : Truck k.watch A.listEnd b s0 l r) :
    Next k.watch A F s0 n b l r' := by
  have q := waiting_quiet h
  exact ⟨(B.drift q.drift (fun a ha => q.keep a (by revert a; decide)) (.inr (q.keep _ (by decide))) (.inr (.inl (q.keep _ (by decide)))) (.inl (q.keep _ (by decide)))).later R hn,
    (T.congr q.load).mono (by omega) (Nat.le_refl _) (by omega)⟩

theorem frozen_needs {m : Follow} {r : Ram} : Needs2 waiting (k.frozen m) r := Needs2.trivial (fun j hj x => by
  simp only [Area.Kit.frozen, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> trivial) r

theorem dies_needs {r : Ram} : Needs2 dying k.dies r := Needs2.trivial (fun j hj x => by
  simp only [Area.Kit.dies, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> trivial) r

theorem due_cases (u : UInt8) : due4 u = true ∨ ago4 u = true := by unfold ago4; cases due4 u <;> simp

theorem engine_of {s : Ram} {ds : List UInt8} (hd : ∀ v ∈ ds, v = 3) (h : s 0x0E ∈ ds ++ [6, 8]) : Down s ∨ s 0x0E = 8 := by
  rcases List.mem_append.1 h with h | h
  · exact .inl (.inr (hd _ h))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.imp .inl id

/-- `lastAnim`, `lastSize`, …: what they say of the cells used here. -/
theorem size_ago {s : Ram} {ds : List UInt8} (h : Knows (lastSize ds) s) : s 9 &&& 3 ≠ 0 := by
  have := (knows_tail h).2 (9, bytes fun u => !fourth u) (by simp)
  have := mem_bytes.1 this
  simpa [fourth] using this
theorem still_zero {s : Ram} {ds : List UInt8} (h : Knows (lastStill ds) s) : s 0x70B = 0 := by
  have := (knows_tail h).2 (0x70B, .set [0]) (by simp)
  simpa [VS.mem] using this
theorem back_zero {s : Ram} {ds : List UInt8} (hd : ∀ v ∈ ds, v = 3) (h : Knows (lastBack ds) s) : s 0x747 = 0 ∧ (Down s ∨ s 0x0E = 8) := by
  have := (knows_tail h).2 (0x747, .set [0]) (by simp)
  exact ⟨by simpa [VS.mem] using this, engine_of hd (knows_tail h).1⟩
theorem open_engine {s : Ram} {ds : List UInt8} (hd : ∀ v ∈ ds, v = 3) (h : Knows (lastOpen ds) s) : Down s ∨ s 0x0E = 8 := engine_of hd (knows_tail h).1

/-- **A frame in which he may be alive, change his size, be hurt or die.** -/
theorem Area.Checks.frame (K : A.Checks k) (R : Runner k.lane N F) (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) {c : Plan.Core} (he : Entry A.Between c)
    (B : Before F n c.p.ram) (e6 : ¬ Down c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Entry (fun r => A.Between r ∧ Next k.watch A F s0 n b l r ∧ Sinks r) c' := by
  have room := k.room
  have sk := Sinks.of_ne e6
  have hb3 : k.watch → b + 3 < 16 * A.lastCol := fun i => by have := room i; have := hb i; omega
  have up {r : Ram} (T : Truck k.watch A.listEnd b s0 l r) : Truck k.watch A.listEnd (b + 3) s0 (l + 3) r := T.mono (by omega) (Nat.le_refl _) (by omega)
  have lt := (c.p.ram 0x747).toNat_lt
  have wide {a : UInt8} (h : a.toNat ≤ (c.p.ram 0x747).toNat) : within a 0xFF (c.p.ram 0x747) = true := within_iff.2 ⟨h, by show _ ≤ 255; omega⟩
  have num {v : UInt8} (h : (c.p.ram 0x747).toNat = v.toNat) : c.p.ram 0x747 = v := UInt8.toNat_inj.1 h
  -- a paused frame, for the heads that start in `waiting`
  have p1 {R' : Ram → Ram → Prop} {m' : Follow} {es : List (Kind × (Ram → Ram → Prop) × Follow)} (h : ∀ s ∈ es, s.1 ≠ .gate) (r' : Ram)
      (t : Trip true false waiting ((.must, fun r r' => r' = r, waiting) :: (.gate, R', m') :: es) c.p.ram r') : Next k.watch A F s0 n b l r' :=
    paused R hn (gate_end t h) B T
  have none_ : ∀ s ∈ ([] : List (Kind × (Ram → Ram → Prop) × Follow)), s.1 ≠ .gate := fun s hs => absurd hs List.not_mem_nil
  have eA : ∀ s r', Knows (lastAnim k.downs) s → Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailAnim) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Halfway (n + 1) s → Next k.watch A F s0 n b l r' := fun s r' _ t T h =>
    have x := Kit.anim_tail t T hb3 h; ⟨x.1.of_never, x.2⟩
  have eS : ∀ s r', Knows (lastSize k.downs) s → Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailSize) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Halfway (n + 1) s → Next k.watch A F s0 n b l r' := fun s r' kn t T h =>
    have x := Kit.size_tail t T hb3 h (size_ago kn); ⟨x.1.of_never, x.2⟩
  have eZ : ∀ s r', Knows (lastStill k.downs) s → Trip true true (foes [0x70B] small) (effs2 k.tailStill) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Halfway (n + 1) s → Next k.watch A F s0 n b l r' := fun s r' kn t T h =>
    have x := Kit.still_tail t T hb3 h (still_zero kn); ⟨x.1.of_never, x.2⟩
  have eB : ∀ s r', Knows (lastBack k.downs) s → Trip true true (foes [0x70B] []) (effs2 k.tailBack) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Hale s ∧ Back (n + 1) s → Next k.watch A F s0 n b l r' := fun s r' kn t T h =>
    have x := Kit.back_tail t T hb3 h.1 h.2 (back_zero k.downs_ok kn).2; ⟨x.1.of_never, x.2⟩
  rcases id B with h | h | ⟨g, h⟩
  · exact absurd h e6
  · -- he is dying
    refine K.step (Q := fun s => (s 0x0E = 6 ∨ s 0x0E = 0xB) ∧ s 0x756 = 0) K.hB K.tDies (by decide) he ?_ dies_needs (fun r' t => ?_)
      (fun s kn t => ⟨Kit.dies_head t T hl, knows_dies kn⟩) (fun s T => Kit.need_dies hb T)
      (fun s r' _ t T q => Kit.dies_tail t T hb3 q) keep_dies keep_tdies sk
    · simp only [stB, List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> simp [VS.mem, h.1, h.2]
    · have e := gate_end t (by simp)
      exact ⟨.inr (.inl ⟨(e.1 0x0E (by decide)).trans h.1, (e.1 0x756 (by decide)).trans h.2⟩), up (T.congr fun a ha => e.1 a (List.mem_append_left _ ha))⟩
  rcases h with S | ⟨h8, h⟩ | ⟨h8, h⟩
  · rcases id S with ⟨a, hu, _, s⟩ | ⟨a, hu, _, z⟩ | ⟨a, hu, _, s⟩
    · -- he grows
      have a9 : c.p.ram 9 &&& 3 = c.p.ram 0x09 &&& 3 := rfl
      have q3 : (c.p.ram 0x09 &&& 3).toNat ≤ 3 := by
        have : (c.p.ram 0x09 &&& 3) ≤ 3 := by generalize c.p.ram 0x09 = u; bv_decide
        exact UInt8.le_iff_toNat_le.1 this
      by_cases u5 : (c.p.ram 0x747).toNat = 0xC5
      · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
        refine K.step K.last9 K.tBack (by decide) he ?_ frozen_needs (p1 none_)
          (fun s kn t => have x := Kit.last_head t T g S z (back_zero k.downs_ok kn).1 (fun _ => by omega); ⟨up x.1, x.2⟩) (fun s T => Kit.need_back hb T) eB (keep_frozen (by decide)) keep_back sk
        simp only [stLast, List.mem_cons, List.not_mem_nil, or_false]
        rintro d (rfl | rfl | rfl) <;> simp [VS.mem, a, z, num (v := 0xC5) u5]
      by_cases u9 : (c.p.ram 0x747).toNat = 0xF9
      · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
        have H {s : Ram} (t) := Kit.first_head (k := k) (r' := s) t T g S z (k.ten _ he.ram.mem) (.inl ⟨a, u9⟩)
        rcases due_cases (c.p.ram 9) with p | p
        · refine K.step K.firstAnim9 K.tAnim (by decide) he ?_ frozen_needs (p1 none_)
            (fun s kn t => ⟨up (H t).1, (H t).2⟩) (fun s T => Kit.need_anim hb T) eA (keep_frozen (by decide)) keep_anim sk
          simp only [stFirst, List.mem_cons, List.not_mem_nil, or_false]
          rintro d (rfl | rfl | rfl | rfl)
          · simp [VS.mem, a]
          · simp [VS.mem, num (v := 0xF9) u9]
          · simp [VS.mem, z]
          · exact mem_bytes.2 p
        · refine K.step K.firstSize9 K.tSize (by decide) he ?_ frozen_needs (p1 none_)
            (fun s kn t => ⟨up (H t).1, (H t).2⟩) (fun s T => Kit.need_size hb T) eS (keep_frozen (by decide)) keep_size sk
          simp only [stFirst, List.mem_cons, List.not_mem_nil, or_false]
          rintro d (rfl | rfl | rfl | rfl)
          · simp [VS.mem, a]
          · simp [VS.mem, num (v := 0xF9) u9]
          · simp [VS.mem, z]
          · exact mem_bytes.2 p
      have H {s : Ram} (t) := Kit.wait_head (k := k) (r' := s) t T g S (fun _ => by omega) (fun e => by rw [a] at e; cases e)
        (fun e => by rw [a] at e; cases e)
      rcases s with z | ⟨z, u8, _⟩
      · have w := wide (a := 0xC6) (by show 0xC6 ≤ _; omega)
        refine K.step K.h9 K.tStill (by decide) he ?_ frozen_needs (p1 none_)
          (fun s kn t => ⟨up (H t).1, (H t).2⟩) (fun s T => Kit.need_still hb T) eZ (keep_frozen (by decide)) keep_still sk
        simp only [st9, List.mem_cons, List.not_mem_nil, or_false]
        rintro d (rfl | rfl | rfl)
        · simp [VS.mem, a]
        · refine mem_bytes.2 ?_
          rw [Bool.and_eq_true, bne_iff_ne]
          exact ⟨w, fun e => u9 (by rw [e]; rfl)⟩
        · simp [VS.mem, z]
      · have w : within 0xC6 0xF8 (c.p.ram 0x747) = true := within_iff.2 ⟨by show 0xC6 ≤ _; omega, by show _ ≤ 0xF8; omega⟩
        rcases due_cases (c.p.ram 9) with p | p
        · refine K.step K.growAnim K.tAnim (by decide) he ?_ frozen_needs (p1 none_)
            (fun s kn t => ⟨up (H t).1, (H t).2⟩) (fun s T => Kit.need_anim hb T) eA (keep_frozen (by decide)) keep_anim sk
          simp only [stGrow, List.mem_cons, List.not_mem_nil, or_false]
          rintro d (rfl | rfl | rfl | rfl)
          · simp [VS.mem, a]
          · exact mem_bytes.2 w
          · simp [VS.mem, z]
          · exact mem_bytes.2 p
        · refine K.step K.growSize K.tSize (by decide) he ?_ frozen_needs (p1 none_)
            (fun s kn t => ⟨up (H t).1, (H t).2⟩) (fun s T => Kit.need_size hb T) eS (keep_frozen (by decide)) keep_size sk
          simp only [stGrow, List.mem_cons, List.not_mem_nil, or_false]
          rintro d (rfl | rfl | rfl | rfl)
          · simp [VS.mem, a]
          · exact mem_bytes.2 w
          · simp [VS.mem, z]
          · exact mem_bytes.2 p
    · -- he takes a fire flower
      by_cases u5 : (c.p.ram 0x747).toNat = 0xC1
      · refine K.step K.lastC K.tBack (by decide) he ?_ frozen_needs (p1 none_)
          (fun s kn t => have x := Kit.last_head t T g S z (back_zero k.downs_ok kn).1 (fun _ => by omega); ⟨up x.1, x.2⟩) (fun s T => Kit.need_back hb T) eB (keep_frozen (by decide)) keep_back sk
        simp only [stLast, List.mem_cons, List.not_mem_nil, or_false]
        rintro d (rfl | rfl | rfl) <;> simp [VS.mem, a, z, num (v := 0xC1) u5]
      · have H {s : Ram} (t) := Kit.wait_head (k := k) (r' := s) t T g S (fun e => by rw [a] at e; cases e) (fun _ => by omega)
          (fun e => by rw [a] at e; cases e)
        have w := wide (a := 0xC2) (by show 0xC2 ≤ _; omega)
        refine K.step K.hC K.tStill (by decide) he ?_ frozen_needs (p1 none_)
          (fun s kn t => ⟨up (H t).1, (H t).2⟩) (fun s T => Kit.need_still hb T) eZ (keep_frozen (by decide)) keep_still sk
        simp only [stC, List.mem_cons, List.not_mem_nil, or_false]
        rintro d (rfl | rfl | rfl)
        · simp [VS.mem, a]
        · exact mem_bytes.2 w
        · simp [VS.mem, z]
    · -- he is hurt
      have q3 : (c.p.ram 0x09 &&& 3).toNat ≤ 3 := by
        have : (c.p.ram 0x09 &&& 3) ≤ 3 := by generalize c.p.ram 0x09 = u; bv_decide
        exact UInt8.le_iff_toNat_le.1 this
      by_cases u5 : (c.p.ram 0x747).toNat = 0xC9
      · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
        refine K.step K.lastA K.tBack (by decide) he ?_ frozen_needs (p1 none_)
          (fun s kn t => have x := Kit.last_head t T g S z (back_zero k.downs_ok kn).1 (fun e => absurd a e); ⟨up x.1, x.2⟩) (fun s T => Kit.need_back hb T) eB (keep_frozen (by decide)) keep_back sk
        simp only [stLast, List.mem_cons, List.not_mem_nil, or_false]
        rintro d (rfl | rfl | rfl) <;> simp [VS.mem, a, z, num (v := 0xC9) u5]
      by_cases u1 : (c.p.ram 0x747).toNat = 0xF1
      · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
        have H {s : Ram} (t) := Kit.first_head (k := k) (r' := s) t T g S z (k.ten _ he.ram.mem) (.inr ⟨a, u1⟩)
        rcases due_cases (c.p.ram 9) with p | p
        · refine K.step K.firstAnimA K.tAnim (by decide) he ?_ frozen_needs (p1 none_)
            (fun s kn t => ⟨up (H t).1, (H t).2⟩) (fun s T => Kit.need_anim hb T) eA (keep_frozen (by decide)) keep_anim sk
          simp only [stFirst, List.mem_cons, List.not_mem_nil, or_false]
          rintro d (rfl | rfl | rfl | rfl)
          · simp [VS.mem, a]
          · simp [VS.mem, num (v := 0xF1) u1]
          · simp [VS.mem, z]
          · exact mem_bytes.2 p
        · refine K.step K.firstSizeA K.tSize (by decide) he ?_ frozen_needs (p1 none_)
            (fun s kn t => ⟨up (H t).1, (H t).2⟩) (fun s T => Kit.need_size hb T) eS (keep_frozen (by decide)) keep_size sk
          simp only [stFirst, List.mem_cons, List.not_mem_nil, or_false]
          rintro d (rfl | rfl | rfl | rfl)
          · simp [VS.mem, a]
          · simp [VS.mem, num (v := 0xF1) u1]
          · simp [VS.mem, z]
          · exact mem_bytes.2 p
      by_cases u2 : 0xF2 ≤ (c.p.ram 0x747).toNat
      · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
        have H {s : Ram} (t) := Kit.wait_head (k := k) (r' := s) t T g S (fun e => by rw [a] at e; cases e) (fun e => by rw [a] at e; cases e)
          (fun _ => by omega)
        refine K.step K.hA K.tStill (by decide) he ?_ frozen_needs (p1 none_)
          (fun s kn t => ⟨up (H t).1, (H t).2⟩) (fun s T => Kit.need_still hb T) eZ (keep_frozen (by decide)) keep_still sk
        simp only [stA, List.mem_cons, List.not_mem_nil, or_false]
        rintro d (rfl | rfl | rfl)
        · simp [VS.mem, a]
        · exact mem_bytes.2 (wide u2)
        · simp [VS.mem, z]
      have hu : 0xCA ≤ (c.p.ram 0x747).toNat ∧ (c.p.ram 0x747).toNat ≤ 0xF0 := by omega
      have w : within 0xCA 0xF0 (c.p.ram 0x747) = true := within_iff.2 hu
      have need := Kit.need_tock (k := k) hN hn T hl g S a
      have ng : ∀ (j : Joint A), ∀ s ∈ (effs2 [((.each, j, moving []) : Station A), (.opt, k.aim, moving []),
          (.opt, k.sink, moving []), (.opt, pushJoint A k.lim k.push, pushed [])]), s.1 ≠ .gate := by intro j; simp [effs2]
      rcases s with z | ⟨z, _⟩
      · refine K.step K.hurt K.tStill (by decide) he ?_ (need.2 z) (p1 (ng _))
          (fun s kn t => Kit.hurt_head t T hl g S z a hu) (fun s T => Kit.need_still hb T) eZ (keep_runs (fun _ _ => sinks_tick) fun _ _ => sinks_move) keep_still sk
        simp only [stHurt, List.mem_cons, List.not_mem_nil, or_false]
        rintro d (rfl | rfl | rfl)
        · simp [VS.mem, a]
        · exact mem_bytes.2 w
        · simp [VS.mem, z]
      · rcases due_cases (c.p.ram 9) with p | p
        · refine K.step K.shrinkAnim K.tAnim (by decide) he ?_ need.1 (p1 (ng _))
            (fun s kn t => Kit.shrink_head t T hl g S a hu) (fun s T => Kit.need_anim hb T) eA (keep_runs (fun _ _ => sinks_tick) fun _ _ => sinks_size) keep_anim sk
          simp only [stShrink, List.mem_cons, List.not_mem_nil, or_false]
          rintro d (rfl | rfl | rfl | rfl)
          · simp [VS.mem, a]
          · exact mem_bytes.2 w
          · simp [VS.mem, z]
          · exact mem_bytes.2 p
        · refine K.step K.shrinkSize K.tSize (by decide) he ?_ need.1 (p1 (ng _))
            (fun s kn t => Kit.shrink_head t T hl g S a hu) (fun s T => Kit.need_size hb T) eS (keep_runs (fun _ _ => sinks_tick) fun _ _ => sinks_size) keep_size sk
          simp only [stShrink, List.mem_cons, List.not_mem_nil, or_false]
          rintro d (rfl | rfl | rfl | rfl)
          · simp [VS.mem, a]
          · exact mem_bytes.2 w
          · simp [VS.mem, z]
          · exact mem_bytes.2 p
  · -- in normal control after an interruption
    refine K.step K.h8 K.tBack (by decide) he ?_ (Kit.need_count hN hn T hl g h.size h8 (by simp) (.inl h.pot)) (p1 (by simp))
      (fun s kn t => Kit.back_head t T hl g h h8) (fun s T => Kit.need_back hb T) eB (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_back sk
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, h8, h.timer, h.size]
  · -- in normal control from the start
    have dk := k.dry _ he.ram.mem
    refine K.step K.hOpen K.tOpen (by decide) he ?_ (Kit.need_count hN hn T hl g h.size h8 (by simp) (.inr ⟨F, R, h, dk⟩)) (p1 (by simp))
      (fun s kn t => Kit.open_head R hn t T hl g h h8 dk) (fun s T => Kit.need_open hb T)
      (fun s r' kn t T q => Kit.open_tail R t T hb3 q.1 q.2 (open_engine k.downs_ok kn))
      (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_open sk
    simp only [stOpen, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl | rfl) <;> simp [VS.mem, h8, h.timer, h.size, h.star]
end

#print axioms Area.Checks.frame
end Smb.Level.Play
