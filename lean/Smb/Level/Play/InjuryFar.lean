import Smb.Level.Play.SizedFrame

/-!
# A frame of an injury near the lane

`Area.Checks.injured_far` is `Area.Checks.injured` up to the last frame that his place allows: while he moves he is at least 41728 behind 640 a frame, and the
bound of `Area.Checks.frame` counts with 37120. When the injury is over his place is kept (`Lagging`), also if he is struck again in the same frame.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX)

/-- 58 frames behind 640 a frame, in the form of a run from the start. -/
def Lagging (n : Nat) (_ : X) (p : Nat) : Prop := p + 37120 ≤ 40 * 256 + 640 * n

theorem lagging {lane N : Nat} (h : 40 * 256 + 640 * N < 37120 + lane * 256) : Runner lane N Lagging where
  move _ h p := by
    obtain ⟨d, _, hp, hd⟩ := p.succ
    unfold Lagging at *; omega
  short hn h := by unfold Lagging at h; omega
  slow h := by unfold Lagging at h; omega

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {n b l : Nat} {r r' : Ram}

theorem Back.lags (h : Back n r) : RunsBy Lagging n r := fun _ _ => h.pot

/-- What a frame of an injury leads to: it is paused, or he is still hurt, or it is over, 8 frames more behind than 58 (or he is down or dying). -/
def Mending (n : Nat) (u : UInt8) (r : Ram) : Prop :=
  Hurting n r ∧ r 0x747 = u ∨ Hurting (n + 1) r ∧ r 0x747 = u - 1 ∨ ∀ m, m + 8 = n + 1 → UnjoltedOr Lagging m r

theorem Mending.of {u : UInt8} (a : Aching (u - 1) r) (h : Before never (n + 1) r) : Mending n u r := by
  have go (d : Down r ∨ r 0x0E = 0xB ∧ r 0x756 = 0) : Mending n u r := .inr (.inr fun _ _ => d.imp id .inl)
  rcases h with h | h | ⟨g, h⟩
  · exact go (.inl h)
  · exact go (.inr h)
  · rcases a with a | a | ⟨a, z⟩
    · exact go (.inl a)
    · rcases h with (h | h | h) | h | h <;> (have := h.1; rw [a] at this; cases this)
    · rcases h with h | h | h
      · exact .inr (.inl ⟨⟨g, a, h⟩, z⟩)
      · have := h.1; rw [a] at this; cases this
      · have := h.1; rw [a] at this; cases this

theorem Kit.need_tock_far (hN : 40 * 256 + 640 * n + 768 < 41728 + k.lane * 256) (T : Truck k.watch A.listEnd b s0 l r) (hl : l + 3 < 0xFF00) (g : Hale r)
    (h : Stopped Size n r) (hA : r 0x0E = 0xA) (hu : 0xCA ≤ (r 0x747).toNat ∧ (r 0x747).toNat ≤ 0xF0) :
    Needs2 waiting (k.runs k.tickJ k.sizeJ []) r ∧ (r 0x70B = 0 → Needs2 waiting (k.runs k.tickJ k.moveJ []) r) := by
  have p : pace r + 41728 ≤ 40 * 256 + 640 * n := by
    rcases h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b, p, _⟩
    · rw [a] at hA; cases hA
    · rw [a] at hA; cases hA
    · unfold Pot hurtCost at p
      split at p <;> omega
  constructor
  · refine runs_needs (fun _ => trivial) (by simp) fun a b' c h1 h2 h3 => Kit.needs_of (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
    obtain ⟨rd, _⟩ := ready_tick h1 h2 h3
    obtain ⟨g', p', T'⟩ := sized_numbers (rd.drift.hale g) (T.congr rd.load) hl h4 h5 (.inl rfl)
    have := rd.drift.pace
    exact ⟨g', by omega, T'⟩
  · intro z0
    refine runs_needs (fun _ => trivial) (by simp) fun a b' c h1 h2 h3 => Kit.needs_of (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
    obtain ⟨rd, _⟩ := ready_tick h1 h2 h3
    obtain ⟨g', p', T'⟩ := moved_numbers (rd.drift.hale g) ((rd.keep _ (by decide)).trans z0) (by rw [rd.keep _ (by decide), hA]; decide)
      (T.congr rd.load) hl h4 h5 (.inl rfl)
    have := rd.drift.pace
    exact ⟨g', by omega, T'⟩

/-- **A frame of an injury, near the lane.** `Area.Checks.injured` with a weaker bound on `n`, and more is said of him when it is over. -/
theorem Area.Checks.injured_far (K : A.Checks k) (hN : 40 * 256 + 640 * n + 768 < 41728 + k.lane * 256) (n8 : 8 ≤ n + 1) {c : Plan.Core} (he : Entry A.Between c)
    (B : Hurting n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧
      Entry (fun r => A.Between r ∧ (Mending n (c.p.ram 0x747) r ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r) ∧ Sinks r) c' := by
  have room := k.room
  obtain ⟨g, a, S⟩ := id B
  have sk : Sinks c.p.ram := fun e => by rw [a] at e; cases e
  have hb3 : k.watch → b + 3 < 16 * A.lastCol := fun i => by have := room i; have := hb i; omega
  have up {r : Ram} (T : Truck k.watch A.listEnd b s0 l r) : Truck k.watch A.listEnd (b + 3) s0 (l + 3) r := T.mono (by omega) (Nat.le_refl _) (by omega)
  have lt := (c.p.ram 0x747).toNat_lt
  have wide {a : UInt8} (h : a.toNat ≤ (c.p.ram 0x747).toNat) : within a 0xFF (c.p.ram 0x747) = true := within_iff.2 ⟨h, by show _ ≤ 255; omega⟩
  have num {v : UInt8} (h : (c.p.ram 0x747).toNat = v.toNat) : c.p.ram 0x747 = v := UInt8.toNat_inj.1 h
  let P : Ram → Prop := fun r => Mending n (c.p.ram 0x747) r ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r
  let Q : Ram → Prop := fun s => Halfway (n + 1) s ∧ Aching (c.p.ram 0x747 - 1) s
  have p1 {R' : Ram → Ram → Prop} {m' : Follow} {es : List (Kind × (Ram → Ram → Prop) × Follow)} (h : ∀ s ∈ es, s.1 ≠ .gate) (r' : Ram)
      (t : Trip true false waiting ((.must, fun r r' => r' = r, waiting) :: (.gate, R', m') :: es) c.p.ram r') : P r' := by
    have q := waiting_quiet (gate_end t h)
    have e {i : UInt16} (hi : i ∈ ([9, 0x0E, 0x747] ++ [0x70B, 0x70D, 0x756, 0x57] : List UInt16)) := q.keep i hi
    exact ⟨.inl ⟨⟨q.drift.hale g, (e (by decide)).trans a, S.drift q.drift (fun i hi => e (by revert i; decide))
      fun t s => s.congr (fun i hi => e (by revert i; decide)) (.inr (e (by decide)))⟩, e (by decide)⟩, up (T.congr q.load)⟩
  have none_ : ∀ s ∈ ([] : List (Kind × (Ram → Ram → Prop) × Follow)), s.1 ≠ .gate := fun s hs => absurd hs List.not_mem_nil
  have eA : ∀ s r', Knows (lastAnim k.downs) s → Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailAnim) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Q s → P r' := fun s r' _ t T h => by
    have x := Kit.anim_tail t T hb3 h.1
    obtain ⟨y, z, h1, ⟨_, _, _, g4⟩, t⟩ := Trip.must t
    exact ⟨.of (((Aching.foes h1 h.2).same (g4 _ (by decide) (by decide)) (g4 _ (by decide) (by decide))).rest t) x.1, x.2⟩
  have eS : ∀ s r', Knows (lastSize k.downs) s → Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailSize) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Q s → P r' := fun s r' kn t T h =>
    have x := Kit.size_tail t T hb3 h.1 (size_ago kn); ⟨.of (Aching.rest t h.2) x.1, x.2⟩
  have eZ : ∀ s r', Knows (lastStill k.downs) s → Trip true true (foes [0x70B] small) (effs2 k.tailStill) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Q s → P r' := fun s r' kn t T h =>
    have x := Kit.still_tail t T hb3 h.1 (still_zero kn); ⟨.of (Aching.rest t h.2) x.1, x.2⟩
  obtain ⟨hu, s⟩ : 0xC9 ≤ (c.p.ram 0x747).toNat ∧ Size 0xF0 c.p.ram := by
    rcases S with S | S | S
    · have := S.1; rw [a] at this; cases this
    · have := S.1; rw [a] at this; cases this
    · exact ⟨S.2.1, S.2.2.2⟩
  have q3 : (c.p.ram 0x09 &&& 3).toNat ≤ 3 := by
    have : (c.p.ram 0x09 &&& 3) ≤ 3 := by generalize c.p.ram 0x09 = u; bv_decide
    exact UInt8.le_iff_toNat_le.1 this
  by_cases u5 : (c.p.ram 0x747).toNat = 0xC9
  · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
    refine K.step (P := P) (Q := fun s => Hale s ∧ s 0x747 = 0 ∧ s 0x70B = 0 ∧ RunsBy Lagging (n - 7) s) K.lastA K.tBack (by decide) he ?_ frozen_needs (p1 none_)
      (fun s kn t => have x := Kit.woken_head t T B z (back_zero k.downs_ok kn).1 u5 (by omega); ⟨up x.1, x.2.1, x.2.2.timer, x.2.2.size, x.2.2.lags⟩) (fun s T => Kit.need_back hb T)
      (fun s r' kn t T h => have x := Kit.loose_tail t T hb3 h.1 h.2.1 h.2.2.1 h.2.2.2 (back_zero k.downs_ok kn).2
        ⟨.inr (.inr fun m hm => by obtain rfl : m = n - 7 := by omega
                                   exact x.1), x.2⟩) (keep_frozen (by decide)) keep_back sk
    simp only [stLast, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, a, z, num (v := 0xC9) u5]
  by_cases u1 : (c.p.ram 0x747).toNat = 0xF1
  · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
    have H {s : Ram} (t) := Kit.first_head (k := k) (r' := s) t T g S z (k.ten _ he.ram.mem) (.inr ⟨a, u1⟩)
    have H' {s : Ram} (t) := aching_frozen (k := k) (r' := s) (m := swelling) (by decide) t a
    rcases due_cases (c.p.ram 9) with p | p
    · refine K.step (P := P) (Q := Q) K.firstAnimA K.tAnim (by decide) he ?_ frozen_needs (p1 none_)
        (fun s kn t => ⟨up (H t).1, (H t).2, H' t⟩) (fun s T => Kit.need_anim hb T) eA (keep_frozen (by decide)) keep_anim sk
      simp only [stFirst, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · simp [VS.mem, num (v := 0xF1) u1]
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
    · refine K.step (P := P) (Q := Q) K.firstSizeA K.tSize (by decide) he ?_ frozen_needs (p1 none_)
        (fun s kn t => ⟨up (H t).1, (H t).2, H' t⟩) (fun s T => Kit.need_size hb T) eS (keep_frozen (by decide)) keep_size sk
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
    have H' {s : Ram} (t) := aching_frozen (k := k) (r' := s) (m := waiting) (by decide) t a
    refine K.step (P := P) (Q := Q) K.hA K.tStill (by decide) he ?_ frozen_needs (p1 none_)
      (fun s kn t => ⟨up (H t).1, (H t).2, H' t⟩) (fun s T => Kit.need_still hb T) eZ (keep_frozen (by decide)) keep_still sk
    simp only [stA, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl)
    · simp [VS.mem, a]
    · exact mem_bytes.2 (wide u2)
    · simp [VS.mem, z]
  have hu : 0xCA ≤ (c.p.ram 0x747).toNat ∧ (c.p.ram 0x747).toNat ≤ 0xF0 := by omega
  have w : within 0xCA 0xF0 (c.p.ram 0x747) = true := within_iff.2 hu
  have need := Kit.need_tock_far (k := k) hN T hl g S a hu
  have ng : ∀ (j : Joint A), ∀ s ∈ (effs2 [((.each, j, moving []) : Station A), (.opt, k.aim, moving []),
      (.opt, k.sink, moving []), (.opt, pushJoint A k.lim k.push, pushed [])]), s.1 ≠ .gate := by intro j; simp [effs2]
  have h1 : ∀ i ∈ ([0x0E, 0x747] : List UInt16), i ∈ [0x0E, 0x747, 9, 0x70B, 0x70D, 0x756] := by decide
  rcases s with z | ⟨z, _⟩
  · refine K.step (P := P) (Q := Q) K.hurt K.tStill (by decide) he ?_ (need.2 z) (p1 (ng _))
      (fun s kn t => have x := Kit.hurt_head t T hl g S z a hu
        ⟨x.1, x.2, aching_runs (fun c d (h : Stepped c d) i hi => h.same i (outside (h1 i hi)).1 (outside (h1 i hi)).2) t a⟩)
      (fun s T => Kit.need_still hb T) eZ (keep_runs (fun _ _ => sinks_tick) fun _ _ => sinks_move) keep_still sk
    simp only [stHurt, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl)
    · simp [VS.mem, a]
    · exact mem_bytes.2 w
    · simp [VS.mem, z]
  · have H {s : Ram} (t : Trip false true waiting (effs2 (k.runs k.tickJ k.sizeJ [])) c.p.ram s) : Truck k.watch A.listEnd (b + 3) s0 (l + 3) s ∧ Q s :=
      have x := Kit.shrink_head t T hl g S a hu
      ⟨x.1, x.2, aching_runs (fun c d (h : Sizing c d) i hi => h.same i (outside (h1 i hi)).1 (outside (h1 i hi)).2) t a⟩
    rcases due_cases (c.p.ram 9) with p | p
    · refine K.step (P := P) (Q := Q) K.shrinkAnim K.tAnim (by decide) he ?_ need.1 (p1 (ng _))
        (fun s kn t => H t) (fun s T => Kit.need_anim hb T) eA (keep_runs (fun _ _ => sinks_tick) fun _ _ => sinks_size) keep_anim sk
      simp only [stShrink, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · exact mem_bytes.2 w
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
    · refine K.step (P := P) (Q := Q) K.shrinkSize K.tSize (by decide) he ?_ need.1 (p1 (ng _))
        (fun s kn t => H t) (fun s T => Kit.need_size hb T) eS (keep_runs (fun _ _ => sinks_tick) fun _ _ => sinks_size) keep_size sk
      simp only [stShrink, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · exact mem_bytes.2 w
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
end

#print axioms Area.Checks.injured_far
end Smb.Level.Play
