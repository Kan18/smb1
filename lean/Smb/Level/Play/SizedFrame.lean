import Smb.Level.Play.Frame

/-!
# From rest at any size, and an injury counted closely

`Open`, normal control from the start, asks for `$756` = 0 only so that an injury is a death. `Unjolted` is the same at any size.

* `Area.Checks.loose`: a frame from `Unjolted F n` leads to `Unjolted F (n + 1)`, or he has just been interrupted (`Jolted`: `$747` = `$FF`, and his place is
  still what `F (n + 1)` allows), or he is down or dying. The checks are those of `Area.Checks`, `h8` and `tBack`, which are for any size.
* `Area.Checks.injured`: a frame of an injury. `Before` forgets at its end that he is more than 58 frames behind; he is 8 frames more behind
  (`Before never m` with `m + 8 = n + 1`).
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX)

/-- What `F` allows him, his speed perhaps about to be set to 0. -/
def RunsBy (F : Nat → X → Nat → Prop) (n : Nat) (r : Ram) : Prop := ∀ v, v = r 0x57 ∨ v = 0 → F n { readX r with v } (pace r)

/-- In normal control from the start, at any size. -/
structure Unjolted (F : Nat → X → Nat → Prop) (n : Nat) (r : Ram) : Prop where
  hale : Hale r
  engine : r 0x0E = 8
  timer : r 0x747 = 0
  size : r 0x70B = 0
  run : RunsBy F n r

/-- He has just been interrupted: he grows, takes a flower or is hurt. -/
structure Jolted (F : Nat → X → Nat → Prop) (n : Nat) (r : Ram) : Prop where
  hale : Hale r
  engine : r 0x0E = 9 ∨ r 0x0E = 0xA ∨ r 0x0E = 0xC
  timer : r 0x747 = 0xFF
  size : r 0x70B = 0
  run : RunsBy F n r

def UnjoltedOr (F : Nat → X → Nat → Prop) (n : Nat) (r : Ram) : Prop := Down r ∨ r 0x0E = 0xB ∧ r 0x756 = 0 ∨ Unjolted F n r ∨ Jolted F n r

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N n b s l : Nat} {r r' : Ram} {lo0 : Cells}

theorem RunsBy.drift (h : RunsBy F n r) (d : Drift r r') : RunsBy F n r' := by
  intro v hv
  rw [d.pace, d.speeds]
  refine h v ?_
  rcases hv with rfl | rfl
  · exact d.speed
  · exact .inr rfl

theorem Unjolted.later (R : Runner k.lane N F) (hn : n < N) (h : Unjolted F n r) : Unjolted F (n + 1) r :=
  { h with run := fun v hv => R.move hn (h.run v hv) (paced_rest (x := { readX r with v }) (.inl rfl)) }

theorem UnjoltedOr.drift (h : UnjoltedOr F n r) (d : Drift r r') (e : ∀ a ∈ ([0x0E, 0x747, 0x70B] : List UInt16), r' a = r a)
    (eB : r' 0x756 = r 0x756 ∨ r' 0x756 = 0 ∨ r 0x0E ≠ 0xB) : UnjoltedOr F n r' := by
  have e1 := e 0x0E (by decide)
  have e2 := e 0x747 (by decide)
  have e3 := e 0x70B (by decide)
  rcases h with h | h | h | h
  · exact .inl (h.congr e1)
  · exact .inr (.inl ⟨e1.trans h.1, by rcases eB with e | e | e; exact e.trans h.2; exact e; exact absurd h.1 e⟩)
  · exact .inr (.inr (.inl ⟨d.hale h.hale, e1.trans h.engine, e2.trans h.timer, e3.trans h.size, h.run.drift d⟩))
  · exact .inr (.inr (.inr ⟨d.hale h.hale, by rw [e1]; exact h.engine, e2.trans h.timer, e3.trans h.size, h.run.drift d⟩))

/-- The end of a tail: at most a death, and the loader. -/
theorem loose_rest {w : Prop} (h0 : (0x756, VS.set [0]) ∈ lo0 ∨ r 0x0E ≠ 0xB) (hb : w → b < 16 * A.lastCol)
    (t : Trip true true (foes [0x70B] lo0) [(.opt, Struck [0xB], foes [0x70B] small), (.must, LoadEff A, foes [0x70B] small)] r r')
    (T : Truck w A.listEnd b s l r) (h : UnjoltedOr F n r) : UnjoltedOr F n r' ∧ Truck w A.listEnd b s l r' := by
  rcases t.opt with t | ⟨x, y, s1, h2, t⟩
  · obtain ⟨d, T', e⟩ := load_end ex1 hb t T
    refine ⟨h.drift d (fun a ha => e a (by revert a; decide)) ?_, T'⟩
    rcases h0 with h0 | h0
    · exact (load_small h0 mem_small t).imp id .inl
    · exact .inr (.inr h0)
  · have q1 := foes_quiet s1
    obtain ⟨_, l2, e2, _⟩ := struck h2
    obtain ⟨_, T', e⟩ := load_end ex1 hb t ((T.congr q1.load).congr l2)
    have eB : y 0x0E = 0xB := by simpa using e2
    exact ⟨.inr (.inl ⟨(e _ (by simp)).trans eB, (load_small mem_small mem_small t).elim (fun e => e.trans (h2.2.2.2.2.2 eB)) id⟩), T'⟩

theorem Kit.loose_tail (t : Trip true true (foes [0x70B] []) (effs2 k.tailBack) r r') (T : Truck k.watch A.listEnd b s l r) (hb : k.watch → b < 16 * A.lastCol)
    (g : Hale r) (z7 : r 0x747 = 0) (zB : r 0x70B = 0) (h : RunsBy F n r) (h8 : Down r ∨ r 0x0E = 8) : UnjoltedOr F n r' ∧ Truck k.watch A.listEnd b s l r' := by
  rcases Trip.opt t with t | ⟨x, y, h1, h2, t⟩
  · exact loose_rest (.inr (by rcases h8 with (e | e) | e <;> rw [e] <;> decide)) hb t T (h8.imp id fun h8 => .inr (.inl ⟨g, h8, z7, zB, h⟩))
  · have q1 := foes_quiet h1
    obtain ⟨d2, l2, e1, e2, e3⟩ := struck h2
    have d := q1.drift.trans d2
    have zy : y 0x70B = 0 := (e3 _ (by decide)).trans ((q1.keep _ (by decide)).trans zB)
    refine loose_rest (.inl mem_small) hb t ((T.congr q1.load).congr l2) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e1
    rcases e1 with e | e | e | e
    · exact .inr (.inr (.inr ⟨d.hale g, .inl e, e2, zy, h.drift d⟩))
    · exact .inr (.inr (.inr ⟨d.hale g, .inr (.inl e), e2, zy, h.drift d⟩))
    · exact .inr (.inl ⟨e, h2.2.2.2.2.2 e⟩)
    · exact .inr (.inr (.inr ⟨d.hale g, .inr (.inr e), e2, zy, h.drift d⟩))

/-- `Kit.open_head` at any size. -/
theorem Kit.loose_head (R : Runner k.lane N F) (hn : n < N) (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [])) r r')
    (T : Truck k.watch A.listEnd b s l r) (hl : l + 3 < 0xFF00) (h : Unjolted F n r) (dk : r 0x74E ≠ 0) :
    Truck k.watch A.listEnd (b + 3) s (l + 3) r' ∧ Hale r' ∧ r' 0x747 = 0 ∧ r' 0x70B = 0 ∧ RunsBy F (n + 1) r' := by
  obtain ⟨a, b', c, d, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := runs_head (by simp) t
  obtain ⟨rd, u⟩ := ready_inc h1 h2 h3
  have gc := rd.drift.hale h.hale
  have zc : c 0x70B = 0 := (rd.keep _ (by decide)).trans h.size
  have c8 : c 0x0E = 8 := (rd.keep _ (by decide)).trans h.engine
  have Tc := T.congr rd.load
  obtain ⟨g', _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 h6
  obtain ⟨dr, ld, es, _⟩ := runs_end (by simp) h5 h6 h7
  have ed {a : UInt16} (ha : a ∈ [0x0E, 0x747, 9, 0x70B, 0x70D, 0x756]) : d a = c a := h4.same a (outside ha).1 (outside ha).2
  refine ⟨T'.congr ld, dr.hale g', ?_, ?_, fun v hv => ?_⟩
  · rw [es _ (by decide), ed (by decide), u]; exact h.timer
  · rw [es _ (by decide), ed (by decide), rd.keep _ (by decide)]; exact h.size
  · have S : Steer c := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
    have P := paced_moved c8 (by rw [rd.keep _ (by decide)]; exact dk) S (Tc.world (by omega)) h4 h5.col (h5.same _ (by simp)) h6 (v := v) (by
      rcases hv with rfl | rfl
      · exact dr.speed
      · exact .inr rfl)
    have ex : readX c = { readX r with v := r 0x57 } := by rw [rd.drift.speeds, rd.keep _ (by decide)]
    rw [ex, rd.drift.pace] at P
    have := R.move hn (h.run _ (.inl rfl)) P
    rw [dr.speeds, dr.pace]; exact this

theorem Kit.loose_needs (R : Runner k.lane N F) (hn : n < N) (T : Truck k.watch A.listEnd b s0 l r) (hl : l + 3 < 0xFF00) (h : Unjolted F n r) (dk : r 0x74E ≠ 0) :
    Needs2 waiting (k.runs k.incJ k.moveJ []) r := by
  refine runs_needs (fun _ => trivial) (by simp) fun a b' c h1 h2 h3 => Kit.needs_of (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
  obtain ⟨rd, _⟩ := ready_inc h1 h2 h3
  have gc := rd.drift.hale h.hale
  have zc : c 0x70B = 0 := (rd.keep _ (by decide)).trans h.size
  have c8 : c 0x0E = 8 := (rd.keep _ (by decide)).trans h.engine
  have Tc := T.congr rd.load
  obtain ⟨g', _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 (.inl rfl)
  refine ⟨g', ?_, T'⟩
  have S : Steer c := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have P := paced_moved c8 (by rw [rd.keep _ (by decide)]; exact dk) S (Tc.world (by omega)) h4 h5.col (h5.same _ (by simp)) (.inl rfl) (v := y 0x57) (.inl rfl)
  have ex : readX c = { readX r with v := r 0x57 } := by rw [rd.drift.speeds, rd.keep _ (by decide)]
  rw [ex, rd.drift.pace] at P
  exact R.short hn (R.move hn (h.run _ (.inl rfl)) P)

/-- **A frame from rest, at any size.** -/
theorem Area.Checks.loose (K : A.Checks k) (R : Runner k.lane N F) (hn : n < N) {c : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧
      Entry (fun r => A.Between r ∧ (UnjoltedOr F (n + 1) r ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r) ∧ Sinks r) c' := by
  have room := k.room
  have sk : Sinks c.p.ram := fun e => by rw [h.engine] at e; cases e
  have hb3 : k.watch → b + 3 < 16 * A.lastCol := fun i => by have := room i; have := hb i; omega
  have dk := k.dry _ he.ram.mem
  refine K.step K.h8 K.tBack (by decide) he ?_ (Kit.loose_needs R hn T hl h dk) (fun r' t => ?_)
    (Q := fun s => Hale s ∧ s 0x747 = 0 ∧ s 0x70B = 0 ∧ RunsBy F (n + 1) s)
    (fun s kn t => Kit.loose_head R hn t T hl h dk) (fun s T => Kit.need_back hb T)
    (fun s r' kn t T q => Kit.loose_tail t T hb3 q.1 q.2.1 q.2.2.1 q.2.2.2 (back_zero k.downs_ok kn).2)
    (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_back sk
  · simp only [st8, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, h.engine, h.timer, h.size]
  · have q := waiting_quiet (gate_end t (by simp))
    have L : UnjoltedOr F n r' := UnjoltedOr.drift (.inr (.inr (.inl h))) q.drift (fun a ha => q.keep a (by revert a; decide)) (.inl (q.keep _ (by decide)))
    have e8 : r' 0x0E = 8 := (q.keep _ (by decide)).trans h.engine
    have z7 : r' 0x747 = 0 := (q.keep _ (by decide)).trans h.timer
    rcases L with (L | L) | L | L | L
    · rw [e8] at L; cases L
    · rw [e8] at L; cases L
    · rw [e8] at L; cases L.1
    · exact ⟨.inr (.inr (.inl (L.later R hn))), (T.congr q.load).mono (by omega) (Nat.le_refl _) (by omega)⟩
    · have := L.timer; rw [z7] at this; cases this

/-! ## An injury -/

/-- He is hurt. -/
structure Hurting (n : Nat) (r : Ram) : Prop where
  hale : Hale r
  engine : r 0x0E = 0xA
  stopped : Stopped Size n r

/-- In a frame of an injury with `$747` at `v` behind the timers: he is hurt, or he is down or dying. -/
def Aching (v : UInt8) (r : Ram) : Prop := Down r ∨ r 0x0E = 0xB ∨ r 0x0E = 0xA ∧ r 0x747 = v

theorem Aching.same {v : UInt8} (h : Aching v r) (e : r' 0x0E = r 0x0E) (u : r' 0x747 = r 0x747) : Aching v r' :=
  h.imp (·.congr e) (Or.imp e.trans fun h => ⟨e.trans h.1, u.trans h.2⟩)

theorem Aching.foes {v : UInt8} {ex : List UInt16} {lo : Cells} (s : (foes ex lo).Still r r') (h : Aching v r) : Aching v r' :=
  h.same ((foes_quiet s).keep _ (by simp)) ((foes_quiet s).keep _ (by simp))

/-- A tail in which nothing but a death can strike him. -/
theorem Aching.rest {v : UInt8} {ex : List UInt16} {lo0 lo : Cells}
    (t : Trip true true (Play.foes ex lo0) [(.opt, Struck [0xB], Play.foes ex lo), (.must, LoadEff A, Play.foes ex lo)] r r') (h : Aching v r) : Aching v r' := by
  refine Trip.inv (Aching v) (fun m hm x y s => ?_) (fun e he x y s => ?_) t h
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact Aching.foes s
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact fun _ => .inr (.inl (by simpa using s.1))
    · exact fun h => h.same (s.2 _ (by decide)) (s.2 _ (by decide))

theorem aching_frozen {m : Follow} (hm : 0x0E ∈ m.held ∧ 0x747 ∈ m.held) (t : Trip false true waiting (effs2 (k.frozen m)) r r') (hA : r 0x0E = 0xA) :
    Aching (r 0x747 - 1) r' := by
  obtain ⟨y, _, _, e, u, _, st⟩ := frozen_head t
  refine .inr (.inr ⟨(st.1 _ hm.1).trans ((e _ (by decide)).trans hA), (st.1 _ hm.2).trans (UInt8.toNat_inj.1 ?_)⟩)
  rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show 1 ≤ _; omega))]
  show _ = _ - 1
  omega

theorem aching_runs {j : Joint A} (hj : ∀ c d, j.eff c d → ∀ a ∈ ([0x0E, 0x747] : List UInt16), d a = c a)
    (t : Trip false true waiting (effs2 (k.runs k.tickJ j [])) r r') (hA : r 0x0E = 0xA) : Aching (r 0x747 - 1) r' := by
  obtain ⟨a, b', c, d, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := runs_head (by simp) t
  obtain ⟨rd, u, _⟩ := ready_tick h1 h2 h3
  obtain ⟨_, _, es, eE⟩ := runs_end (by simp) h5 h6 h7
  rcases eE with eE | eE
  · refine .inr (.inr ⟨eE.trans ((hj c d h4 _ (by decide)).trans ((rd.keep _ (by decide)).trans hA)),
      (es _ (by decide)).trans ((hj c d h4 _ (by decide)).trans (UInt8.toNat_inj.1 ?_))⟩)
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show 1 ≤ _; omega))]
    show _ = _ - 1
    omega
  · exact .inl eE

/-- What a frame of an injury leads to: it is paused, or he is still hurt, or it is over (or he is dying) and he is 8 frames more behind than `Before` says. -/
def Healing (n : Nat) (u : UInt8) (r : Ram) : Prop :=
  Hurting n r ∧ r 0x747 = u ∨ Hurting (n + 1) r ∧ r 0x747 = u - 1 ∨ ∀ m, m + 8 = n + 1 → Before never m r

theorem Healing.of {n : Nat} {u : UInt8} (a : Aching (u - 1) r) (h : Before never (n + 1) r) : Healing n u r := by
  have go (d : Down r ∨ r 0x0E = 0xB ∧ r 0x756 = 0) : Healing n u r := .inr (.inr fun _ _ => d.imp id .inl)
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

/-- `Kit.last_head` for an injury, with all of its cost. -/
theorem Kit.woken_head (t : Trip false true waiting (effs2 (k.frozen waking)) r r') (T : Truck k.watch A.listEnd b s l r) (h : Hurting n r)
    (z : r 0x70B = 0) (z7 : r' 0x747 = 0) (hu : (r 0x747).toNat = 0xC9) {m : Nat} (hm : m + 8 = n + 1) :
    Truck k.watch A.listEnd b s l r' ∧ Hale r' ∧ Back m r' := by
  obtain ⟨g, hA, h⟩ := h
  obtain ⟨y, d, ld, e, u, c, st⟩ := frozen_head t
  have o {a : UInt16} (ha : a ∈ waking.held) : r' a = y a := st.1 a ha
  have d' := d.trans (waking_drift st)
  refine ⟨(T.congr ld).congr fun a ha => o (by revert a; decide), d'.hale g, ?_, z7, (o (by decide)).trans ((e _ (by decide)).trans z)⟩
  rcases h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b, p, _⟩
  · rw [hA] at a; cases a
  · rw [hA] at a; cases a
  · have p := p.drift d'
    have e : hurtCost 0xC9 = 41728 := by decide
    rw [hu, e] at p
    unfold Pot at p ⊢; omega

/-- **A frame of an injury.** -/
theorem Area.Checks.injured (K : A.Checks k) (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) (n8 : 8 ≤ n + 1) {c : Plan.Core} (he : Entry A.Between c)
    (B : Hurting n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧
      Entry (fun r => A.Between r ∧ (Healing n (c.p.ram 0x747) r ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r) ∧ Sinks r) c' := by
  have room := k.room
  obtain ⟨g, a, S⟩ := id B
  have sk : Sinks c.p.ram := fun e => by rw [a] at e; cases e
  have hb3 : k.watch → b + 3 < 16 * A.lastCol := fun i => by have := room i; have := hb i; omega
  have up {r : Ram} (T : Truck k.watch A.listEnd b s0 l r) : Truck k.watch A.listEnd (b + 3) s0 (l + 3) r := T.mono (by omega) (Nat.le_refl _) (by omega)
  have lt := (c.p.ram 0x747).toNat_lt
  have wide {a : UInt8} (h : a.toNat ≤ (c.p.ram 0x747).toNat) : within a 0xFF (c.p.ram 0x747) = true := within_iff.2 ⟨h, by show _ ≤ 255; omega⟩
  have num {v : UInt8} (h : (c.p.ram 0x747).toNat = v.toNat) : c.p.ram 0x747 = v := UInt8.toNat_inj.1 h
  let P : Ram → Prop := fun r => Healing n (c.p.ram 0x747) r ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r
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
    refine K.step (P := P) (Q := fun s => Hale s ∧ Back (n - 7) s) K.lastA K.tBack (by decide) he ?_ frozen_needs (p1 none_)
      (fun s kn t => have x := Kit.woken_head t T B z (back_zero k.downs_ok kn).1 u5 (by omega); ⟨up x.1, x.2⟩) (fun s T => Kit.need_back hb T)
      (fun s r' kn t T h => have x := Kit.back_tail t T hb3 h.1 h.2 (back_zero k.downs_ok kn).2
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
  have need := Kit.need_tock (k := k) hN hn T hl g S a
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

#print axioms Area.Checks.loose
#print axioms Area.Checks.injured
end Smb.Level.Play
