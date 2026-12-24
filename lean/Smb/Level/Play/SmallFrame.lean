import Smb.Level.Pipe.SizeFrame
import Smb.Level.Play.InjuryFar
import Smb.Level.Play.SmallKit

/-!
# A Mario who has been hurt is small, frame by frame

* `Area.SmallChecks.strikes`: behind a frame from normal control at any size that hurts him `$756` is 0.
* `Area.SmallChecks.aches`: a frame of an injury keeps it at 0, up to the frame that ends it.
* `Area.SmallChecks.walks`: so does a frame from normal control that leads to normal control or to an injury.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X readX)

/-- In normal control, or hurt, he is small. -/
def Slight (r : Ram) : Prop := r 0x0E = 8 ∨ r 0x0E = 0xA → r 0x756 = 0

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {N n b s l : Nat} {r r' : Ram}

/-! ## The tails -/

theorem zero_foes {ex : List UInt16} (h : (foes ex small).Still r r') (z : r 0x756 = 0) : r' 0x756 = 0 :=
  (shrunk (List.mem_append_right _ mem_small) h).elim (fun e => e.trans z) id
theorem zero_struck {vs : List UInt8} (h : Struck vs r r') (z : r 0x756 = 0) : r' 0x756 = 0 :=
  (h.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide)).trans z

theorem zero_rest {ex : List UInt16}
    (t : Trip true true (foes ex small) [(.opt, Struck [0xB], foes ex small), (.must, LoadEff A, foes ex small)] r r') (z : r 0x756 = 0) : r' 0x756 = 0 := by
  refine Trip.inv (fun r => r 0x756 = 0) (fun m hm x y s => ?_) (fun e he x y s => ?_) t z
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact zero_foes s
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact zero_struck s
    · exact fun z => (s.2 _ (by decide)).trans z

theorem zero_anim (t : Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailAnim) r r') (z : r 0x756 = 0) : r' 0x756 = 0 := by
  obtain ⟨x, y, h1, ⟨_, _, _, h2⟩, t⟩ := Trip.must t
  exact zero_rest t ((h2 _ (by decide) (by decide)).trans (zero_foes h1 z))

/-- From the fact at `$AF6D` on. -/
theorem alts_tail {alts : List Cells} {m : Follow} (t : Trip true true m (effs2 [((.must : Kind), factJoint A k.lim 0xAF6D alts, foes [0x70B, 0x756] []),
    (.must, k.loadJ, foes [0x70B, 0x756] [])]) r r') : ∃ y : Ram, (∃ l ∈ alts, ∀ c ∈ l, c.2.mem (y c.1) = true) ∧ r' 0x756 = y 0x756 ∧ r' 0x0E = y 0x0E := by
  obtain ⟨a, b, _, h2, t⟩ := t.must
  obtain ⟨c, d, h3, h4, t⟩ := t.must
  have h2 : b = a ∧ ∃ l ∈ alts, ∀ c ∈ l, c.2.mem (a c.1) = true := h2
  obtain ⟨rfl, f⟩ := h2
  have e {i : UInt16} (hi : i ∈ [0x756, 0x0E]) : r' i = b i := by
    have k1 : ∀ i ∈ [(0x756 : UInt16), 0x0E], i ∈ (foes [0x70B, 0x756] []).held := by decide
    have k2 : ∀ i ∈ [(0x756 : UInt16), 0x0E], i ∈ loadAll := by decide
    rw [t.2.1 i (k1 i hi), h4.2 i (k2 i hi), h3.1 i (k1 i hi)]
  exact ⟨b, f, e (by decide), e (by decide)⟩

theorem slight_open (t : Trip true true openMode (effs2 k.tailOpen) r r') : Slight r' := by
  have last {m : Follow} {x : Ram} (t : Trip true true m (effs2 [((.must : Kind), factJoint A k.lim 0xAF6D openAlts, foes [0x70B, 0x756] []),
      (.must, k.loadJ, foes [0x70B, 0x756] [])]) x r') : Slight r' := by
    obtain ⟨y, ⟨l, hl, f⟩, e6, eE⟩ := alts_tail t
    simp only [openAlts, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact fun _ => e6.trans (by simpa [VS.mem] using f _ List.mem_cons_self)
    · have f := f _ List.mem_cons_self
      rw [← eE] at f
      rintro (e | e) <;> rw [e] at f <;> exact absurd f (by decide)
  rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> exact last t

/-- Behind the first station `$0E` does not become $A. -/
theorem calm_rest {ex ex' : List UInt16} {m : Follow} (hm : 0x0E ∈ m.held)
    (t : Trip true true m [(.opt, Struck [0xB], foes ex small), (.must, LoadEff A, foes ex' small)] r r') (h : r 0x0E ≠ 0xA) : r' 0x0E ≠ 0xA := by
  refine Trip.inv (fun r => r 0x0E ≠ 0xA) (fun m' hm' x y s => ?_) (fun e he x y s => ?_) t h
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm'
    have k1 : ∀ ex : List UInt16, 0x0E ∈ (foes ex small).held := fun ex => by simp [foes]
    rcases hm' with rfl | rfl | rfl
    · rw [s.1 _ hm]; exact id
    · rw [s.1 _ (k1 _)]; exact id
    · rw [s.1 _ (k1 _)]; exact id
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · intro _ e
      have := s.1
      rw [e] at this; exact absurd this (by decide)
    · rw [s.2 _ (by decide)]; exact id

theorem hurts_tail (t : Trip true true (foes [0x70B] []) (effs2 k.tailHurts) r r') (h8 : r 0x0E ≠ 0xA) (h : r' 0x0E = 0xA) : r' 0x756 = 0 := by
  rcases Trip.opt t with t | ⟨x, y, _, e, t⟩
  · -- he was not hurt at the first station: behind it only dying and the loader follow
    exact absurd h (calm_rest (by decide) t h8)
  · have e : Struck [9, 0xA, 0xB, 0xC] x y ∧ (y 0x0E = 0xA → y 0x756 = 0) := e
    by_cases hy : y 0x0E = 0xA
    · exact zero_rest t (e.2 hy)
    · exact absurd h (calm_rest (List.mem_append_left _ (List.mem_append_right _ (by decide))) t hy)

theorem Kit.need_hurts (hb : k.watch → b ≤ top) (T : Truck k.watch A.listEnd b s l r) : Needs2 (foes [0x70B] []) k.tailHurts r :=
  tail_needs hb k.room (fun m' hm => by
      simp only [Area.Kit.tailHurts, Area.Kit.tailStill, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
      rcases hm with rfl | rfl <;> exact foes_holds _) (fun j hj => by
      simp only [Area.Kit.tailHurts, Area.Kit.tailStill, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨fun _ _ h => struck_loads h.1, fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => h.1, k.stage⟩) T

theorem keep_hurts : Keeping (foes [0x70B] []) k.tailHurts := by
  constructor
  · simp only [Area.Kit.tailHurts, List.map_cons, List.mem_cons]
    rintro m' (rfl | rfl | h)
    · exact foes_sinks
    · exact foes_sinks
    · exact keep_still.1 m' (List.mem_cons_of_mem _ h)
  · simp only [Area.Kit.tailHurts, List.mem_cons]
    rintro j (rfl | h) x y s q
    · exact struck_sinks (by decide) s.1
    · exact keep_still.2 j h x y s q

/-! ## The heads -/

theorem zero_frozen {m : Follow} (hm : 0x756 ∈ m.held) (t : Trip false true waiting (effs2 (k.frozen m)) r r') (z : r 0x756 = 0) : r' 0x756 = 0 := by
  obtain ⟨y, _, _, e, _, _, st⟩ := frozen_head t
  exact (st.1 _ hm).trans ((e _ (by decide)).trans z)
theorem truck_frozen {m : Follow} (hm : ∀ a ∈ loading.held, a ∈ m.held) (t : Trip false true waiting (effs2 (k.frozen m)) r r')
    (T : Truck k.watch A.listEnd b s l r) : Truck k.watch A.listEnd (b + 3) s (l + 3) r' := by
  obtain ⟨y, _, ld, _, _, _, st⟩ := frozen_head t
  exact ((T.congr ld).congr fun a ha => st.1 a (hm a ha)).mono (by omega) (Nat.le_refl _) (by omega)

theorem zero_moving {x y : Ram} (h : (moving [0x756]).Still x y) (z : x 0x756 = 0) : y 0x756 = 0 := (h.1 _ (by decide)).trans z

theorem zero_runs {t j : Joint A} (ht : ∀ x y, t.eff x y → y 0x756 = x 0x756) (hj : ∀ x y, j.eff x y → y 0x756 = x 0x756)
    (tr : Trip false true waiting (effs2 (k.runs t j [0x756])) r r') (z : r 0x756 = 0) : r' 0x756 = 0 := by
  refine Trip.inv (fun r => r 0x756 = 0) (fun m hm x y s => ?_) (fun e he x y s => ?_) tr z
  · simp only [effs2, Area.Kit.runs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun z => (s.1 _ (by decide)).trans z
    · exact fun z => (s.1 _ (by decide)).trans z
    · exact fun z => (s.1 _ (by decide)).trans z
    · exact zero_moving s
    · exact zero_moving s
    · exact zero_moving s
    · exact zero_moving s
  · simp only [effs2, Area.Kit.runs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · have s : y = x := s
      rw [s]; exact id
    · exact fun z => (ht _ _ s).trans z
    · exact fun z => (hj _ _ s).trans z
    · exact fun z => (k.aim_eff _ _ s _ (by decide)).trans z
    · exact fun z => ((k.sink_eff _ _ s).2.2 _ (by decide) (by decide)).trans z
    · exact fun z => (s.1 _ (by decide)).trans z

theorem moving_less (x y : Ram) (h : (moving [0x756]).Still x y) : (moving []).Still x y :=
  ⟨fun a ha => h.1 a (by simp only [moving, List.append_nil] at ha ⊢; exact List.mem_append_left _ ha), h.2⟩
theorem runs_held {t j : Joint A} : Finer (effs2 (k.runs t j [])) (effs2 (k.runs t j [0x756])) :=
  ⟨⟨rfl, fun _ _ h => h, fun _ _ h => h⟩, ⟨rfl, fun _ _ h => h, fun _ _ h => h⟩, ⟨rfl, fun _ _ h => h, moving_less⟩, ⟨rfl, fun _ _ h => h, moving_less⟩,
    ⟨rfl, fun _ _ h => h, moving_less⟩, ⟨rfl, fun _ _ h => h, moving_less⟩, True.intro⟩
theorem runs_less {t j : Joint A} (tr : Trip false true waiting (effs2 (k.runs t j [0x756])) r r') : Trip false true waiting (effs2 (k.runs t j [])) r r' :=
  tr.coarser (fun _ _ h => h) runs_held
theorem needs_held {t j : Joint A} (h : Needs2 waiting (k.runs t j []) r) : Needs2 waiting (k.runs t j [0x756]) r :=
  h.finer (fun _ _ h => h) runs_held ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, True.intro⟩

theorem tick_756 (x y : Ram) (h : k.tickJ.eff x y) : y 0x756 = x 0x756 := (show Tocked x y from h).2.2.2 _ (by decide) (by decide)
theorem inc_756 (x y : Ram) (h : k.incJ.eff x y) : y 0x756 = x 0x756 := (show Counted x y from h).2 _ (by decide)
theorem move_756 (x y : Ram) (h : k.moveJ.eff x y) : y 0x756 = x 0x756 := (show Stepped x y from h).same _ (by decide) (by decide)
theorem size_756 (x y : Ram) (h : k.sizeJ.eff x y) : y 0x756 = x 0x756 := (show Sizing x y from h).same _ (by decide) (by decide)

/-! ## The frames -/

theorem engine_sinks {r : Ram} (h : r 0x0E = 8 ∨ r 0x0E = 0xA) : Sinks r := fun e => by rcases h with h | h <;> rw [h] at e <;> cases e

/-- **A frame from normal control, at any size, that hurts him.** -/
theorem Area.SmallChecks.strikes (S : A.SmallChecks k) (K : A.Checks k) (R : Runner k.lane N F) (hn : n < N) {c c' : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat}
    (t : Tick A.spec c m c') (hA : c'.p.ram 0x0E = 0xA) : c'.p.ram 0x756 = 0 := by
  have dk := k.dry _ he.ram.mem
  refine ((K.step (P := fun r => r 0x0E = 0xA → r 0x756 = 0) (Q := fun _ => True) K.h8 S.tHurts (by decide) he ?_ (Kit.loose_needs R hn T hl h dk) (fun r' t e => ?_)
    (fun s kn t => ⟨(Kit.loose_head R hn t T hl h dk).1, trivial⟩) (fun s T => Kit.need_hurts hb T) (fun s r' kn t T _ => hurts_tail t (by rcases (back_zero k.downs_ok kn).2 with (e | e) | e <;> rw [e] <;> decide))
    (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_hurts (engine_sinks (.inl h.engine))).2 m c' t).2.ram.2.1 hA
  · simp only [st8, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, h.engine, h.timer, h.size]
  · have q := waiting_quiet (gate_end t (by simp))
    rw [q.keep _ (by decide), h.engine] at e; cases e

/-- **A frame from normal control of a Mario who is small.** -/
theorem Area.SmallChecks.walks (K : A.Checks k) (R : Runner k.lane N F) (hn : n < N) {c c' : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (z : c.p.ram 0x756 = 0) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat}
    (t : Tick A.spec c m c') : Slight c'.p.ram := by
  have dk := k.dry _ he.ram.mem
  refine ((K.step (P := Slight) (Q := fun _ => True) K.hOpen K.tOpen (by decide) he ?_ (needs_held (Kit.loose_needs R hn T hl h dk)) (fun r' t _ => ?_)
    (fun s kn t => ⟨(Kit.loose_head R hn (runs_less t) T hl h dk).1, trivial⟩) (fun s T => Kit.need_open hb T) (fun s r' kn t T _ => slight_open t)
    (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_open (engine_sinks (.inl h.engine))).2 m c' t).2.ram.2.1
  · simp only [stOpen, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl | rfl) <;> simp [VS.mem, h.engine, h.timer, h.size, z]
  · exact ((waiting_quiet (gate_end t (by simp))).keep _ (by decide)).trans z

theorem small_known {st : Cells} (h : ∀ d ∈ st, d.2.mem (r d.1) = true) (z : r 0x756 = 0) : ∀ d ∈ stSmall st, d.2.mem (r d.1) = true := by
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · exact h d hd
  · rw [List.mem_singleton.1 hd]; simp [VS.mem, z]

/-- **A frame of an injury.** -/
theorem Area.SmallChecks.aches (S : A.SmallChecks k) (K : A.Checks k) (hN : 40 * 256 + 640 * n + 768 < 41728 + k.lane * 256) {c c' : Plan.Core} (he : Entry A.Between c)
    (B : Hurting n c.p.ram) (z6 : c.p.ram 0x756 = 0) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat}
    (t : Tick A.spec c m c') : Slight c'.p.ram := by
  obtain ⟨g, a, St⟩ := id B
  have sk := engine_sinks (.inr a)
  have lt := (c.p.ram 0x747).toNat_lt
  have wide {a : UInt8} (h : a.toNat ≤ (c.p.ram 0x747).toNat) : within a 0xFF (c.p.ram 0x747) = true := within_iff.2 ⟨h, by show _ ≤ 255; omega⟩
  have num {v : UInt8} (h : (c.p.ram 0x747).toNat = v.toNat) : c.p.ram 0x747 = v := UInt8.toNat_inj.1 h
  let Q : Ram → Prop := fun r => r 0x756 = 0
  have p1 {R' : Ram → Ram → Prop} {m' : Follow} {es : List (Kind × (Ram → Ram → Prop) × Follow)} (h : ∀ s ∈ es, s.1 ≠ .gate) (r' : Ram)
      (t : Trip true false waiting ((.must, fun r r' => r' = r, waiting) :: (.gate, R', m') :: es) c.p.ram r') : Slight r' :=
    fun _ => ((waiting_quiet (gate_end t h)).keep _ (by decide)).trans z6
  have none_ : ∀ s ∈ ([] : List (Kind × (Ram → Ram → Prop) × Follow)), s.1 ≠ .gate := fun s hs => absurd hs List.not_mem_nil
  have ng : ∀ (j : Joint A), ∀ s ∈ (effs2 [((.each, j, moving [0x756]) : Station A), (.opt, k.aim, moving [0x756]),
      (.opt, k.sink, moving [0x756]), (.opt, pushJoint A k.lim k.push, pushed [0x756])]), s.1 ≠ .gate := by intro j; simp [effs2]
  have eA : ∀ s r', Knows (lastAnim k.downs) s → Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailAnim) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Q s → Slight r' := fun s r' _ t _ h _ => zero_anim t h
  have eS : ∀ s r', Knows (lastSize k.downs) s → Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailSize) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Q s → Slight r' := fun s r' _ t _ h _ => zero_rest t h
  have eZ : ∀ s r', Knows (lastStill k.downs) s → Trip true true (foes [0x70B] small) (effs2 k.tailStill) s r' → Truck k.watch A.listEnd (b + 3) s0 (l + 3) s →
      Q s → Slight r' := fun s r' _ t _ h _ => zero_rest t h
  obtain ⟨hu, s⟩ : 0xC9 ≤ (c.p.ram 0x747).toNat ∧ Size 0xF0 c.p.ram := by
    rcases St with S | S | S
    · have := S.1; rw [a] at this; cases this
    · have := S.1; rw [a] at this; cases this
    · exact ⟨S.2.1, S.2.2.2⟩
  have q3 : (c.p.ram 0x09 &&& 3).toNat ≤ 3 := by
    have : (c.p.ram 0x09 &&& 3) ≤ 3 := by generalize c.p.ram 0x09 = u; bv_decide
    exact UInt8.le_iff_toNat_le.1 this
  have sw : ∀ a ∈ loading.held, a ∈ swelling.held := by decide
  have ww : ∀ a ∈ loading.held, a ∈ waiting.held := by decide
  have wk : ∀ a ∈ loading.held, a ∈ waking.held := by decide
  by_cases u5 : (c.p.ram 0x747).toNat = 0xC9
  · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
    refine ((K.step (P := Slight) (Q := fun _ => True) S.last K.tOpen (by decide) he (small_known ?_ z6) frozen_needs (p1 none_)
      (fun s kn t => ⟨truck_frozen wk t T, trivial⟩) (fun s T => Kit.need_open hb T)
      (fun s r' kn t T _ => slight_open t) (keep_frozen (by decide)) keep_open sk).2 m c' t).2.ram.2.1
    simp only [stLast, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl) <;> simp [VS.mem, a, z, num (v := 0xC9) u5]
  by_cases u1 : (c.p.ram 0x747).toNat = 0xF1
  · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
    rcases due_cases (c.p.ram 9) with p | p
    · refine ((K.step (P := Slight) (Q := Q) K.firstAnimA K.tAnim (by decide) he ?_ frozen_needs (p1 none_)
        (fun s kn t => ⟨truck_frozen sw t T, zero_frozen (by decide) t z6⟩) (fun s T => Kit.need_anim hb T) eA (keep_frozen (by decide)) keep_anim sk).2 m c' t).2.ram.2.1
      simp only [stFirst, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · simp [VS.mem, num (v := 0xF1) u1]
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
    · refine ((K.step (P := Slight) (Q := Q) K.firstSizeA K.tSize (by decide) he ?_ frozen_needs (p1 none_)
        (fun s kn t => ⟨truck_frozen sw t T, zero_frozen (by decide) t z6⟩) (fun s T => Kit.need_size hb T) eS (keep_frozen (by decide)) keep_size sk).2 m c' t).2.ram.2.1
      simp only [stFirst, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · simp [VS.mem, num (v := 0xF1) u1]
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
  by_cases u2 : 0xF2 ≤ (c.p.ram 0x747).toNat
  · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
    refine ((K.step (P := Slight) (Q := Q) K.hA K.tStill (by decide) he ?_ frozen_needs (p1 none_)
      (fun s kn t => ⟨truck_frozen ww t T, zero_frozen (by decide) t z6⟩) (fun s T => Kit.need_still hb T) eZ (keep_frozen (by decide)) keep_still sk).2 m c' t).2.ram.2.1
    simp only [stA, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl)
    · simp [VS.mem, a]
    · exact mem_bytes.2 (wide u2)
    · simp [VS.mem, z]
  have hu : 0xCA ≤ (c.p.ram 0x747).toNat ∧ (c.p.ram 0x747).toNat ≤ 0xF0 := by omega
  have w : within 0xCA 0xF0 (c.p.ram 0x747) = true := within_iff.2 hu
  have need := Kit.need_tock_far (k := k) hN T hl g St a hu
  rcases s with z | ⟨z, _⟩
  · refine ((K.step (P := Slight) (Q := Q) S.hurt K.tStill (by decide) he (small_known ?_ z6) (needs_held (need.2 z)) (p1 (ng _))
      (fun s kn t => ⟨(Kit.hurt_head (runs_less t) T hl g St z a hu).1, zero_runs tick_756 move_756 t z6⟩)
      (fun s T => Kit.need_still hb T) eZ (keep_runs (fun _ _ => sinks_tick) fun _ _ => sinks_move) keep_still sk).2 m c' t).2.ram.2.1
    simp only [stHurt, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl)
    · simp [VS.mem, a]
    · exact mem_bytes.2 w
    · simp [VS.mem, z]
  · have H {s : Ram} (t : Trip false true waiting (effs2 (k.runs k.tickJ k.sizeJ [0x756])) c.p.ram s) : Truck k.watch A.listEnd (b + 3) s0 (l + 3) s ∧ Q s :=
      ⟨(Kit.shrink_head (runs_less t) T hl g St a hu).1, zero_runs tick_756 size_756 t z6⟩
    rcases due_cases (c.p.ram 9) with p | p
    · refine ((K.step (P := Slight) (Q := Q) S.shrinkAnim K.tAnim (by decide) he (small_known ?_ z6) (needs_held need.1) (p1 (ng _))
        (fun s kn t => H t) (fun s T => Kit.need_anim hb T) eA (keep_runs (fun _ _ => sinks_tick) fun _ _ => sinks_size) keep_anim sk).2 m c' t).2.ram.2.1
      simp only [stShrink, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · exact mem_bytes.2 w
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
    · refine ((K.step (P := Slight) (Q := Q) S.shrinkSize K.tSize (by decide) he (small_known ?_ z6) (needs_held need.1) (p1 (ng _))
        (fun s kn t => H t) (fun s T => Kit.need_size hb T) eS (keep_runs (fun _ _ => sinks_tick) fun _ _ => sinks_size) keep_size sk).2 m c' t).2.ram.2.1
      simp only [stShrink, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · exact mem_bytes.2 w
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
end

#print axioms Area.SmallChecks.strikes
#print axioms Area.SmallChecks.walks
#print axioms Area.SmallChecks.aches
end Smb.Level.Play
