import Smb.Level.Pipe.SizeFrame

/-!
# A Mario who grows stands still

`Area.Checks.grows`: when a frame of a Mario in normal control with `$756` = 0 ends with engine routine 9 (he has touched a mushroom), the timer `$747` is at
255. `Area.Checks.growing`: while the timer is above `$C5` he stays in that routine and the timer goes down by one at most, or he dies. So he is not in a pipe
for 58 frames. The checks are those of `Area.Checks`.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X readX)

/-- He has been hit for the last time. -/
def Dies (r : Ram) : Prop := r 0x0E = 0xB ∧ r 0x756 = 0

/-- He grows, and the timer is at `u` or above; or he dies. -/
def Grows (u : Nat) (r : Ram) : Prop := r 0x0E = 9 ∧ u ≤ (r 0x747).toNat ∨ Dies r

theorem Grows.mono {u v : Nat} {r : Ram} (h : Grows u r) (l : v ≤ u) : Grows v r := h.imp (fun h => ⟨h.1, Nat.le_trans l h.2⟩) id

theorem Grows.engine {u : Nat} {r : Ram} (h : Grows u r) : r 0x0E = 9 ∨ r 0x0E = 0xB := h.imp (·.1) (·.1)

section
variable {F : Nat → X → Nat → Prop} {n : Nat} {r r' : Ram} {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {u : Nat}

theorem grows_foes {ex : List UInt16} (s : (foes ex small).Still r r') (h : Grows u r) : Grows u r' := by
  have e {a : UInt16} (h : a ∈ [9, 0x0E, 0x747]) : r' a = r a := (foes_quiet s).keep a (List.mem_append_left _ h)
  rcases h with h | h
  · exact .inl ⟨(e (by decide)).trans h.1, by rw [e (by decide)]; exact h.2⟩
  · exact .inr ⟨(e (by decide)).trans h.1, (shrunk (List.mem_append_right _ mem_small) s).elim (fun e => e.trans h.2) id⟩

theorem grows_struck (s : Struck [0xB] r r') : Grows u r' := by
  have e : r' 0x0E = 0xB := by simpa using s.1
  exact .inr ⟨e, s.2.2.2.2.2 e⟩

theorem grows_load (s : LoadEff A r r') (h : Grows u r) : Grows u r' := by
  have e {a : UInt16} (h : a ∈ loadAll) : r' a = r a := s.2 a h
  rcases h with h | h
  · exact .inl ⟨(e (by decide)).trans h.1, by rw [e (by decide)]; exact h.2⟩
  · exact .inr ⟨(e (by decide)).trans h.1, (e (by decide)).trans h.2⟩

theorem grows_still (t : Trip true true (foes [0x70B] small) (effs2 k.tailStill) r r') : Grows u r → Grows u r' := by
  refine Trip.inv (Grows u) (fun m' hm x y s => ?_) (fun e he x y s => ?_) t
  · simp only [effs2, Area.Kit.tailStill, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact grows_foes s
  · simp only [effs2, Area.Kit.tailStill, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact fun _ => grows_struck s
    · exact grows_load s

theorem grows_size (t : Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailSize) r r') : Grows u r → Grows u r' := by
  refine Trip.inv (Grows u) (fun m' hm x y s => ?_) (fun e he x y s => ?_) t
  · simp only [effs2, Area.Kit.tailSize, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact grows_foes s
  · simp only [effs2, Area.Kit.tailSize, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact fun _ => grows_struck s
    · exact grows_load s

theorem grows_anim (t : Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailAnim) r r') (h : Grows u r) : Grows u r' := by
  obtain ⟨x, y, h1, ⟨_, _, _, g4⟩, t⟩ := Trip.must t
  refine grows_size t ?_
  have o {a : UInt16} (e : a ≠ 0x70B ∧ a ≠ 0x70D) : y a = x a := g4 a e.1 e.2
  rcases grows_foes h1 h with h | h
  · exact .inl ⟨(o (by decide)).trans h.1, by rw [o (by decide)]; exact h.2⟩
  · exact .inr ⟨(o (by decide)).trans h.1, (o (by decide)).trans h.2⟩

/-- The head of a frame in which he is frozen. -/
theorem grows_head {m : Follow} (h1 : 0x0E ∈ m.held) (h2 : 0x747 ∈ m.held) (t : Trip false true waiting (effs2 (k.frozen m)) r r') (h : r 0x0E = 9) :
    Grows ((r 0x747).toNat - 1) r' := by
  obtain ⟨y, _, _, e, u, _, st⟩ := frozen_head t
  refine .inl ⟨(st.1 _ h1).trans ((e _ (by decide)).trans h), ?_⟩
  rw [st.1 _ h2]; omega

/-- **He goes on growing**, and the timer goes down by one at most. -/
theorem Area.Checks.growing {b l : Nat} (K : A.Checks k) {c : Plan.Core} (he : Entry A.Between c) (B : Before F n c.p.ram) (e9 : c.p.ram 0x0E = 9)
    (hu : 0xC6 ≤ (c.p.ram 0x747).toNat) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top)
    {m : Nat} {c' : Plan.Core} (t : Tick A.spec c m c') : Grows ((c.p.ram 0x747).toNat - 1) c'.p.ram := by
  have sk : Sinks c.p.ram := Sinks.of_ne (by rintro (e | e) <;> rw [e9] at e <;> cases e)
  have lt := (c.p.ram 0x747).toNat_lt
  have up {r : Ram} (T : Truck k.watch A.listEnd b s0 l r) : Truck k.watch A.listEnd (b + 3) s0 (l + 3) r := T.mono (by omega) (Nat.le_refl _) (by omega)
  have num {v : UInt8} (h : (c.p.ram 0x747).toNat = v.toNat) : c.p.ram 0x747 = v := UInt8.toNat_inj.1 h
  obtain ⟨g, a, _, _, s⟩ : Hale c.p.ram ∧ c.p.ram 0x0E = 9 ∧ 0xC5 ≤ (c.p.ram 0x747).toNat ∧ True ∧ Size 0xF8 c.p.ram := by
    rcases B with (h | h) | h | ⟨g, (h | h | h) | h | h⟩
    · rw [e9] at h; cases h
    · rw [e9] at h; cases h
    · have := h.1; rw [e9] at this; cases this
    · exact ⟨g, h.1, h.2.1, trivial, h.2.2.2⟩
    all_goals (have := h.1; rw [e9] at this; cases this)
  have p1 {m : Follow} (r' : Ram) (t : Trip true false waiting (effs2 (k.frozen m)) c.p.ram r') : Grows ((c.p.ram 0x747).toNat - 1) r' := by
    have e := gate_end t (by simp)
    exact .inl ⟨(e.1 _ (by decide)).trans a, by rw [e.1 _ (by decide)]; omega⟩
  -- the loader in a frozen head
  have tr {m : Follow} (hm : ∀ a ∈ loading.held, a ∈ m.held) {s : Ram} (t : Trip false true waiting (effs2 (k.frozen m)) c.p.ram s) :
      Truck k.watch A.listEnd (b + 3) s0 (l + 3) s := by
    obtain ⟨y, _, ld, _, _, _, st⟩ := frozen_head t
    exact up ((T.congr ld).congr fun a ha => st.1 a (hm a ha))
  have w1 : ∀ a ∈ loading.held, a ∈ waiting.held := by decide
  have w2 : ∀ a ∈ loading.held, a ∈ swelling.held := by decide
  by_cases u9 : (c.p.ram 0x747).toNat = 0xF9
  · have z : c.p.ram 0x70B = 0 := by rcases s with s | ⟨_, _, _, _⟩; exact s; omega
    rcases due_cases (c.p.ram 9) with p | p
    · refine ((K.step (P := Grows ((c.p.ram 0x747).toNat - 1)) (Q := Grows ((c.p.ram 0x747).toNat - 1)) K.firstAnim9 K.tAnim (by decide) he ?_ frozen_needs p1
        (fun s _ t => ⟨tr w2 t, grows_head (by decide) (by decide) t a⟩) (fun s T => Kit.need_anim hb T) (fun s r' _ t _ q => grows_anim t q)
        (keep_frozen (by decide)) keep_anim sk).2 m c' t).2.ram.2.1
      simp only [stFirst, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · simp [VS.mem, num (v := 0xF9) u9]
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
    · refine ((K.step (P := Grows ((c.p.ram 0x747).toNat - 1)) (Q := Grows ((c.p.ram 0x747).toNat - 1)) K.firstSize9 K.tSize (by decide) he ?_ frozen_needs p1
        (fun s _ t => ⟨tr w2 t, grows_head (by decide) (by decide) t a⟩) (fun s T => Kit.need_size hb T) (fun s r' _ t _ q => grows_size t q)
        (keep_frozen (by decide)) keep_size sk).2 m c' t).2.ram.2.1
      simp only [stFirst, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · simp [VS.mem, num (v := 0xF9) u9]
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
  rcases s with z | ⟨z, u8, _⟩
  · have w : within 0xC6 0xFF (c.p.ram 0x747) = true := within_iff.2 ⟨hu, by show _ ≤ 255; omega⟩
    refine ((K.step (P := Grows ((c.p.ram 0x747).toNat - 1)) (Q := Grows ((c.p.ram 0x747).toNat - 1)) K.h9 K.tStill (by decide) he ?_ frozen_needs p1
      (fun s _ t => ⟨tr w1 t, grows_head (by decide) (by decide) t a⟩) (fun s T => Kit.need_still hb T) (fun s r' _ t _ q => grows_still t q)
      (keep_frozen (by decide)) keep_still sk).2 m c' t).2.ram.2.1
    simp only [st9, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl)
    · simp [VS.mem, a]
    · refine mem_bytes.2 ?_
      rw [Bool.and_eq_true, bne_iff_ne]
      exact ⟨w, fun e => u9 (by rw [e]; rfl)⟩
    · simp [VS.mem, z]
  · have w : within 0xC6 0xF8 (c.p.ram 0x747) = true := within_iff.2 ⟨hu, by show _ ≤ 0xF8; omega⟩
    rcases due_cases (c.p.ram 9) with p | p
    · refine ((K.step (P := Grows ((c.p.ram 0x747).toNat - 1)) (Q := Grows ((c.p.ram 0x747).toNat - 1)) K.growAnim K.tAnim (by decide) he ?_ frozen_needs p1
        (fun s _ t => ⟨tr w1 t, grows_head (by decide) (by decide) t a⟩) (fun s T => Kit.need_anim hb T) (fun s r' _ t _ q => grows_anim t q)
        (keep_frozen (by decide)) keep_anim sk).2 m c' t).2.ram.2.1
      simp only [stGrow, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · exact mem_bytes.2 w
      · simp [VS.mem, z]
      · exact mem_bytes.2 p
    · refine ((K.step (P := Grows ((c.p.ram 0x747).toNat - 1)) (Q := Grows ((c.p.ram 0x747).toNat - 1)) K.growSize K.tSize (by decide) he ?_ frozen_needs p1
        (fun s _ t => ⟨tr w1 t, grows_head (by decide) (by decide) t a⟩) (fun s T => Kit.need_size hb T) (fun s r' _ t _ q => grows_size t q)
        (keep_frozen (by decide)) keep_size sk).2 m c' t).2.ram.2.1
      simp only [stGrow, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl)
      · simp [VS.mem, a]
      · exact mem_bytes.2 w
      · simp [VS.mem, z]
      · exact mem_bytes.2 p

/-! ## Where it begins -/

/-- He is in control, or on his way down, or he has just been touched: by a mushroom, or for the last time. -/
def Begun (r : Ram) : Prop := r 0x747 = 0xFF ∧ (r 0x0E = 9 ∨ r 0x0E = 0xB) ∨ Down r ∨ r 0x0E = 8

theorem begun_same (e : ∀ a ∈ [0x747, 0x0E], r' a = r a) (h : Begun r) : Begun r' := by
  unfold Begun Down; rw [e 0x747 (by decide), e 0x0E (by decide)]; exact h

theorem begun_foes {ex : List UInt16} {lo : Cells} (s : (foes ex lo).Still r r') : Begun r → Begun r' :=
  begun_same fun a ha => (foes_quiet s).keep a (List.mem_append_left _ (by revert a; decide))

theorem begun_open (t : Trip true true openMode (effs2 k.tailOpen) r r') : Begun r → Begun r' := by
  refine Trip.inv Begun (fun m' hm x y s => ?_) (fun e he x y s => ?_) t
  · simp only [effs2, Area.Kit.tailOpen, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact begun_foes s
  · simp only [effs2, Area.Kit.tailOpen, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact fun _ => .inl ⟨s.2.1, by simpa using s.1⟩
    · exact fun _ => .inl ⟨s.2.1, .inr (by simpa using s.1)⟩
    · have s : y = x := s.1
      rw [s]; exact id
    · exact begun_same fun a ha => s.2 a (by revert a; decide)

/-- **The frame of the mushroom**, from normal control with `$756` = 0. -/
theorem Area.Checks.grows {N b l : Nat} (K : A.Checks k) (R : Runner k.lane N F) (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N)
    {c : Plan.Core} (he : Entry A.Between c) (B : Calm F n c.p.ram) (z : c.p.ram 0x756 = 0) (T : Truck k.watch A.listEnd b s0 l c.p.ram)
    (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat} {c' : Plan.Core} (t : Tick A.spec c m c') : Begun c'.p.ram := by
  have dk := k.dry _ he.ram.mem
  have size : c.p.ram 0x70B = 0 := B.run.elim (·.size) (·.size)
  have h8 := B.engine
  have truck {s : Ram} (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [0x756])) c.p.ram s) : Truck k.watch A.listEnd (b + 3) s0 (l + 3) s := by
    rcases B.run with h | h
    · refine (Kit.back_head (Trip.coarser (fun _ _ h => h) ?_ t) T hl B.hale h h8).1
      have mv (x y : Ram) (h : (moving [0x756]).Still x y) : (moving []).Still x y :=
        ⟨fun a ha => h.1 a (by simp only [moving, List.append_nil] at ha ⊢; exact List.mem_append_left _ ha), h.2⟩
      exact ⟨⟨rfl, fun _ _ h => h, fun _ _ h => h⟩, ⟨rfl, fun _ _ h => h, fun _ _ h => h⟩, ⟨rfl, fun _ _ h => h, mv⟩, ⟨rfl, fun _ _ h => h, mv⟩,
        ⟨rfl, fun _ _ h => h, mv⟩, ⟨rfl, fun _ _ h => h, mv⟩, True.intro⟩
    · exact (Kit.open_head R hn t T hl B.hale h h8 dk).1
  refine ((K.step (P := Begun) (Q := Begun) K.hOpen K.tOpen (by decide) he ?_
    (Kit.need_count hN hn T hl B.hale size h8 (by simp) (B.run.imp (·.pot) fun h => ⟨F, R, h, dk⟩))
    (fun r' t => ?_) (fun s kn t => ⟨truck t, .inr (open_engine k.downs_ok kn)⟩) (fun s T => Kit.need_open hb T)
    (fun s r' _ t _ q => begun_open t q) (keep_runs (fun _ _ => sinks_inc) fun _ _ => sinks_move) keep_open (Sinks.of_ne B.up)).2 m c' t).2.ram.2.1
  · simp only [stOpen, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl | rfl) <;> simp [VS.mem, h8, B.timer, size, z]
  · exact .inr (.inr ((gate_end t (by simp)).1 _ (by decide) |>.trans h8))

theorem Begun.grows (h : Begun r) (B : Before F n r) (up : ¬ Down r) (e8 : r 0x0E ≠ 8) : Grows 255 r := by
  rcases h with ⟨u, e | e⟩ | h | h
  · exact .inl ⟨e, by rw [u]; decide⟩
  · rcases B with h | h | ⟨_, (h | h | h) | h | h⟩
    · exact absurd h up
    · exact .inr h
    all_goals (have := h.1; rw [e] at this; cases this)
  · exact absurd h up
  · exact absurd h e8
end

#print axioms Area.Checks.growing
#print axioms Area.Checks.grows
end Smb.Level.Play
