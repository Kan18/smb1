import Smb.Level.Surface.CastleStrideState
import Smb.Level.Surface.CastleSlide
import Smb.Level.Play.CastleStep

/-!
# A movement behind the pole is one of the abstract walk's

`Walking.castle`: if the abstract walk (`Castle`) is `i` frames in at `r`, and `Moved` leads to `e`, then it is `i + 1` frames in at `e`, with nothing that pushes him.
`Walking.room`: up to frame 125 he comes to pixel `$CC2` at most. `Early k`: his next `k` movements are on the block.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)
open Smb.Exec.Launch Stride
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Bound.Opening33 (X readX stepX stopped)

/-! ## The place -/

def Pacer.pos (s : Pacer) : Nat := s.px * 16 + s.nib

theorem moved_pos (s : Pacer) : s.moved.pos = s.pos + s.moved.v.toNat := by
  show (s.px * 16 + s.nib + s.moved.v.toNat) / 16 * 16 + (s.px * 16 + s.nib + s.moved.v.toNat) % 16 = _
  unfold Pacer.pos; omega

theorem edge_word : (edges.all fun n => pos16 (n / 256).toUInt8 (n % 256).toUInt8 == n.toUInt16 && decide (n < 0xCA2)) = true := by native_decide

theorem pace_word (lp lx px sub : UInt8) (h : pos16 lp lx < pos16 0x0C px) (hl : pos16 lp lx < 0xCA2) (a b c d e f g : UInt8) :
    q32 ⟨0x0C, px, sub, lp, lx, a, b, c, d, e, f, g, 0⟩ = (0xC00 + px.toUInt32) * 256 + sub.toUInt32 := by
  simp only [q32, HC.D, HC.L, HC.P, pos16] at *
  bv_decide

theorem pace_at {s : Pacer} {xs : List UInt8} {r : Ram} {n : Nat} (k : Known (s.cells xs) r) (hp : s.px < 0x100) (hs : s.nib < 16) (hn : n ∈ edges)
    (e : Known (edgeCells n) r) (far : n + 0x22 ≤ 0xC00 + s.px) : pace r = 256 * 0xC00 * 1 + 16 * s.pos := by
  have a1 : r 0x6D = 0x0C := one_of k (by simp [Pacer.cells])
  have a2 : r 0x86 = s.px.toUInt8 := one_of k (by simp [Pacer.cells])
  have a3 : r 0x400 = (16 * s.nib).toUInt8 := one_of k (by simp [Pacer.cells, digit])
  have b1 : r 0x71A = (n / 256).toUInt8 := one_of e (by simp [edgeCells])
  have b2 : r 0x71C = (n % 256).toUInt8 := one_of e (by simp [edgeCells])
  have w := List.all_eq_true.1 edge_word n hn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at w
  have n86 : (r 0x86).toNat = s.px := by rw [a2]; exact UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)
  have n400 : (r 0x400).toNat = 16 * s.nib := by rw [a3]; exact UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)
  have L : pos16 (r 0x71A) (r 0x71C) = n.toUInt16 := by rw [b1, b2]; exact w.1
  have nl : n.toUInt16.toNat = n := UInt16.toNat_ofNat_of_lt' (by show _ < 65536; omega)
  have P : (pos16 0x0C (r 0x86)).toNat = 0xC00 + (r 0x86).toNat := by
    have : pos16 0x0C (r 0x86) = 0xC00 + (r 0x86).toUInt16 := by unfold pos16; bv_decide
    rw [this, UInt16.toNat_add, UInt8.toNat_toUInt16]
    show (3072 + _) % 65536 = _; omega
  have key : q32 (hc r) = (0xC00 + (r 0x86).toUInt32) * 256 + (r 0x400).toUInt32 := by
    have h1 : pos16 (r 0x71A) (r 0x71C) < pos16 0x0C (r 0x86) := by rw [UInt16.lt_iff_toNat_lt, L, nl, P, n86]; omega
    have h2 : pos16 (r 0x71A) (r 0x71C) < 0xCA2 := by rw [UInt16.lt_iff_toNat_lt, L, nl]; exact w.2
    have := pace_word (r 0x71A) (r 0x71C) (r 0x86) (r 0x400) h1 h2 (r 0x71B) (r 0x71D) (r 0x3A1) (r 0x57) (r 0x6FF) (r 0x755) (r 0x785)
    rw [← this]; unfold hc; rw [a1]; rfl
  have big := (r 0x86).toNat_lt
  have big' := (r 0x400).toNat_lt
  unfold pace; rw [key, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_add, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, n86, n400]
  show ((3072 + s.px) % 4294967296 * 256 % 4294967296 + 16 * s.nib) % 4294967296 = _
  unfold Pacer.pos; omega

/-! ## The abstract walk -/

theorem ways_ok : (paces.all fun s => s.2.all fun a =>
    let y := stepX { s.1.x with xa := a } s.1.st.toUInt8 1 1 0 0 5 1 1
    decide (cut (ofX (stopped y y.v)) = cut (ofX s.1.moved.x)) && y.v == s.1.moved.v && decide (y.v < 0x80)) = true := by native_decide

theorem cut_read {s : Pacer} {xs : List UInt8} {r : Ram} (k : Known (s.cells xs) r) (hr : s.rs = 0 ∨ s.rs = 1) :
    r 0x700 ∈ xs ∧ cut (ofX (readX r)) = cut (ofX { s.x with xa := r 0x700 }) := by
  have a1 : r 0x57 = s.v := one_of k (by simp [Pacer.cells])
  have a2 : r 0x705 = s.f := one_of k (by simp [Pacer.cells])
  have a3 : r 0x33 = s.face := one_of k (by simp [Pacer.cells])
  have a4 : r 0x45 = s.md := one_of k (by simp [Pacer.cells])
  have a5 : (VS.set xs).mem (r 0x700) = true := k (0x700, .set xs) (by simp [Pacer.cells])
  have a6 : (if s.rs = 0 then VS.set [0] else upTo 0x1C 0x40).mem (r 0x703) = true :=
    k (0x703, if s.rs = 0 then .set [0] else upTo 0x1C 0x40) (by unfold Pacer.cells; simp only [List.mem_cons, true_or, or_true])
  refine ⟨by simpa [VS.mem] using a5, ?_⟩
  rw [cut_ofX, cut_ofX]
  congr 1
  unfold cutX readX Pacer.x
  rw [a1, a2, a3, a4]
  congr 1
  rcases hr with e | e
  · rw [e] at a6 ⊢
    have : r 0x703 = 0 := by simpa [VS.mem] using a6
    rw [this]
  · rw [e] at a6 ⊢
    have : r 0x703 ≠ 0 := by
      intro z
      rw [z] at a6
      revert a6; decide
    rw [ite_eq_right this]; rfl

theorem rs_ok : ((paces.map (·.1)).all fun s => (s.rs == 0 || s.rs == 1) && (s.moved.rs == 0 || s.moved.rs == 1)) = true := by native_decide
theorem rs_of {s : Pacer} {xs : List UInt8} (h : (s, xs) ∈ paces) : (s.rs = 0 ∨ s.rs = 1) ∧ (s.moved.rs = 0 ∨ s.moved.rs = 1) := by
  simpa using List.all_eq_true.1 rs_ok s (List.mem_map.2 ⟨_, h, rfl⟩)

theorem next_x {s t : Pacer} (h : t ∈ s.next) : t.x = s.moved.x ∧ t.px = s.moved.px ∧ t.nib = s.moved.nib ∧ (t.st = 0 ∨ (t.st = 2 ∧ 0x6D ≤ t.px)) ∧ t.rs = s.moved.rs ∧
    t.xa = s.moved.xa ∧ t.v = s.moved.v := by
  unfold Pacer.next at h; dsimp only at h
  split at h
  · rw [List.mem_singleton.1 h]; exact ⟨rfl, rfl, rfl, .inl rfl, rfl, rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨rfl, rfl, rfl, .inl rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, .inr ⟨rfl, by show 0x6D ≤ s.moved.px; omega⟩, rfl, rfl, rfl⟩

/-- **The movement as the check takes it**, with the state behind it as cut down as the check has it. -/
theorem pacer_succ {s : Pacer} {xs : List UInt8} {r : Ram} (h : (s, xs) ∈ paces) (k : Known (s.cells xs) r) {n : Nat} (sure : n ≠ 0 → s.st = 0) :
    ((cut (ofX s.moved.x), n - 1), gainL false s.moved.v) ∈ castleSucc false (cut (ofX (readX r)), n) := by
  obtain ⟨ha, e⟩ := cut_read k (rs_of h).1
  have w := List.all_eq_true.1 (List.all_eq_true.1 ways_ok _ h) _ ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at w
  rw [e, ← w.1.1, ← w.1.2]
  exact auto_succ (coll := 1) (area := 1) (fun z => by rw [sure z]; rfl) (by decide) (by decide) rfl (.inl rfl) rfl

variable {mds : List UInt8} {goal K q i : Nat}

/-- One more frame of the abstract walk. -/
theorem castle_walks (v : castleOk false 3 mds goal K = true) (hi : i < 48 + K) {c c' : Stroller} (h : Castle false 3 mds K q i c) (n3 : c.st ≠ 3) (n3' : c'.st ≠ 3)
    (run : c'.run = 0) {d : Nat} (m : ((cut (ofX c'.x), c'.sure), d) ∈ castleSucc false (cut (ofX c.x), c.sure)) (hp : c'.p ≤ c.p + d) : Castle false 3 mds K q (i + 1) c' := by
  rcases h with h | ⟨_, _, n, hn, b⟩
  · exact absurd h.1 n3
  · exact .inr ⟨n3', run, n + 1, by omega, b.step v (by omega) m hp⟩

theorem gain_speed {v : UInt8} (h : v < 0x80) : gainL false v = 16 * v.toNat := by
  have := UInt8.lt_iff_toNat_lt.1 h
  have e : forwardL v = v.toNat := by unfold forwardL; exact ite_eq_left h
  unfold gainL; rw [e]
  split
  · omega
  · rw [ite_eq_right (by decide)]; omega

theorem speed_low {s : Pacer} {xs : List UInt8} (h : (s, xs) ∈ paces) : s.moved.v < 0x80 := by
  have := (walk_fact h).2.2.2.1
  bv_decide

theorem st_at {s : Pacer} {xs : List UInt8} {r : Ram} (h : Known (s.cells xs) r) : r 0x1D = s.st.toUInt8 := one_of h List.mem_cons_self

theorem st_not3 {s : Pacer} {xs : List UInt8} {r : Ram} (h : (s, xs) ∈ paces) (k : Known (s.cells xs) r) : r 0x1D ≠ 3 := by
  rw [st_at k]
  rcases (walk_fact h).2.2.2.2.2.2.2.2.2.2.2 with e | e <;> rw [e] <;> decide

/-- **He comes to pixel `$CC2` at most** in the frames up to 125. -/
theorem Walking.room {s : Pacer} {xs : List UInt8} {r : Ram} (w : Walking s xs r) (v : castleOk false 3 mds goal 77 = true) (hi : i < 125) (far : q + 18 * 256 + goal < 3267 * 256)
    {n : Nat} (sure : n ≠ 0 → s.st = 0) (h : Castle false 3 mds 77 q i (stroller n r)) : s.moved.px < 0xC3 := by
  obtain ⟨m, hm, e, f⟩ := w.edge
  have wf := walk_fact w.state
  have p := pace_at w.cells (by omega) wf.2.2.2.2.2.2.2.2.2.1 hm e f
  have c : Castle false 3 mds 77 q (i + 1) ⟨0, s.moved.x, 0, 0, pace r + 16 * s.moved.v.toNat, n - 1⟩ :=
    castle_walks v (by omega) h (st_not3 w.state w.cells) (show (0 : UInt8) ≠ 3 by decide) rfl (pacer_succ w.state w.cells sure) (by rw [gain_speed (speed_low w.state)]; exact Nat.le_refl _)
  have near : pace r + 16 * s.moved.v.toNat ≤ q + 18 * 256 + goal := c.near v (by omega)
  have mp := moved_pos s
  unfold Pacer.pos at mp p
  omega

/-- **`Moved` is a frame of the abstract walk.** -/
theorem Walking.castle {s t : Pacer} {xs : List UInt8} {r e : Ram} (w : Walking s xs r) (v : castleOk false 3 mds goal 77 = true) (hi : i < 125)
    {n : Nat} (sure : n ≠ 0 → s.st = 0) (h : Castle false 3 mds 77 q i (stroller n r)) (ht : t ∈ s.next) (px : t.px < 0xC3) (k : Known (t.cells [t.xa]) e)
    (stop : e 0x783 = 0) {m : Nat} (hm : m ∈ edges) (ed : Known (edgeCells m) e) (far : m + 0x22 ≤ 0xC00 + t.px) : Castle false 3 mds 77 q (i + 1) (stroller (n - 1) e) := by
  obtain ⟨m0, hm0, e0, f0⟩ := w.edge
  have wf := walk_fact w.state
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := next_x ht
  have p := pace_at w.cells (by omega) wf.2.2.2.2.2.2.2.2.2.1 hm0 e0 f0
  have nb : t.nib < 16 := by rw [x3]; exact Nat.mod_lt _ (by decide)
  have p' := pace_at k (by omega) nb hm ed far
  have mp := moved_pos s
  have tp : t.pos = s.moved.pos := by unfold Pacer.pos; rw [x2, x3]
  obtain ⟨c1, c2⟩ := cut_read k (by rw [x5]; exact (rs_of w.state).2)
  have c1 : e 0x700 = t.xa := by simpa using c1
  have cx : cut (ofX (readX e)) = cut (ofX s.moved.x) := by rw [c2, c1, ← x1]; rfl
  refine castle_walks v (by omega) h (st_not3 w.state w.cells) ?_ stop (d := gainL false s.moved.v) ?_ ?_
  · show e 0x1D ≠ 3
    rw [st_at k]; rcases x4 with z | ⟨z, _⟩ <;> rw [z] <;> decide
  · show ((cut (ofX (readX e)), n - 1), _) ∈ _
    rw [cx]; exact pacer_succ w.state w.cells sure
  · show pace e ≤ pace r + _
    rw [gain_speed (speed_low w.state), p, p', tp, mp]; omega

/-! ## The first three movements -/

def earlyPos : Nat → Nat
  | 3 => 0x6BF
  | 2 => 0x6C0
  | _ => 0x6C2
def earlyV : Nat → Nat
  | 3 => 0
  | 2 => 1
  | _ => 2
def earlyP (n : Nat) (s : Pacer) : Bool := n == 0 || (decide (s.pos ≤ earlyPos n) && decide (s.v.toNat ≤ earlyV n))
theorem early_ok : ((paces.map (·.1)).all fun s => ([0, 1, 2, 3] : List Nat).all fun n => !earlyP n s || ((n == 0 || s.st == 0) && s.next.all (earlyP (n - 1)))) = true := by
  native_decide
/-- His next `n` movements are on the block. -/
def Early (n : Nat) (r : Ram) : Prop := n ≤ 3 ∧ (n = 0 ∨ ((r 0x86).toNat * 16 + (r 0x400).toNat / 16 ≤ earlyPos n ∧ (r 0x57).toNat ≤ earlyV n))

theorem early_iff {n : Nat} {s : Pacer} {xs : List UInt8} {r : Ram} (k : Known (s.cells xs) r) (hp : s.px < 0x100) (hs : s.nib < 16) (hn : n ≤ 3) :
    Early n r ↔ earlyP n s = true := by
  have a1 : r 0x57 = s.v := one_of k (by simp [Pacer.cells])
  have a2 : r 0x86 = s.px.toUInt8 := one_of k (by simp [Pacer.cells])
  have a3 : r 0x400 = (16 * s.nib).toUInt8 := one_of k (by simp [Pacer.cells, digit])
  have n86 : (r 0x86).toNat = s.px := by rw [a2]; exact UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)
  have n400 : (r 0x400).toNat = 16 * s.nib := by rw [a3]; exact UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)
  unfold Early earlyP Pacer.pos
  rw [n86, n400, a1, show 16 * s.nib / 16 = s.nib by omega]
  simp [hn]

theorem Walking.early {s : Pacer} {xs : List UInt8} {r : Ram} (w : Walking s xs r) {n : Nat} (h : Early n r) :
    (n ≠ 0 → s.st = 0) ∧ ∀ t ∈ s.next, t.px < 0xC3 → ∀ e, Known (t.cells [t.xa]) e → Early (n - 1) e := by
  have wf := walk_fact w.state
  have a := (early_iff w.cells (by omega) wf.2.2.2.2.2.2.2.2.2.1 h.1).1 h
  have k := List.all_eq_true.1 (List.all_eq_true.1 early_ok s (List.mem_map.2 ⟨_, w.state, rfl⟩)) n (by have := h.1; simp; omega)
  simp only [a, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at k
  refine ⟨fun z => k.1.resolve_left z, fun t ht px e ke => ?_⟩
  exact (early_iff ke (by omega) (by rw [(next_x ht).2.2.1]; exact Nat.mod_lt _ (by decide)) (by have := h.1; omega)).2 (k.2 t ht)

#print axioms Walking.castle
end Smb.Level.Surface.Home
