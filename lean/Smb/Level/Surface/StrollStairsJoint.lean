import Smb.Level.Surface.StrollStairsTables
import Smb.Level.Surface.StrollStairsPush0
import Smb.Level.Surface.StrollStairsPush1
import Smb.Level.Surface.StrollStairsHead
import Smb.Level.Surface.StrollStairsLoad
import Smb.Level.Surface.StrollSlow
import Smb.Level.Surface.StrollHeldFrame
import Smb.Level.Surface.StrollDoor
import Smb.Exec.StairFoot

/-!
# From the pole into the stairs, and through them: his routine and the collision as a joint

`Backstage l`: what stands around him, with the screen's left edge at `$B00 + l`, `l` from `$67` to `$6A`, and the scroll locked. In it he hangs on the pole (`Hangs`), or he is in the stairs
or just behind them, `n` movements later (`Inside l n`): there the count is `stair_count`, and for the first 95 movements he is over the lowest row. `backJoint` is `$B0E9` to `$B15D`.
Nothing is asked of his size or of `$747`.

The numbers of this level are in `StrollStairs`; `inPos` counts from page `$0B`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Map (Known)
open Smb.Exec.Launch
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.SpeedPlay (mvC scC)
open Smb.Bound.Opening33 (X readX stepX stopped raw source)
open Smb.Model.Play (movePlayerHorizontally)

variable {r e x y z q : Ram} {l n : Nat}

/-! ## Where he is -/

structure Backstage (l : Nat) (r : Ram) : Prop where
  engine : r 0x0E = 5
  task : r 0x746 = 0
  one : r 0xB5 = 1
  size : r 0x70B = 0
  lock : r 0x723 ∈ locks
  screen : l ∈ backEdges ∧ Known (heldEdge l) r
  around : Around r
  stairs : Known stairsMap r
  load : Loads 479 0 r

/-- **He hangs on the pole.** -/
structure Hangs (l : Nat) (r : Ram) : Prop where
  state : r 0x1D = 3
  rest : r 0x57 = 0 ∧ r 0x705 = 0
  free : r 0x490 = 0xFD ∨ r 0x490 = 0xFF
  page : r 0x6D = 0x0C
  place : ∃ p : UInt8 × UInt8, (l, p) ∈ backSpots ∧ At5 r p
  height : 0xA0 ≤ r 0xCE ∧ r 0xCE ≤ 0xA4
  side : r 0x789 ≤ 0x18
  /-- The running timer is 0 when he is gone. -/
  run : r 0x783 ≤ r 0x789
  dir : r 0x45 ∈ dirs

/-- His place in 1/256 pixels, from the beginning of page `$0B`. -/
def inPos (r : Ram) : Nat := 256 * (r 0x86).toNat + (r 0x400).toNat
/-- As the count sees him; the first 96 movements are on the ground. -/
def inStroller (n : Nat) (r : Ram) : Stroller := ⟨0, readX r, 0, 0, inPos r, 96 - n⟩
/-- Where he comes in, at most: a pixel right of the screen's edge. -/
def inFrom (l : Nat) : Nat := 256 * (l + 2) - 1
/-- For so many movements we follow him. -/
def inTime (l : Nat) : Nat := if l = 0x67 then 100 else 76

/-- **He is in the stairs, `n` movements after he came in**: over their lowest row, or falling behind them for at most `n - 96` movements. -/
structure Inside (l n : Nat) (r : Ram) : Prop where
  time : n ≤ inTime l
  page : r 0x6D = 0x0B
  pace : r 0x57 ≤ 0x28
  free : r 0x490 &&& 1 = 1
  plat : r 0x3A1 = 0
  run : r 0x783 = 0
  fall : gentle (r 0x9F) (r 0x433) (r 0x70A) = true
  low : l ≤ (r 0x86).toNat
  count : BehindFrom true 96 footStarts 100 n (inFrom l) (inStroller n r)
  phase : (r 0x1D = 0 ∧ r 0xCE = 0xA0 ∧ r 0x9F = 0) ∨
    ∃ j, 96 + j ≤ n ∧ r 0x1D = 2 ∧ lastStep < (r 0x86).toNat ∧ 0xA0 ≤ (r 0xCE).toNat ∧ (r 0xCE).toNat ≤ 0xA0 + j * (j + 1) / 2 ∧ (r 0x9F).toNat ≤ j

theorem back_num : ∀ l ∈ backEdges, 0x67 ≤ l.toUInt8 ∧ l.toUInt8 ≤ 0x6A ∧ (l - 1).toUInt8 = l.toUInt8 - 1 ∧ 0x67 ≤ l ∧ l ≤ 0x6A ∧ l.toUInt8.toNat = l := by native_decide
theorem lock_on {u : UInt8} (h : u ∈ locks) : u ≠ 0 := (by native_decide : ∀ u ∈ locks, u ≠ 0) u h

/-- By the count: how far he is. -/
theorem count_spot (hl : l ∈ backEdges) (t : n ≤ inTime l) {s : Stroller} (c : BehindFrom true 96 footStarts 100 n (inFrom l) s) {u f : Nat} (p : s.p = 256 * u + f) :
    u ≤ lastPixel ∧ (n ≤ 95 → u ≤ lastStep) ∧ (l ≠ 0x67 → u ≤ lastStep) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := back_num l hl
  have all : s.p ≤ inFrom l + stairGain := c.gain stair_count (by unfold inTime at t; split at t <;> omega)
  obtain ⟨g, hg, le⟩ := c
  have under {N G : Nat} (w : underFrom 96 footStarts 100 N G = true) (hn : n < N) : g ≤ G := by
    simp only [underFrom, List.all_eq_true, List.mem_range] at w
    have w := w n hn
    rw [← Array.all_toList, List.all_eq_true] at w
    simpa using w _ hg
  unfold inFrom at le all
  unfold stairGain at all
  unfold lastPixel lastStep
  have small (hn : n ≤ 76) : u ≤ 0xDC := by have := under stair_under76 (by omega); omega
  by_cases e : l = 0x67
  · refine ⟨by omega, fun hn => ?_, fun a => absurd e a⟩
    have := under stair_under95 (by omega); omega
  · have hn : n ≤ 76 := by unfold inTime at t; rw [ite_eq_right e] at t; exact t
    exact ⟨by have := small hn; omega, fun _ => small hn, fun _ => small hn⟩

theorem Inside.spot (h : Inside l n r) (hl : l ∈ backEdges) : (r 0x86).toNat ≤ lastPixel ∧ (n ≤ 95 → (r 0x86).toNat ≤ lastStep) ∧ (l ≠ 0x67 → (r 0x86).toNat ≤ lastStep) :=
  count_spot hl h.time h.count (f := (r 0x400).toNat) rfl

/-! ## Keeping it -/

/-- The cells of `Backstage` besides the map and the loader. -/
def sceneOwn : List UInt16 := [0x0E, 0x746, 0xB5, 0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D]
/-- His own. -/
def inOwn : List UInt16 := [0x1D, 0x57, 0x705, 0x490, 0x6D, 0x86, 0x33, 0xCE, 0x45, 0x700, 0x703, 0x400, 0x3A1, 0x9F, 0x433, 0x70A]

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt stairsMap stairsAt

theorem stairs_same (h : Known stairsMap r) (k : ∀ a ∈ stairsAt, e a = r a) : Known stairsMap e := fun d hd => by
  rw [k _ (by unfold stairsAt; exact List.mem_map.2 ⟨d, hd, rfl⟩)]; exact h d hd

theorem Backstage.same (h : Backstage l r) (k : ∀ a ∈ sceneOwn, e a = r a) (w : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt → e a = r a) (s : ∀ a ∈ stairsAt, e a = r a) : Backstage l e := by
  have k {a : UInt16} (m : a ∈ sceneOwn) := k a m
  exact ⟨(k (by decide)).trans h.engine, (k (by decide)).trans h.task, (k (by decide)).trans h.one, (k (by decide)).trans h.size, by rw [k (by decide)]; exact h.lock,
    ⟨h.screen.1, edge_same h.screen.2 fun a ha => k (by revert ha; revert a; decide)⟩, h.around.same w, stairs_same h.stairs s,
    h.load.same (fun a ha => w a (.inl (loader_in ha))) (w _ (.inl due_in)) (by omega)⟩

theorem Hangs.same (h : Hangs l r) (k : ∀ a ∈ inOwn, e a = r a) (side : e 0x789 ≤ 0x18) (run : e 0x783 ≤ e 0x789) : Hangs l e := by
  have k {a : UInt16} (m : a ∈ inOwn) := k a m
  obtain ⟨p, hp, a, b⟩ := h.place
  exact ⟨(k (by decide)).trans h.state, ⟨(k (by decide)).trans h.rest.1, (k (by decide)).trans h.rest.2⟩, by rw [k (by decide)]; exact h.free, (k (by decide)).trans h.page,
    ⟨p, hp, (k (by decide)).trans a, (k (by decide)).trans b⟩, by rw [k (by decide)]; exact h.height, side, run, by rw [k (by decide)]; exact h.dir⟩

theorem Inside.same (h : Inside l n r) (k : ∀ a ∈ inOwn, e a = r a) (run : e 0x783 = 0) : Inside l n e := by
  have k {a : UInt16} (m : a ∈ inOwn) := k a m
  have st : inStroller n e = inStroller n r := by
    unfold inStroller readX inPos
    rw [k (a := 0x57) (by decide), k (a := 0x705) (by decide), k (a := 0x33) (by decide), k (a := 0x45) (by decide), k (a := 0x700) (by decide), k (a := 0x703) (by decide),
      k (a := 0x86) (by decide), k (a := 0x400) (by decide)]
  refine ⟨h.time, (k (by decide)).trans h.page, by rw [k (by decide)]; exact h.pace, by rw [k (by decide)]; exact h.free, (k (by decide)).trans h.plat, run, ?_, by rw [k (by decide)]; exact h.low,
    by rw [st]; exact h.count, ?_⟩
  · rw [k (a := 0x9F) (by decide), k (a := 0x433) (by decide), k (a := 0x70A) (by decide)]; exact h.fall
  · rw [k (a := 0x1D) (by decide), k (a := 0xCE) (by decide), k (a := 0x9F) (by decide), k (a := 0x86) (by decide)]; exact h.phase
end

/-! ## In the stairs: his movement -/

/-- With the lock on he goes as far as his speed says, and the screen stays. -/
theorem stair_c (a : HC) (v lock : UInt8) (ok : v ≤ 0x28) (pg : a.pg = 0x0B) (lp : a.lp = 0x0B) (rp : a.rp = 0x0C) (l1 : 0x67 ≤ a.lx) (l2 : a.lx ≤ 0x6A) (rx : a.rx = a.lx - 1)
    (pl : a.plat = 0) (lk : lock ≠ 0) (lo : a.lx ≤ a.px) (hi : a.px ≤ 0xE3) :
    let b := scC (mvC a v) lock 1
    b.pg = 0x0B ∧ a.px ≤ b.px ∧ (b.px.toUInt32 * 256 + b.sub.toUInt32 = a.px.toUInt32 * 256 + a.sub.toUInt32 + v.toUInt32 * 16) ∧ b.lp = a.lp ∧ b.lx = a.lx ∧ b.rp = a.rp ∧ b.rx = a.rx ∧
      b.plat = 0 ∧ b.spd = v := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only at *
  simp only [scC, mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, Smb.Bound.SpeedLink.pos16]
  bv_decide

theorem stair_shown (a : HC) (pg : a.pg = 0x0B) (lp : a.lp = 0x0B) (rp : a.rp = 0x0C) (l1 : 0x67 ≤ a.lx) (l2 : a.lx ≤ 0x6A) (rx : a.rx = a.lx - 1)
    (pl : a.plat = 0) (lo : a.lx ≤ a.px) (hi : a.px ≤ 0xE3) : Stride.edge a = true ∧ Stride.shown a = true := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [Stride.edge, Stride.shown, HC.L, HC.R, HC.P, HC.D, Smb.Bound.SpeedLink.pos16, Bool.and_eq_true, beq_iff_eq] at *
  bv_decide

/-- Behind his movement, in front of the collision. -/
structure Strides5 (l n : Nat) (q y : Ram) : Prop where
  page : y 0x6D = 0x0B
  one : y 0xB5 = 1
  pace : y 0x57 ≤ 0x28
  plat : y 0x3A1 = 0
  run : y 0x783 = 0
  fall : gentle (y 0x9F) (y 0x433) (y 0x70A) = true
  low : l ≤ (y 0x86).toNat
  /-- The count one layer on, and with a push by a pixel if he has no speed. -/
  count : BehindFrom true 96 footStarts 100 (n + 1) (inFrom l) (inStroller (n + 1) y)
  pushed : y 0x57 = 0 → BehindFrom true 96 footStarts 100 (n + 1) (inFrom l) ⟨0, readX y, 0, 0, inPos y + 256, 96 - (n + 1)⟩
  phase : (y 0x1D = 0 ∧ y 0xCE = 0xA0 ∧ y 0x9F = 0) ∨
    ∃ j, 96 + j ≤ n + 1 ∧ y 0x1D = 2 ∧ lastStep < (y 0x86).toNat ∧ 0xA0 ≤ (y 0xCE).toNat ∧ (y 0xCE).toNat ≤ 0xA0 + j * (j + 1) / 2 ∧ (y 0x9F).toNat ≤ j

theorem tri (j : Nat) : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
  have : (j + 1) * (j + 1 + 1) = j * (j + 1) + (j + 1) * 2 := by
    rw [Nat.mul_add (j + 1) (j + 1) 1, Nat.add_mul j 1 (j + 1)]; omega
  rw [this, Nat.add_mul_div_right _ _ (by decide)]
theorem tri_small : ∀ j ≤ 4, j * (j + 1) / 2 ≤ 10 := by decide

section
attribute [local irreducible] last clearSky clearMap way loaderCells stairsMap stairsAt

theorem Inside.moves (s : Backstage l q) (h : Inside l n q) (hn : n < inTime l) (area : q 0x74E = 1) (pad : q 0x6FC = 1) (st : Smb.Level.Play.Stepped q y) : Strides5 l n q y ∧ (∀ a ∈ sceneCells, y a = q a) ∧ ∀ a ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16), y a = q a := by
  obtain ⟨s1, s2, s3, s4⟩ := edge_at s.screen.2
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := back_num l s.screen.1
  obtain ⟨p1, p2, p3⟩ := h.spot s.screen.1
  have dry : q 0x74E ≠ 0 := by rw [area]; decide
  have g1 : 0x67 ≤ (hc q).lx := by show _ ≤ q 0x71C; rw [s3]; exact n1
  have g2 : (hc q).lx ≤ 0x6A := by show q 0x71C ≤ _; rw [s3]; exact n2
  have g3 : (hc q).rx = (hc q).lx - 1 := by show q 0x71D = q 0x71C - 1; rw [s3, s4]; exact n3
  have g4 : (hc q).lx ≤ (hc q).px := by
    show q 0x71C ≤ q 0x86
    rw [s3]; exact UInt8.le_iff_toNat_le.2 (by rw [n6]; exact h.low)
  have g5 : (hc q).px ≤ 0xE3 := UInt8.le_iff_toNat_le.2 p1
  obtain ⟨t1, t2⟩ := stair_shown (hc q) h.page s1 s2 g1 g2 g3 h.plat g4 g5
  have state : q 0x1D = 0 ∨ q 0x1D = 2 := h.phase.imp (·.1) fun ⟨_, _, a, _⟩ => a
  have steer : Steer q := ⟨s.size, t1, t2, by unfold speedOk; have := h.pace; revert this; generalize q 0x57 = u; intro this; bv_decide,
    ⟨gentle_ok h.fall, state.imp_right .inr⟩⟩
  have ag := st.agree (steady st.dry steer)
  have hb := (agree_hc ag).trans (hc_lock st.dry.spring s.engine dry pad)
  -- his speed
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := auto_cells q s.engine dry pad
  have step := Smb.Bound.Opening33.read_raw (source q)
  rw [Stride.source_x, c1, c2, c3, c4, c5, c6, c7, c8, h.run] at step
  have v28 : speed q ≤ 0x28 := by
    have v80 : speed q < 0x80 := by
      have := onward_any (readX q) (q 0x1D) (q 0x490) (q 0x74E) 0 h.free h.pace
      rw [← step] at this; exact this
    have ok := speed_ok steer.speed
    revert ok v80; generalize speed q = v; unfold speedOk; intro ok v80; bv_decide
  have c := stair_c (hc q) (speed q) (q 0x723) v28 h.page s1 s2 g1 g2 g3 h.plat (lock_on s.lock) g4 g5
  simp only at c
  rw [← hb] at c
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := c
  have d9 : y 0x57 = speed q := d9
  -- his place
  have far : inPos y = inPos q + (speed q).toNat * 16 := by
    have k := congrArg UInt32.toNat d3
    have a1 := (y 0x86).toNat_lt; have a2 := (y 0x400).toNat_lt; have a3 := (q 0x86).toNat_lt; have a4 := (q 0x400).toNat_lt
    have a5 := (speed q).toNat_lt
    simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, UInt32.reduceToNat] at k
    have k : ((y 0x86).toNat * 256 % 4294967296 + (y 0x400).toNat) % 4294967296 =
      (((q 0x86).toNat * 256 % 4294967296 + (q 0x400).toNat) % 4294967296 + (speed q).toNat * 16 % 4294967296) % 4294967296 := k
    unfold inPos; omega
  -- the count
  have xy : readX y = stopped (stepX (readX q) (q 0x1D) 1 (q 0x74E) 0 0 5 1 (q 0x490)) (y 0x57) := by
    have e : readX y = readX (moveRam q) := by
      have ag' (i : UInt16) (hi : i ∈ ([0x57, 0x705, 0x33, 0x45, 0x700, 0x703] : List UInt16)) : y i = moveRam q i := ag i (by revert hi; revert i; decide)
      unfold readX
      rw [ag' 0x57 (by decide), ag' 0x705 (by decide), ag' 0x33 (by decide), ag' 0x45 (by decide), ag' 0x700 (by decide), ag' 0x703 (by decide)]
    rw [e, x_move, step, show y 0x57 = moveRam q 0x57 from ag 0x57 (by decide)]
  have sv : speed q = (stepX (readX q) (q 0x1D) 1 (q 0x74E) 0 0 5 1 (q 0x490)).v := congrArg X.v step
  have n100 : n < 100 := by unfold inTime at hn; split at hn <;> omega
  have on : 96 - n ≠ 0 → q 0x1D = 0 := fun a => by
    rcases h.phase with b | ⟨j, b, _⟩
    · exact b.1
    · omega
  have succ := auto_succ (push := true) (x := readX q) (x' := readX y) (k := 96 - n) on h.free dry rfl (.inl (d9.trans sv)) xy
  rw [← sv, show 96 - n - 1 = 96 - (n + 1) by omega] at succ
  have gain : (speed q).toNat * 16 ≤ gainL true (speed q) := by
    have : speed q < 128 := UInt8.lt_of_le_of_lt v28 (by decide)
    simp only [gainL, forwardL, this, ite_true]; split <;> simp; omega
  have count (p : Nat) (hp : p ≤ inPos q + gainL true (speed q)) : BehindFrom true 96 footStarts 100 (n + 1) (inFrom l) ⟨0, readX y, 0, 0, p, 96 - (n + 1)⟩ :=
    h.count.step stair_count n100 (c' := ⟨0, readX y, 0, 0, p, 96 - (n + 1)⟩) succ hp
  -- his height
  have low : q 0xCE ≤ 0xF0 := by
    rcases h.phase with ⟨_, a, _⟩ | ⟨j, a, _, _, _, b, _⟩
    · rw [a]; decide
    · have := tri_small j (by omega)
      exact UInt8.le_iff_toNat_le.2 (show _ ≤ 0xF0 by omega)
  obtain ⟨f1, f2, f3, f4, f5⟩ := auto_slow s.engine dry pad s.one low h.fall state
  have a1 := ag 0xB5 (by decide); have a2 := ag 0x9F (by decide); have a3 := ag 0x433 (by decide); have a4 := ag 0x70A (by decide)
  have a5 := ag 0x1D (by decide); have a6 := ag 0xCE (by decide)
  rw [← a1] at f1; rw [← a2, ← a3, ← a4] at f2; rw [← a5] at f3; rw [← a6, ← a2] at f4; rw [← a2] at f5
  -- the screen stays, and so does the scroll's count
  obtain ⟨u, hu, u73, usc⟩ := move_both st.dry.spring steer.speed steer.edge
  have hu := UInt8.le_iff_toNat_le.1 hu
  simp only [UInt8.reduceToNat] at hu
  have still : (hc y).L = (hc q).L := by simp only [HC.L, d4, d5]
  have u0 : u.toNat = 0 := by
    have e1 : Scroll.screen y = Scroll.screen (moveRam q) := by unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
    have small : (hc q).L.toNat < 0xC00 := UInt16.lt_iff_toNat_lt.1 (by
      show (hc q).L < 0xC00
      have p1 : (hc q).lp = 0x0B := s1
      revert g2 p1; generalize hc q = a; obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
      simp only [HC.L, Smb.Bound.SpeedLink.pos16]; intro g2 p1; bv_decide)
    rw [← e1, screen_left, screen_left, still, Nat.mod_eq_of_lt (by omega)] at usc
    omega
  have scene : ∀ a ∈ sceneCells, y a = q a := fun a ha => by
    by_cases m : a = 0x73D
    · rw [m, ag 0x73D (by decide), u73, show u = 0 from UInt8.toNat_inj.1 u0]; simp
    · exact st.same a (scene_moves a ha m).1 (scene_moves a ha m).2
  have d2 : (q 0x86).toNat ≤ (y 0x86).toNat := UInt8.le_iff_toNat_le.1 d2
  refine ⟨⟨d1, f1, by rw [d9]; exact v28, d8, ?_, f2, Nat.le_trans h.low d2, count _ (by rw [far]; omega), fun z => count _ ?_, ?_⟩, scene, fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact d4
    · exact d6
    · exact d5
    · exact d7⟩
  · rw [show y 0x783 = moveRam q 0x783 from ag 0x783 (by decide)]; exact (auto_timer s.engine dry pad).trans h.run
  · have v0 : speed q = 0 := d9.symm.trans z
    have g0 : gainL true 0 = 256 := by decide
    rw [far, v0, g0]; exact Nat.le_refl _
  · rcases h.phase with ⟨a, b, c⟩ | ⟨j, a, b, c, d, e, f⟩
    · obtain ⟨w1, w2⟩ := auto_ground s.engine dry pad a
      exact .inl ⟨f3.trans a, (a6.trans w1).trans b, (a2.trans w2).trans c⟩
    · have f5 := UInt8.le_iff_toNat_le.1 f5
      have j4 : j ≤ 4 := by unfold inTime at hn; split at hn <;> omega
      have small := tri_small j j4
      have w1 : (q 0x9F + 1).toNat = (q 0x9F).toNat + 1 := by rw [UInt8.toNat_add]; show (_ + 1) % 256 = _; omega
      rw [w1] at f5
      refine .inr ⟨j + 1, by omega, f3.trans b, by omega, ?_⟩
      rw [tri]
      have sum : (q 0xCE + q 0x9F).toNat = (q 0xCE).toNat + (q 0x9F).toNat := by rw [UInt8.toNat_add]; omega
      have sum1 : (q 0xCE + q 0x9F + 1).toNat = (q 0xCE).toNat + (q 0x9F).toNat + 1 := by rw [UInt8.toNat_add, sum]; show (_ + 1) % 256 = _; omega
      rcases f4 with ⟨w, _⟩ | w | w
      · rw [b] at w; exact absurd w (by decide)
      · rw [w, sum]; omega
      · rw [w, sum1]; omega

/-! ## In the stairs: the collision -/

/-- **What the collision does there.** Over the lowest row he stands, behind it he falls; at rest he may be pushed by a pixel. -/
structure StairFeet (y z : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges shoveRanges a = false → z a = y a
  engine : z 0x0E = 5
  free : z 0x490 &&& 1 = 1
  one : z 0xB5 = 1
  page : z 0x6D = 0x0B
  lands : ((y 0x86).toNat ≤ lastStep ∧ z 0x1D = 0 ∧ z 0xCE = 0xA0 ∧ z 0x9F = 0 ∧ z 0x433 = 0) ∨
    (lastStep < (y 0x86).toNat ∧ z 0x1D = 2 ∧ z 0xCE = y 0xCE ∧ z 0x9F = y 0x9F ∧ z 0x433 = y 0x433)
  place : (z 0x86 = y 0x86 ∧ z 0x57 = y 0x57) ∨ (y 0x57 = 0 ∧ z 0x57 = 0 ∧ (z 0x86).toNat = (y 0x86).toNat + 1)

theorem Strides5.inside (h : Strides5 l n q y) (hl : l ∈ backEdges) (hn : n < inTime l) (f : StairFeet y z) : Inside l (n + 1) z := by
  have o {a : UInt16} (ha : a ∈ ([0x3A1, 0x783, 0x70A, 0x705, 0x33, 0x45, 0x700, 0x703, 0x400] : List UInt16)) : z a = y a :=
    f.same a (by revert ha; revert a; decide) (by revert ha; revert a; decide)
  have v : z 0x57 = y 0x57 := by
    rcases f.place with ⟨_, a⟩ | ⟨a, b, _⟩
    · exact a
    · rw [a, b]
  have x : readX z = readX y := by
    unfold readX
    rw [v, o (a := 0x705) (by decide), o (a := 0x33) (by decide), o (a := 0x45) (by decide), o (a := 0x700) (by decide), o (a := 0x703) (by decide)]
  have up : (y 0x86).toNat ≤ (z 0x86).toNat := by
    rcases f.place with ⟨a, _⟩ | ⟨_, _, a⟩
    · rw [a]; exact Nat.le_refl _
    · omega
  have ys := count_spot hl hn h.count (f := (y 0x400).toNat) rfl
  refine ⟨hn, f.page, by rw [v]; exact h.pace, f.free, (o (by decide)).trans h.plat, (o (by decide)).trans h.run, ?_, Nat.le_trans h.low up, ?_, ?_⟩
  · rw [o (a := 0x70A) (by decide)]
    rcases f.lands with ⟨_, _, _, a, b⟩ | ⟨_, _, _, a, b⟩ <;> rw [a, b]
    · exact (gentle_rest h.fall).1
    · exact h.fall
  · rcases f.place with ⟨a, _⟩ | ⟨a, _, b⟩
    · have : inStroller (n + 1) z = inStroller (n + 1) y := by unfold inStroller inPos; rw [x, a, o (a := 0x400) (by decide)]
      rw [this]; exact h.count
    · have c := h.pushed a
      have : inStroller (n + 1) z = ⟨0, readX y, 0, 0, inPos y + 256, 96 - (n + 1)⟩ := by
        unfold inStroller inPos; rw [x, b, o (a := 0x400) (by decide)]; congr 1; omega
      rw [this]; exact c
  · rcases f.lands with ⟨_, a, b, c, _⟩ | ⟨a, b, c, d, _⟩
    · exact .inl ⟨a, b, c⟩
    · refine .inr ?_
      rcases h.phase with ⟨_, p, s⟩ | ⟨j, p, _, _, s, t, u⟩
      · refine ⟨0, ?_, b, Nat.lt_of_lt_of_le a up, by rw [c, p]; decide, by rw [c, p]; decide, by rw [d, s]; decide⟩
        have := ys.2.1
        omega
      · exact ⟨j, p, b, Nat.lt_of_lt_of_le a up, by rw [c]; exact s, by rw [c]; exact t, by rw [d]; exact u⟩

theorem stair_pre {px vs ys : List UInt8} (h : Strides5 l n q y) (m : last.Mem y) (st : Known stairsMap y) (auto : Known (autoCells 5 1) y) (h1 : y 0x86 ∈ px) (h2 : y 0x57 ∈ vs) (h3 : y 0xCE ∈ ys) :
    ∀ d ∈ stairPre px vs ys, d.2.mem (y d.1) = true := by
  obtain ⟨g1, g2, g3, -⟩ := glob0 m
  obtain ⟨z1, z2, z3⟩ := last_size m
  unfold stairPre
  refine fit_setAll fun d hd => ?_
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show (VS.set [0, 2]).mem (y 0x1D) = true
        rcases h.phase with ⟨e, _⟩ | ⟨_, _, e, _⟩ <;> rw [e] <;> decide
      · exact one_mem h.page
      · simpa [VS.mem] using h1
      · simpa [VS.mem] using h2
      · simpa [VS.mem] using h3
      · exact one_mem h.one
      · exact ups_fit (Nat.zero_le _) (UInt8.le_iff_toNat_le.1 (gentle_rest h.fall).2)
      · exact one_mem z3
      · exact z1
      · exact z2
      · exact one_mem g1
      · exact one_mem g2
      · exact one_mem g3
    · exact st d hd
  · exact auto d hd

theorem bands_all : ∀ u ∈ allBytes, 0x67 ≤ u.toNat → u.toNat ≤ lastStep → (∃ px ∈ stairBands, u ∈ px) ∧ u ∈ steps ∧ (u + 1).toNat = u.toNat + 1 := by native_decide
end

section
attribute [local irreducible] last clearSky clearMap way loaderCells stairsMap stairsAt stairPre ups stairBands steps

theorem stair_run {c : Plan.Core} (at_ : At 0xB15A 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (auto : Known (autoCells 5 1) c.p.ram) (hl : l ∈ backEdges) (hn : n < inTime l)
    (h : Strides5 l n q c.p.ram) (st : Known stairsMap c.p.ram) : Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 shoveRanges c.p.ram c' ∧ StairFeet c.p.ram c'.p.ram := by
  obtain ⟨b1, b2, _⟩ := count_spot hl hn h.count (f := (c.p.ram 0x400).toNat) (u := (c.p.ram 0x86).toNat) rfl
  have lo : 0x67 ≤ (c.p.ram 0x86).toNat := Nat.le_trans (back_num l hl).2.2.2.1 h.low
  have v28 := UInt8.le_iff_toNat_le.1 h.pace
  rw [show (0x28 : UInt8).toNat = 0x28 from rfl] at v28
  have pos (v : c.p.ram 0x57 ≠ 0) : c.p.ram 0x57 ∈ ups 1 0x28 := by
    refine ups_mem ?_ v28
    rcases Nat.eq_zero_or_pos (c.p.ram 0x57).toNat with z | z
    · exact absurd (UInt8.toNat_inj.1 z) v
    · exact z
  have wide {c' : Plan.Core} {w : List (UInt16 × UInt16)} (a : last.Across 0xB15D 0xF5 w c.p.ram c') (k : ∀ i, inRanges shoveRanges i = false → inRanges w i = false) :
      last.Across 0xB15D 0xF5 shoveRanges c.p.ram c' := ⟨a.here, a.flags, a.mem, fun i li ni => a.same i li (k i ni)⟩
  by_cases s : (c.p.ram 0x86).toNat ≤ lastStep
  · obtain ⟨⟨px, hpx, ip⟩, hs, nx⟩ := bands_all _ (Play.mem_allBytes (c.p.ram 0x86)) lo s
    have ce : c.p.ram 0xCE = 0xA0 := by
      rcases h.phase with ⟨_, a, _⟩ | ⟨_, _, _, a, _⟩
      · exact a
      · omega
    have hc : c.p.ram 0xCE ∈ ([0xA0] : List UInt8) := List.mem_singleton.2 ce
    by_cases v : c.p.ram 0x57 = 0
    · have res {T : List (Cells × Cells)} (tab : last.casesOk stairHints 0xB15A 0xB15D 0xF5 shoveRanges T = true)
          (mem : (stairPre [c.p.ram 0x86] [0] [0xA0], stoodAt 0xA0 ++ [(0x6D, .set [0x0B]), (0x86, .set [c.p.ram 0x86, c.p.ram 0x86 + 1]), (0x57, .set [0])]) ∈ T) :
          Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 shoveRanges c.p.ram c' ∧ StairFeet c.p.ram c'.p.ram := by
        refine (Area.cases tab mem at_ fl (stair_pre h m st auto (List.mem_singleton.2 rfl) (List.mem_singleton.2 v) hc) m).mono fun c' ⟨a, p⟩ => ?_
        have p : Known (stoodAt 0xA0 ++ [(0x6D, .set [0x0B]), (0x86, .set [c.p.ram 0x86, c.p.ram 0x86 + 1]), (0x57, .set [0])]) c'.p.ram := p
        have p86 : c'.p.ram 0x86 = c.p.ram 0x86 ∨ c'.p.ram 0x86 = c.p.ram 0x86 + 1 := by simpa [VS.mem] using p (0x86, .set [c.p.ram 0x86, c.p.ram 0x86 + 1]) (by simp)
        have p57 : c'.p.ram 0x57 = 0 := one_of p (by simp)
        refine ⟨a, a.same, one_of p (by simp [stoodAt]), odd_of (p (0x490, odds) (by simp [stoodAt])), one_of p (by simp [stoodAt]), one_of p (by simp),
          .inl ⟨s, one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt])⟩, ?_⟩
        rcases p86 with e | e
        · exact .inl ⟨e, p57.trans v.symm⟩
        · exact .inr ⟨v, p57, by rw [e]; exact nx⟩
      rcases Nat.mod_two_eq_zero_or_one (c.p.ram 0x86).toNat with e | e
      · exact res stair_push0 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hs, by simp [e]⟩, rfl⟩)
      · exact res stair_push1 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hs, by simp [e]⟩, rfl⟩)
    · refine (Area.cases stair_goes (q := (stairPre px (ups 1 0x28) [0xA0], stoodAt 0xA0)) (List.mem_map.2 ⟨px, hpx, rfl⟩) at_ fl (stair_pre h m st auto ip (pos v) hc) m).mono fun c' ⟨a, p⟩ => ?_
      have p : Known (stoodAt 0xA0) c'.p.ram := p
      have k {i : UInt16} (li : i < 0x800) (ni : inRanges footRanges i = false) := a.same i li ni
      exact ⟨wide a fun _ => shove_wide, fun i li ni => a.same i li (shove_wide ni), one_of p (by simp [stoodAt]), odd_of (p (0x490, odds) (by simp [stoodAt])), one_of p (by simp [stoodAt]),
        (k (by decide) (by decide)).trans h.page, .inl ⟨s, one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt])⟩,
        .inl ⟨k (by decide) (by decide), k (by decide) (by decide)⟩⟩
  · have s := Nat.lt_of_not_le s
    have hc : c.p.ram 0xCE ∈ ups 0xA0 0xAA := by
      rcases h.phase with ⟨_, a, _⟩ | ⟨j, a, _, _, b, d, _⟩
      · rw [a]; exact ups_mem (by decide) (by decide)
      · have := tri_small j (by unfold inTime at hn; split at hn <;> omega)
        exact ups_mem b (by omega)
    have b1 : (c.p.ram 0x86).toNat ≤ 0xE3 := b1
    have s' : 0xDC < (c.p.ram 0x86).toNat := s
    by_cases w : (c.p.ram 0x86).toNat = 0xDD ∧ c.p.ram 0x57 = 0
    · obtain ⟨px, v⟩ := w
      have px : c.p.ram 0x86 = (lastStep + 1).toUInt8 := UInt8.toNat_inj.1 (px.trans (by decide))
      refine (Area.cases stair_slip (List.mem_singleton.2 rfl) at_ fl (stair_pre h m st auto (List.mem_singleton.2 px) (List.mem_singleton.2 v) hc) m).mono fun c' ⟨a, p⟩ => ?_
      have p : Known (openAir ++ [(0x6D, .set [0x0B]), (0x86, .set [(lastStep + 1).toUInt8, (lastStep + 2).toUInt8]), (0x57, .set [0])]) c'.p.ram := p
      have p86 : c'.p.ram 0x86 = (lastStep + 1).toUInt8 ∨ c'.p.ram 0x86 = (lastStep + 2).toUInt8 := by
        simpa [VS.mem] using p (0x86, .set [(lastStep + 1).toUInt8, (lastStep + 2).toUInt8]) (by simp)
      have p57 : c'.p.ram 0x57 = 0 := one_of p (by simp)
      have k {i : UInt16} (li : i < 0x800) (ni : inRanges shoveAirRanges i = false) := a.same i li ni
      refine ⟨wide a fun _ => shove_air_wide, fun i li ni => a.same i li (shove_air_wide ni), one_of p (by simp [openAir]), odd_of (p (0x490, odds) (by simp [openAir])),
        (k (by decide) (by decide)).trans h.one, one_of p (by simp), .inr ⟨s, one_of p (by simp [openAir]), k (by decide) (by decide), k (by decide) (by decide), k (by decide) (by decide)⟩, ?_⟩
      rcases p86 with e | e
      · exact .inl ⟨e.trans px.symm, p57.trans v.symm⟩
      · exact .inr ⟨v, p57, by rw [e, px]; decide⟩
    · have res {px vs : List UInt8} (mem : (stairPre px vs (ups 0xA0 0xAA), openAir) ∈ stairOff) (h1 : c.p.ram 0x86 ∈ px) (h2 : c.p.ram 0x57 ∈ vs) :
          Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 shoveRanges c.p.ram c' ∧ StairFeet c.p.ram c'.p.ram := by
        refine (Area.cases stair_off mem at_ fl (stair_pre h m st auto h1 h2 hc) m).mono fun c' ⟨a, p⟩ => ?_
        have p : Known openAir c'.p.ram := p
        have k {i : UInt16} (li : i < 0x800) (ni : inRanges stayRanges i = false) := a.same i li ni
        exact ⟨wide a fun _ ni => stay_wide (shove_wide ni), fun i li ni => a.same i li (stay_wide (shove_wide ni)), one_of p (by simp [openAir]), odd_of (p (0x490, odds) (by simp [openAir])),
          (k (by decide) (by decide)).trans h.one, (k (by decide) (by decide)).trans h.page,
          .inr ⟨s, one_of p (by simp [openAir]), k (by decide) (by decide), k (by decide) (by decide), k (by decide) (by decide)⟩, .inl ⟨k (by decide) (by decide), k (by decide) (by decide)⟩⟩
      by_cases e : (c.p.ram 0x86).toNat = 0xDD
      · exact res (px := [(lastStep + 1).toUInt8]) List.mem_cons_self (List.mem_singleton.2 (UInt8.toNat_inj.1 (e.trans (by decide)))) (pos fun v => w ⟨e, v⟩)
      · exact res (px := ups (lastStep + 2) lastPixel) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) (ups_mem (show 0xDE ≤ _ by omega) b1) (ups_mem (Nat.zero_le _) v28)
end
end Smb.Level.Surface.Home
