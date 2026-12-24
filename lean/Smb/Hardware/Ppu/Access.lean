import Smb.Hardware.Ppu.DotOk
import Smb.Hardware.NesBus

/-!
# The access of a bus cycle: `PpuOk` is kept and the view changes by `acc`

The register writes are the only accesses that touch the schedule: a write to `$2001` during a
visible line's sprite phase reschedules the sprite-0 hit (and an early rendering enable the
overflow). The argument that an early enable only happens in that phase is
`sv_reg1`.
-/
namespace Smb.Hardware.Ppu
open Smb NES
set_option maxRecDepth 20000

/-- What `PpuOk` reads, apart from `vbl` and `suppressVbl`. -/
def pk (s : NES) := (s.fpos, s.flen, s.nextEv, s.evIdx, s.line, s.skipped, s.hitPos, s.overflowPos)

theorem ok_pk {y z : NES} (h : PpuOk y) (e : pk z = pk y) (hv : z.vbl = true → y.vbl = true)
    (hs : z.suppressVbl = true → y.suppressVbl = true ∨ z.fpos = 341) : PpuOk z := by
  simp only [pk, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  have hp : phPos z z.evIdx = phPos y y.evIdx := phPos_congr e4 e6 e2 e5
  have hl : phLo z z.evIdx = phLo y y.evIdx := phLo_congr e4 e6 e5
  exact
    { idx := by rw [e4]; exact h.idx
      skip := by rw [e6]; exact h.skip
      flen := by rw [e2, e6]; exact h.flen
      skip0 := by rw [e4, e6]; exact h.skip0
      next := by rw [e3, hp, e7, e8]; exact h.next
      lt := by rw [e1, e3]; exact h.lt
      hit := by rw [e1, e7]; exact h.hit
      ovf := by rw [e1, e8]; exact h.ovf
      line240 := by rw [e4, e5]; exact h.line240
      line0 := by rw [e4, e5]; exact h.line0
      lineL := by rw [e4, e5]; exact h.lineL
      lo := by rw [hl, e1]; exact h.lo
      vbl := fun v => by rw [e4]; exact h.vbl (hv v)
      supp := fun v => by
        rcases hs v with v | v
        · rw [e1]; exact h.supp v
        · exact v }

/-- Everything in the view and in `pk` except `ctrl`. -/
def qv (s : NES) :=
  (pk s, s.vbl, s.suppressVbl, s.cyc, s.frameDone, s.nmiLine, s.nmiPending, s.nmiPolled, s.dead,
   s.dmaPending, s.dmaPage)

theorem tv_of_qv {y z : NES} (e : qv z = qv y) (c : z.ctrl = y.ctrl) : tv z = tv y := by
  simp only [qv, pk, Prod.mk.injEq] at e
  obtain ⟨⟨e1, e2, _⟩, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18⟩ := e
  simp only [tv, e1, e2, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, c]

theorem ok_qv {y z : NES} (h : PpuOk y) (e : qv z = qv y) : PpuOk z := by
  simp only [qv, Prod.mk.injEq] at e
  exact ok_pk h e.1 (fun v => by rw [← e.2.1]; exact v) (fun v => Or.inl (by rw [← e.2.2.1]; exact v))

/-! ## Reads -/

theorem ppuRegRead_qv (s : NES) (a : UInt16) :
    pk (ppuRegRead s a).2 = pk s ∧
    ((ppuRegRead s a).2.ctrl = s.ctrl) ∧
    (a &&& 7 = 2 → (ppuRegRead s a).2.vbl = false ∧
      (ppuRegRead s a).2.suppressVbl = (s.suppressVbl || s.fpos == 341)) ∧
    (a &&& 7 ≠ 2 → (ppuRegRead s a).2.vbl = s.vbl ∧ (ppuRegRead s a).2.suppressVbl = s.suppressVbl) ∧
    ((ppuRegRead s a).2.cyc, (ppuRegRead s a).2.frameDone, (ppuRegRead s a).2.nmiLine,
      (ppuRegRead s a).2.nmiPending, (ppuRegRead s a).2.nmiPolled, (ppuRegRead s a).2.dead,
      (ppuRegRead s a).2.dmaPending, (ppuRegRead s a).2.dmaPage) =
    (s.cyc, s.frameDone, s.nmiLine, s.nmiPending, s.nmiPolled, s.dead, s.dmaPending, s.dmaPage) := by
  unfold ppuRegRead
  dsimp only
  split
  · rename_i h2
    have : a &&& 7 = 2 := h2
    refine ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd this h, rfl⟩
  · rename_i h4
    have : a &&& 7 = 4 := h4
    refine ⟨rfl, rfl, fun h => by rw [this] at h; exact absurd h (by decide), fun _ => ⟨rfl, rfl⟩, rfl⟩
  · rename_i h7
    have : a &&& 7 = 7 := h7
    refine ⟨rfl, rfl, fun h => by rw [this] at h; exact absurd h (by decide), fun _ => ⟨rfl, rfl⟩, rfl⟩
  · rename_i n2 n4 n7
    refine ⟨rfl, rfl, fun h => absurd h n2, fun _ => ⟨rfl, rfl⟩, rfl⟩

/-! ## Writes -/

theorem ppuMemWrite_f (s : NES) (a : UInt16) (b : UInt8) :
    (ppuMemWrite s a b).fpos = s.fpos ∧
    (ppuMemWrite s a b).flen = s.flen ∧
    (ppuMemWrite s a b).nextEv = s.nextEv ∧
    (ppuMemWrite s a b).evIdx = s.evIdx ∧
    (ppuMemWrite s a b).line = s.line ∧
    (ppuMemWrite s a b).skipped = s.skipped ∧
    (ppuMemWrite s a b).hitPos = s.hitPos ∧
    (ppuMemWrite s a b).overflowPos = s.overflowPos ∧
    (ppuMemWrite s a b).vbl = s.vbl ∧
    (ppuMemWrite s a b).suppressVbl = s.suppressVbl ∧
    (ppuMemWrite s a b).cyc = s.cyc ∧
    (ppuMemWrite s a b).frameDone = s.frameDone ∧
    (ppuMemWrite s a b).nmiLine = s.nmiLine ∧
    (ppuMemWrite s a b).nmiPending = s.nmiPending ∧
    (ppuMemWrite s a b).nmiPolled = s.nmiPolled ∧
    (ppuMemWrite s a b).dead = s.dead ∧
    (ppuMemWrite s a b).dmaPending = s.dmaPending ∧
    (ppuMemWrite s a b).dmaPage = s.dmaPage := by
  unfold ppuMemWrite; dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem regW_ctrl (B : NES) (a : UInt16) (b : UInt8) :
    (ppuRegWrite B a b).ctrl = if a &&& 7 = 0 ∧ B.dead = 0 then b else B.ctrl := by
  by_cases hd : B.dead = 0
  · rw [Keep.ppuRegWrite_ctrl B a b hd]; simp [hd]
  · by_cases h0 : a &&& 7 = 0
    · have hd' : (B.dead != 0) = true := by simpa using hd
      have h0' : (a &&& 7 == 0) = true := by simpa using h0
      unfold ppuRegWrite; simp only [hd', h0', Bool.true_or, Bool.and_self, ↓reduceIte]; simp [hd]
    · rw [Keep.ppuRegWrite_ctrl_ne B a b h0]; simp [h0]

theorem regW_qv_ne1 (B : NES) (a : UInt16) (b : UInt8) (h1 : a &&& 7 ≠ 1) :
    qv (ppuRegWrite B a b) = qv B := by
  have h1' : (a &&& 7 == 1) = false := by simpa using h1
  have e0 : (ppuRegWrite B a b).fpos = B.fpos := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.fpos, setOam, ((ppuMemWrite_f _ _ _).1), ite_self]
  have e1 : (ppuRegWrite B a b).flen = B.flen := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.flen, setOam, ((ppuMemWrite_f _ _ _).2.1), ite_self]
  have e2 : (ppuRegWrite B a b).nextEv = B.nextEv := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.nextEv, setOam, ((ppuMemWrite_f _ _ _).2.2.1), ite_self]
  have e3 : (ppuRegWrite B a b).evIdx = B.evIdx := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.evIdx, setOam, ((ppuMemWrite_f _ _ _).2.2.2.1), ite_self]
  have e4 : (ppuRegWrite B a b).line = B.line := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.line, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.1), ite_self]
  have e5 : (ppuRegWrite B a b).skipped = B.skipped := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.skipped, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.1), ite_self]
  have e6 : (ppuRegWrite B a b).hitPos = B.hitPos := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.hitPos, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.1), ite_self]
  have e7 : (ppuRegWrite B a b).overflowPos = B.overflowPos := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.overflowPos, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.1), ite_self]
  have e8 : (ppuRegWrite B a b).vbl = B.vbl := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.vbl, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.1), ite_self]
  have e9 : (ppuRegWrite B a b).suppressVbl = B.suppressVbl := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.suppressVbl, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.2.1), ite_self]
  have e10 : (ppuRegWrite B a b).cyc = B.cyc := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.cyc, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.2.2.1), ite_self]
  have e11 : (ppuRegWrite B a b).frameDone = B.frameDone := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.frameDone, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.2.2.2.1), ite_self]
  have e12 : (ppuRegWrite B a b).nmiLine = B.nmiLine := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.nmiLine, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.2.2.2.2.1), ite_self]
  have e13 : (ppuRegWrite B a b).nmiPending = B.nmiPending := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.nmiPending, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1), ite_self]
  have e14 : (ppuRegWrite B a b).nmiPolled = B.nmiPolled := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.nmiPolled, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), ite_self]
  have e15 : (ppuRegWrite B a b).dead = B.dead := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.dead, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), ite_self]
  have e16 : (ppuRegWrite B a b).dmaPending = B.dmaPending := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.dmaPending, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), ite_self]
  have e17 : (ppuRegWrite B a b).dmaPage = B.dmaPage := by
    unfold ppuRegWrite
    simp only [h1', Bool.false_eq_true, ↓reduceIte, apply_ite NES.dmaPage, setOam, ((ppuMemWrite_f _ _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2), ite_self]
  simp only [qv, pk, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]

/-! ## `$2001` -/

/-- The early-enable test of `ppuRegWrite` (copied). -/
def earlyE (s : NES) (b : UInt8) : Bool :=
  let oldRender := s.mask &&& 0x18 != 0
  let newRender := b &&& 0x18 != 0
  let start := line0 s + s.line * 341
  !oldRender && newRender && s.line < 240 && s.fpos ≥ start &&
    s.fpos - start ≤ 60 && s.sp0x == 0x100 && s.oamaddr == 0

/-- `ppuRegWrite` on register 1, with the `unmodelled` update left as a parameter. -/
def reg1W (B : NES) (b : UInt8) (u : Bool) : NES :=
  let s := { B with iolatch := b, ioLow := B.cyc, ioBit5 := B.cyc, ioHigh := B.cyc }
  if s.dead != 0 && ((1 : UInt16) == 0 || (1 : UInt16) == 1 || (1 : UInt16) == 5 || (1 : UInt16) == 6) then s else
  let start := line0 s + s.line * 341
  let early := earlyE s b
  let s := { s with unmodelled := u }
  let s := { s with iolatch := b }
  let s := { s with mask := b }
  let s := if early then { s with overflowPos := spriteOverflow s } else s
  if s.evIdx == 5 || s.evIdx == 6 then
    let firstX := if s.fpos ≥ start then s.fpos - start else 0
    let hit := if s.hitPos != NONE && s.hitPos ≤ s.fpos + 3 then s.hitPos else lineHit s firstX
    sched { s with hitPos := hit, evIdx := 5 }
  else s

theorem reg1_eq (B : NES) (a : UInt16) (b : UInt8) (h1 : a &&& 7 = 1) :
    ∃ u, ppuRegWrite B a b = reg1W B b u := by
  refine Exists.intro ?u ?h
  case h =>
    unfold ppuRegWrite
    rw [h1]
    rfl

theorem earlyE_spec (s : NES) (b : UInt8) (h : earlyE s b = true) :
    s.line < 240 ∧ lstart s ≤ s.fpos ∧ s.fpos - lstart s ≤ 60 := by
  unfold earlyE at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

/-- An early enable only happens while waiting for a line's end (old `sv_reg1`'s `hline`). -/
theorem early_six (B : NES) (h : PpuOk B) (hl : B.line < 240) (hs : lstart B ≤ B.fpos) : B.evIdx = 6 := by
  have hlt := h.lt; have hk := h.skip
  have hph : phPos B B.evIdx ≥ B.nextEv := by
    have := (min3 (phPos B B.evIdx) B.hitPos B.overflowPos).1; rw [← h.next] at this; exact this
  rcases h.idx with e | e | e | e | e | e | e
  · have := h.line240 (Or.inl e); rw [this] at hl; exact absurd hl (by decide)
  · have := h.line240 (Or.inr (Or.inl e)); rw [this] at hl; exact absurd hl (by decide)
  · have := h.line240 (Or.inr (Or.inr (Or.inl e))); rw [this] at hl; exact absurd hl (by decide)
  · have hl0 := h.line0 e
    rw [e] at hph; simp only [phPos] at hph
    simp only [lstart, line0, hl0] at hs
    exfalso; revert hlt hph hs hk; generalize B.fpos = f; generalize B.nextEv = n; generalize B.skipped = k
    bv_decide
  · rw [e] at hph; simp only [phPos] at hph
    simp only [lstart] at hs
    exfalso; revert hlt hph hs; generalize B.fpos = f; generalize B.nextEv = n
    generalize line0 B + B.line * 341 = q; bv_decide
  · exact e
  · have := h.line240 (Or.inr (Or.inr (Or.inr e))); rw [this] at hl; exact absurd hl (by decide)

/-- Rescheduling in the sprite phase of a line. -/
theorem ok_sched6 (B Y : NES) (h : PpuOk B) (e : B.evIdx = 6) (ye : Y.evIdx = 6)
    (e1 : Y.fpos = B.fpos) (e2 : Y.flen = B.flen) (e3 : Y.line = B.line) (e4 : Y.skipped = B.skipped)
    (e5 : Y.vbl = B.vbl) (e6 : Y.suppressVbl = B.suppressVbl)
    (hh : Y.fpos < Y.hitPos) (ho : Y.fpos < Y.overflowPos) :
    PpuOk (sched Y) ∧ (sched Y).evIdx = 6 ∧ tv (sched Y) = tv Y := by
  have hb : Pre B := ⟨h.idx, h.skip, h.flen, h.skip0, h.line240, h.line0, h.lineL, h.lo, h.vbl⟩
  have hy : Pre Y := hb.congr (by rw [ye, e]) e4 e2 e3 e1 e5
  have hp : phPos Y Y.evIdx = phPos B B.evIdx := phPos_congr (by rw [ye, e]) e4 e2 e3
  have hph : B.fpos < phPos B B.evIdx := by
    have := (min3 (phPos B B.evIdx) B.hitPos B.overflowPos).1; rw [← h.next] at this
    have := h.lt; revert this ‹B.nextEv ≤ phPos B B.evIdx›
    generalize B.fpos = f; generalize B.nextEv = n; generalize phPos B B.evIdx = q; bv_decide
  rw [sched_of Y hy]
  refine ⟨?_, ye, rfl⟩
  have hm := min3 (phPos Y Y.evIdx) Y.hitPos Y.overflowPos
  have hlt : Y.fpos < min (phPos Y Y.evIdx) (min Y.hitPos Y.overflowPos) := by
    rcases hm.2.2.2 with r | r | r <;> rw [r]
    · rw [hp, e1]; exact hph
    · exact hh
    · exact ho
  exact
    { idx := hy.idx, skip := hy.skip, flen := hy.flen, skip0 := hy.skip0, next := rfl, lt := hlt,
      hit := hh, ovf := ho, line240 := hy.line240, line0 := hy.line0, lineL := hy.lineL, lo := hy.lo,
      vbl := hy.vbl,
      supp := fun v => by
        have := h.supp (by rw [← e6]; exact v)
        show Y.fpos = 341; rw [e1]; exact this }

/-- `Y` agrees with `B` on the view and the frame, except the sprite events and the schedule. -/
def Agree (B Y : NES) : Prop :=
  Y.fpos = B.fpos ∧ Y.flen = B.flen ∧ Y.line = B.line ∧ Y.skipped = B.skipped ∧ Y.vbl = B.vbl ∧
  Y.suppressVbl = B.suppressVbl ∧ Y.cyc = B.cyc ∧ Y.frameDone = B.frameDone ∧ Y.ctrl = B.ctrl ∧
  Y.nmiLine = B.nmiLine ∧ Y.nmiPending = B.nmiPending ∧ Y.nmiPolled = B.nmiPolled ∧ Y.dead = B.dead ∧
  Y.dmaPending = B.dmaPending ∧ Y.dmaPage = B.dmaPage

theorem fin_reg1 (B Y : NES) (h : PpuOk B) (h6 : B.evIdx = 6) (ye : Y.evIdx = 5) (ag : Agree B Y)
    (hh : B.fpos < Y.hitPos) (ho : B.fpos < Y.overflowPos) :
    PpuOk (sched Y) ∧ tv (sched Y) = tv B := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := ag
  have hb : Pre B := ⟨h.idx, h.skip, h.flen, h.skip0, h.line240, h.line0, h.lineL, h.lo, h.vbl⟩
  have hy : Pre { Y with evIdx := 6 } := hb.congr (by rw [h6]) e4 e2 e3 e1 e5
  rw [sched_five Y ye (ph_ne _ hy)]
  obtain ⟨r1, _, r3⟩ := ok_sched6 B { Y with evIdx := 6 } h h6 rfl e1 e2 e3 e4 e5 e6
    (by show Y.fpos < Y.hitPos; rw [e1]; exact hh) (by show Y.fpos < Y.overflowPos; rw [e1]; exact ho)
  refine ⟨r1, ?_⟩
  rw [r3]
  simp only [tv, e1, e2, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]

theorem hit_ok (B Z : NES) (fx : UInt32) (zl : Z.line = B.line) (zk : Z.skipped = B.skipped)
    (hl : B.line < 240) (hk : B.skipped ≤ 1) (hfl : B.fpos ≤ 89341) (hfx : lstart B + fx = B.fpos) :
    B.fpos < lineHit Z fx := by
  have hl' : Z.line < 240 := by rw [zl]; exact hl
  have hk' : Z.skipped ≤ 1 := by rw [zk]; exact hk
  rcases lineHit_bound Z fx hl' hk' with r | r
  · rw [r]; unfold NONE; revert hfl; generalize B.fpos = f; bv_decide
  · have r1 := r.1
    have : lstart Z = lstart B := by simp only [lstart, line0, zl, zk]
    rw [this] at r1
    rw [← hfx] at hfl ⊢
    revert r1 hfl hl hk; simp only [lstart, line0]
    generalize lineHit Z fx = v; generalize B.skipped = k; generalize B.line = l; bv_decide

theorem ovf_ok (B Z : NES) (zl : Z.line = B.line) (zk : Z.skipped = B.skipped)
    (hl : B.line < 240) (hk : B.skipped ≤ 1) (hfl : B.fpos ≤ 89341) (es2 : lstart B ≤ B.fpos)
    (es3 : B.fpos - lstart B ≤ 60) : B.fpos < spriteOverflow Z := by
  have hl' : Z.line < 240 := by rw [zl]; exact hl
  have hk' : Z.skipped ≤ 1 := by rw [zk]; exact hk
  rcases spriteOverflow_bound Z hl' hk' with r | r
  · rw [r]; unfold NONE; revert hfl; generalize B.fpos = f; bv_decide
  · have r1 := r.1
    have : lstart Z = lstart B := by simp only [lstart, line0, zl, zk]
    rw [this] at r1
    revert r1 es2 es3 hl hk hfl; simp only [lstart, line0]
    generalize spriteOverflow Z = v; generalize B.skipped = k; generalize B.line = l
    generalize B.fpos = f; bv_decide

theorem reg1W_ok (B : NES) (b : UInt8) (u : Bool) (h : PpuOk B) :
    PpuOk (reg1W B b u) ∧ tv (reg1W B b u) = tv B := by
  unfold reg1W
  dsimp only
  split
  · exact ⟨ok_qv h rfl, tv_of_qv rfl rfl⟩
  · have hfl := (ph_at B h).1
    by_cases h6 : B.evIdx = 6
    · have hl := h.lineL (Or.inr h6)
      have hk := h.skip
      have hlo := h.lo
      rw [h6] at hlo; simp only [phLo] at hlo
      have h66 : (B.evIdx == 5 || B.evIdx == 6) = true := by rw [h6]; decide
      by_cases hE : earlyE { B with iolatch := b, ioLow := B.cyc, ioBit5 := B.cyc, ioHigh := B.cyc } b = true
      · have es := earlyE_spec _ b hE
        simp only [hE, h66, ↓reduceIte]
        refine fin_reg1 B _ h h6 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_
        · split
          · exact h.hit
          · refine hit_ok B _ _ ?_ ?_ hl hk hfl ?_
            · rfl
            · rfl
            show lstart B + (if B.fpos ≥ lstart B then B.fpos - lstart B else 0) = B.fpos
            rw [if_pos hlo]
            generalize lstart B = q at hlo ⊢; revert hlo; generalize B.fpos = f; bv_decide
        · obtain ⟨_, es2, es3⟩ := es
          refine ovf_ok B _ ?_ ?_ hl hk hfl es2 es3
          · rfl
          · rfl
      · have hE' : earlyE { B with iolatch := b, ioLow := B.cyc, ioBit5 := B.cyc, ioHigh := B.cyc } b = false := by
          simpa using hE
        simp only [hE', h66, Bool.false_eq_true, ↓reduceIte]
        refine fin_reg1 B _ h h6 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ h.ovf
        · split
          · exact h.hit
          · refine hit_ok B _ _ ?_ ?_ hl hk hfl ?_
            · rfl
            · rfl
            show lstart B + (if B.fpos ≥ lstart B then B.fpos - lstart B else 0) = B.fpos
            rw [if_pos hlo]
            generalize lstart B = q at hlo ⊢; revert hlo; generalize B.fpos = f; bv_decide
    · have hE : earlyE { B with iolatch := b, ioLow := B.cyc, ioBit5 := B.cyc, ioHigh := B.cyc } b = false := by
        cases hc : earlyE { B with iolatch := b, ioLow := B.cyc, ioBit5 := B.cyc, ioHigh := B.cyc } b
        · rfl
        · have es := earlyE_spec _ b hc
          exact absurd (early_six B h es.1 es.2.1) h6
      have h5 : B.evIdx ≠ 5 := by rcases h.idx with e | e | e | e | e | e | e <;> rw [e] <;> decide
      have h56 : (B.evIdx == 5 || B.evIdx == 6) = false := by simp [h5, h6]
      simp only [hE, h56, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ok_qv h rfl, tv_of_qv rfl rfl⟩

end Smb.Hardware.Ppu
