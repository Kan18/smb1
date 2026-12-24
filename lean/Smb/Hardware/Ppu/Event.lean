import Smb.Hardware.Ppu.Sched

/-!
# One PPU event

`W` is the invariant while events at one position are being handled (the strict inequalities
of `PpuOk` weakened to `≤`), `mu` counts the events still due at the current position. Handling a
due event keeps `W`, lowers `mu`, and either leaves the view and the phase alone (a sprite event)
or is the phase event at its position, with its effect `PhR` on the view, after which nothing is
due. The case split is by the kind of event.
-/
namespace Smb.Hardware.Ppu
open Smb NES
set_option maxRecDepth 20000

/-- All of the shape but `nextEv` and the position. -/
structure Pre (s : NES) : Prop where
  idx : VIdx s.evIdx
  skip : s.skipped ≤ 1
  flen : s.flen = 262 * 341 - s.skipped
  skip0 : s.evIdx ≤ 3 → s.skipped = 0
  line240 : (s.evIdx = 0 ∨ s.evIdx = 1 ∨ s.evIdx = 2 ∨ s.evIdx = 7) → s.line = 240
  line0 : s.evIdx = 3 → s.line = 0
  lineL : (s.evIdx = 4 ∨ s.evIdx = 6) → s.line < 240
  lo : phLo s s.evIdx ≤ s.fpos
  vbl : s.vbl = true → s.evIdx = 1

/-- While handling events at one position. -/
structure W (s : NES) : Prop extends Pre s where
  next : s.nextEv = min (phPos s s.evIdx) (min s.hitPos s.overflowPos)
  le : s.fpos ≤ s.nextEv
  hle : s.fpos ≤ s.hitPos
  ole : s.fpos ≤ s.overflowPos
  supp : s.suppressVbl = true → s.fpos = 341 ∨ (s.fpos = 342 ∧ s.evIdx = 0)

/-- Events due at the current position. -/
def mu (s : NES) : Nat :=
  (if s.hitPos = s.fpos then 1 else 0) + (if s.overflowPos = s.fpos then 1 else 0) +
  (if phPos s s.evIdx = s.fpos then 1 else 0)

/-- The effect of phase event `e` on the view. -/
def PhR (e : UInt8) (v v' : TV) : Prop :=
  if e = 0 then v' = { v with vbl := !v.suppressVbl, suppressVbl := false }
  else if e = 1 then v' = { v with vbl := false, dead := 0 }
  else if e = 3 then v' = { v with flen := 89341 } ∨ v' = { v with flen := 89342 }
  else if e = 7 then v' = { v with fpos := v.fpos - v.flen, frameDone := true, flen := 89342 }
  else v' = v

/-! ## Positions of the phase events -/

theorem ph_bounds (y : NES) (h : Pre y) :
    phLo y y.evIdx < phPos y y.evIdx ∧ phPos y y.evIdx ≤ 89342 := by
  have hk := h.skip
  rcases h.idx with e | e | e | e | e | e | e <;> simp only [e, phPos, phLo]
  · decide
  · decide
  · decide
  · decide
  · have hl := h.lineL (Or.inl e)
    simp only [line0]
    split
    · rename_i h0; rw [h0]; revert hk; generalize y.skipped = k; bv_decide
    · rename_i h0
      revert hk hl h0; generalize y.skipped = k; generalize y.line = l; bv_decide
  · have hl := h.lineL (Or.inr e)
    simp only [line0]
    revert hk hl; generalize y.skipped = k; generalize y.line = l; bv_decide
  · have hf := h.flen
    have hl := h.line240 (Or.inr (Or.inr (Or.inr e)))
    simp only [line0, hf, hl]
    revert hk; generalize y.skipped = k; bv_decide

theorem ph_ne (y : NES) (h : Pre y) : phPos y y.evIdx ≠ NONE := by
  have := (ph_bounds y h).2
  intro e; rw [e] at this; exact absurd this (by decide)

theorem sched_of (y : NES) (h : Pre y) :
    sched y = { y with nextEv := min (phPos y y.evIdx) (min y.hitPos y.overflowPos) } :=
  sched_eq y h.idx (ph_ne y h)

/-- `y` and `z` agree on everything the schedule and the view look at. -/
structure Same (y z : NES) : Prop where
  fpos : z.fpos = y.fpos
  flen : z.flen = y.flen
  line : z.line = y.line
  skipped : z.skipped = y.skipped
  evIdx : z.evIdx = y.evIdx
  hitPos : z.hitPos = y.hitPos
  overflowPos : z.overflowPos = y.overflowPos
  nextEv : z.nextEv = y.nextEv
  vbl : z.vbl = y.vbl
  suppressVbl : z.suppressVbl = y.suppressVbl
  tv : tv z = tv y

theorem fetchSprite0_same (x : NES) : Same x (fetchSprite0 x) := by
  unfold fetchSprite0; dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem phLo_congr {y z : NES} (e1 : z.evIdx = y.evIdx) (e2 : z.skipped = y.skipped)
    (e4 : z.line = y.line) : phLo z z.evIdx = phLo y y.evIdx := by
  simp only [phLo, line0, e1, e2, e4]

theorem phPos_congr {y z : NES} (e1 : z.evIdx = y.evIdx) (e2 : z.skipped = y.skipped)
    (e3 : z.flen = y.flen) (e4 : z.line = y.line) : phPos z z.evIdx = phPos y y.evIdx := by
  simp only [phPos, line0, e1, e2, e3, e4]

theorem Pre.congr {y z : NES} (h : Pre y) (e1 : z.evIdx = y.evIdx) (e2 : z.skipped = y.skipped)
    (e3 : z.flen = y.flen) (e4 : z.line = y.line) (e5 : z.fpos = y.fpos) (e6 : z.vbl = y.vbl) :
    Pre z where
  idx := by rw [e1]; exact h.idx
  skip := by rw [e2]; exact h.skip
  flen := by rw [e3, e2]; exact h.flen
  skip0 := by rw [e1, e2]; exact h.skip0
  line240 := by rw [e1, e4]; exact h.line240
  line0 := by rw [e1, e4]; exact h.line0
  lineL := by rw [e1, e4]; exact h.lineL
  lo := by rw [phLo_congr e1 e2 e4, e5]; exact h.lo
  vbl := by rw [e1, e6]; exact h.vbl

/-! ## The step -/

/-- Leaving a position: the result of a phase event, after `sched`. -/
theorem fin_phase (y : NES) (h : Pre y) (hp : y.fpos < phPos y y.evIdx) (hh : y.fpos < y.hitPos)
    (ho : y.fpos < y.overflowPos) (hs : y.suppressVbl = false) :
    W (sched y) ∧ mu (sched y) = 0 := by
  rw [sched_of y h]
  obtain ⟨m1, m2, m3, _⟩ := min3 (phPos y y.evIdx) y.hitPos y.overflowPos
  have hp' : phPos { y with nextEv := min (phPos y y.evIdx) (min y.hitPos y.overflowPos) }
      { y with nextEv := min (phPos y y.evIdx) (min y.hitPos y.overflowPos) }.evIdx = phPos y y.evIdx := rfl
  refine ⟨{ toPre := h.congr rfl rfl rfl rfl rfl rfl, next := rfl, le := ?_, hle := Nat.le_of_lt hh |> fun _ => ?_, ole := ?_,
            supp := fun e => absurd e (by simp [hs]) }, ?_⟩
  · show y.fpos ≤ min (phPos y y.evIdx) (min y.hitPos y.overflowPos)
    have := min3 (phPos y y.evIdx) y.hitPos y.overflowPos
    rcases this.2.2.2 with e | e | e <;> rw [e]
    · exact UInt32.le_of_lt hp
    · exact UInt32.le_of_lt hh
    · exact UInt32.le_of_lt ho
  · exact UInt32.le_of_lt hh
  · exact UInt32.le_of_lt ho
  · simp only [mu, hp']
    have a1 : y.hitPos ≠ y.fpos := fun e => by rw [e] at hh; exact UInt32.lt_irrefl _ hh
    have a2 : y.overflowPos ≠ y.fpos := fun e => by rw [e] at ho; exact UInt32.lt_irrefl _ ho
    have a3 : phPos y y.evIdx ≠ y.fpos := fun e => by rw [e] at hp; exact UInt32.lt_irrefl _ hp
    simp [a1, a2, a3]

/-- What a phase event needs: it is due at its position, and both sprite events are later. -/
structure PhaseAt (x : NES) : Prop where
  w : W x
  pos : x.fpos = phPos x x.evIdx
  hit : x.fpos < x.hitPos
  ovf : x.fpos < x.overflowPos
  n1 : ¬ (x.hitPos == x.nextEv) = true
  n2 : ¬ (x.overflowPos == x.nextEv) = true

theorem supp_false (x : NES) (hw : W x) (h1 : x.fpos ≠ 341) (h2 : x.fpos ≠ 342) : x.suppressVbl = false := by
  cases hs : x.suppressVbl
  · rfl
  · rcases hw.supp hs with e | e
    · exact absurd e h1
    · exact absurd e.1 h2

/-- The result of the phase event's own update, before `sched`, and what `fin_phase` needs. -/
theorem phase0 (x : NES) (h : PhaseAt x) (e : x.evIdx = 0) :
    W (handleEv x) ∧ mu (handleEv x) = 0 ∧ PhR x.evIdx (tv x) (tv (handleEv x)) := by
  have hf := h.pos
  rw [e] at hf; simp only [phPos] at hf
  have hpre : Pre { x with vbl := !x.suppressVbl, suppressVbl := false, evIdx := 1 } :=
    { idx := Or.inr (Or.inl rfl), skip := h.w.skip, flen := h.w.flen, skip0 := fun _ => h.w.skip0 (by rw [e]; decide),
      line240 := fun _ => h.w.line240 (Or.inl e), line0 := by intro e'; simp at e',
      lineL := by intro e'; simp at e',
      lo := by show (342 : UInt32) ≤ x.fpos; rw [hf]; decide, vbl := fun _ => rfl }
  have hu : handleEv x = sched { x with vbl := !x.suppressVbl, suppressVbl := false, evIdx := 1 } := by
    unfold handleEv; rw [if_neg h.n1, if_neg h.n2]; simp only [e]
  rw [hu]
  obtain ⟨a, b⟩ := fin_phase _ hpre (by show x.fpos < 21 * 341 + 1; rw [hf]; decide) h.hit h.ovf rfl
  refine ⟨a, b, ?_⟩
  rw [sched_of _ hpre]
  simp only [PhR, e, if_true]
  rfl

theorem le32 (a : UInt32) : a ≤ a := by bv_decide

theorem fin_gen (y : NES) (h : Pre y) (hp : y.fpos < phPos y y.evIdx) (hh : y.fpos < y.hitPos)
    (ho : y.fpos < y.overflowPos) (hs : y.suppressVbl = false) (P : TV → Prop) (hP : P (tv y)) :
    W (sched y) ∧ mu (sched y) = 0 ∧ P (tv (sched y)) := by
  obtain ⟨a, b⟩ := fin_phase y h hp hh ho hs
  refine ⟨a, b, ?_⟩
  rw [sched_of y h]; exact hP

theorem fpos_le (x : NES) (hw : W x) : x.fpos ≤ 89342 := by
  have h1 := hw.le; have h2 := hw.next; have h3 := (ph_bounds x hw.toPre).2
  have := (min3 (phPos x x.evIdx) x.hitPos x.overflowPos).1
  rw [← h2] at this
  revert h1 h3 this; generalize x.fpos = f; generalize x.nextEv = n; generalize phPos x x.evIdx = q
  bv_decide

theorem phase1 (x : NES) (h : PhaseAt x) (e : x.evIdx = 1) :
    W (handleEv x) ∧ mu (handleEv x) = 0 ∧ PhR x.evIdx (tv x) (tv (handleEv x)) := by
  have hf := h.pos
  rw [e] at hf; simp only [phPos] at hf
  have hs := supp_false x h.w (by rw [hf]; decide) (by rw [hf]; decide)
  unfold handleEv; rw [if_neg h.n1, if_neg h.n2]; simp only [e]
  refine fin_gen _ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact ⟨((by simp [VIdx])),
      (h.w.skip),
      (h.w.flen),
      (fun _ => h.w.skip0 (by rw [e]; decide)),
      (fun _ => h.w.line240 (Or.inr (Or.inl e))),
      (by intro e'; simp at e'),
      (by intro e'; simp at e'),
      ((by show (21 * 341 + 1 : UInt32) ≤ x.fpos; rw [hf]; decide)),
      ((by intro e'; simp at e'))⟩
  · show x.fpos < 21 * 341 + 304; rw [hf]; decide
  · exact h.hit
  · exact h.ovf
  · exact hs
  · simp only [PhR]; rfl

theorem phase2 (x : NES) (h : PhaseAt x) (e : x.evIdx = 2) :
    W (handleEv x) ∧ mu (handleEv x) = 0 ∧ PhR x.evIdx (tv x) (tv (handleEv x)) := by
  have hf := h.pos
  rw [e] at hf; simp only [phPos] at hf
  have hs := supp_false x h.w (by rw [hf]; decide) (by rw [hf]; decide)
  have hv : x.vbl = false := by
    cases hv : x.vbl
    · rfl
    · have := h.w.vbl hv; rw [e] at this; exact absurd this (by decide)
  unfold handleEv; rw [if_neg h.n1, if_neg h.n2]; simp only [e]
  refine fin_gen _ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact ⟨((by simp [VIdx])),
      (h.w.skip),
      (h.w.flen),
      (fun _ => h.w.skip0 (by rw [e]; decide)),
      (by intro e'; simp at e'),
      (fun _ => rfl),
      (by intro e'; simp at e'),
      ((by show (21 * 341 + 304 : UInt32) ≤ x.fpos; rw [hf]; decide)),
      (by intro e'; simp only at e'; rw [hv] at e'; exact absurd e' (by decide))⟩
  · show x.fpos < 21 * 341 + 339; rw [hf]; decide
  · exact h.hit
  · exact h.ovf
  · exact hs
  · simp only [PhR]; rfl

theorem phase3 (x : NES) (h : PhaseAt x) (e : x.evIdx = 3) :
    W (handleEv x) ∧ mu (handleEv x) = 0 ∧ PhR x.evIdx (tv x) (tv (handleEv x)) := by
  have hf := h.pos
  rw [e] at hf; simp only [phPos] at hf
  have hs := supp_false x h.w (by rw [hf]; decide) (by rw [hf]; decide)
  have hv : x.vbl = false := by
    cases hv : x.vbl
    · rfl
    · have := h.w.vbl hv; rw [e] at this; exact absurd this (by decide)
  have hl := h.w.line0 e
  unfold handleEv; rw [if_neg h.n1, if_neg h.n2]; simp only [e]
  generalize hS : (if (x.odd != 0 && x.mask &&& 24 != 0) = true then (1 : UInt32) else 0) = S
  have hS1 : S = 0 ∨ S = 1 := by rw [← hS]; split <;> simp
  have hS2 : S ≤ 1 := by rcases hS1 with r | r <;> rw [r] <;> decide
  refine fin_gen _ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact ⟨((by simp [VIdx])),
      (hS2),
      (rfl),
      (by intro e'; simp at e'),
      (by intro e'; simp at e'),
      (by intro e'; simp at e'),
      (fun _ => by show x.line < 240; rw [hl]; decide),
      ((by show phLo _ 4 ≤ x.fpos; simp only [phLo, hl, if_true]; rw [hf]; decide)),
      (by intro e'; simp only at e'; rw [hv] at e'; exact absurd e' (by decide))⟩
  · show x.fpos < line0 _ + _ * 341; simp only [line0, hl, hf]
    revert hS2; generalize S = k; bv_decide
  · exact h.hit
  · exact h.ovf
  · exact hs
  · simp only [PhR]
    rcases hS1 with r | r <;> subst r
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem phase4 (x : NES) (h : PhaseAt x) (e : x.evIdx = 4) :
    W (handleEv x) ∧ mu (handleEv x) = 0 ∧ PhR x.evIdx (tv x) (tv (handleEv x)) := by
  have hf := h.pos
  rw [e] at hf; simp only [phPos] at hf
  have hle := fpos_le x h.w
  have hs := supp_false x h.w (by rw [hf]; simp only [line0]; have := h.w.skip; have := h.w.lineL (Or.inl e); revert this; revert ‹x.skipped ≤ 1›; generalize x.skipped = k; generalize x.line = l; bv_decide)
    (by rw [hf]; simp only [line0]; have := h.w.skip; have := h.w.lineL (Or.inl e); revert this; revert ‹x.skipped ≤ 1›; generalize x.skipped = k; generalize x.line = l; bv_decide)
  have hv : x.vbl = false := by
    cases hv : x.vbl
    · rfl
    · have := h.w.vbl hv; rw [e] at this; exact absurd this (by decide)
  have hl := h.w.lineL (Or.inl e)
  have hk := h.w.skip
  unfold handleEv; rw [if_neg h.n1, if_neg h.n2]; simp only [e]
  have hpre : Pre { x with hitPos := lineHit x, overflowPos := spriteOverflow x, evIdx := 6 } :=
    { idx := (by simp [VIdx]), skip := hk, flen := h.w.flen,
      skip0 := by intro e'; simp at e',
      line240 := by intro e'; simp at e', line0 := by intro e'; simp at e',
      lineL := fun _ => hl,
      lo := (by show line0 x + x.line * 341 ≤ x.fpos; rw [hf]; exact le32 _),
      vbl := by intro e'; simp only at e'; rw [hv] at e'; exact absurd e' (by decide) }
  rw [sched_five _ rfl (ph_ne _ hpre)]
  refine fin_gen _ hpre ?_ ?_ ?_ hs _ ?_
  · show x.fpos < line0 x + x.line * 341 + 256; rw [hf]; simp only [line0]
    revert hl hk; generalize x.skipped = k; generalize x.line = l; bv_decide
  · show x.fpos < lineHit x 0
    rcases lineHit_bound x 0 hl hk with r | r
    · rw [r]; unfold NONE; revert hle; generalize x.fpos = f; bv_decide
    · have r1 := r.1; rw [hf]; simp only [lstart] at r1
      revert r1 hl hk; generalize lineHit x 0 = v; simp only [line0]
      generalize x.skipped = k; generalize x.line = l; bv_decide
  · show x.fpos < spriteOverflow x
    rcases spriteOverflow_bound x hl hk with r | r
    · rw [r]; unfold NONE; revert hle; generalize x.fpos = f; bv_decide
    · have r1 := r.1; rw [hf]; simp only [lstart] at r1
      revert r1 hl hk; generalize spriteOverflow x = v; simp only [line0]
      generalize x.skipped = k; generalize x.line = l; bv_decide
  · simp only [PhR]; rfl

/-- What a line's end does before it moves to the next line. -/
def lineEndMid (s : NES) : NES :=
  if s.mask &&& 0x18 != 0 then
    let s := fetchSprite0 { s with v := incY s.v }
    { s with oamaddr := 0, v := (s.v &&& 0xFBE0) ||| (s.t &&& 0x041F) }
  else { s with sp0x := 0x100 }

theorem lineEndMid_same (x : NES) : Same x (lineEndMid x) := by
  unfold lineEndMid
  split
  · have h := fetchSprite0_same { x with v := incY x.v }
    exact ⟨h.fpos, h.flen, h.line, h.skipped, h.evIdx, h.hitPos, h.overflowPos, h.nextEv, h.vbl,
      h.suppressVbl, h.tv⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem handle_six (x : NES) (e : x.evIdx = 6) (h1 : ¬ (x.hitPos == x.nextEv) = true)
    (h2 : ¬ (x.overflowPos == x.nextEv) = true) :
    handleEv x = (let s := lineEndMid x
      let s := { s with line := s.line + 1 }
      if s.line < (240 : UInt32) then sched { s with evIdx := 4 } else sched { s with evIdx := 7 }) := by
  unfold handleEv
  rw [if_neg h1, if_neg h2]
  split
  all_goals first
    | rfl
    | (exfalso; simp_all; done)

theorem phase6 (x : NES) (h : PhaseAt x) (e : x.evIdx = 6) :
    W (handleEv x) ∧ mu (handleEv x) = 0 ∧ PhR x.evIdx (tv x) (tv (handleEv x)) := by
  have hf := h.pos
  rw [e] at hf; simp only [phPos] at hf
  have hl := h.w.lineL (Or.inr e)
  have hk := h.w.skip
  have hfl := h.w.flen
  have hs := supp_false x h.w
    (by rw [hf]; simp only [line0]; revert hl hk; generalize x.skipped = k; generalize x.line = l; bv_decide)
    (by rw [hf]; simp only [line0]; revert hl hk; generalize x.skipped = k; generalize x.line = l; bv_decide)
  have hv : x.vbl = false := by
    cases hv : x.vbl
    · rfl
    · have := h.w.vbl hv; rw [e] at this; exact absurd this (by decide)
  rw [handle_six x e h.n1 h.n2]
  have sm := lineEndMid_same x
  generalize lineEndMid x = M at sm
  dsimp only
  have mf := sm.fpos; have ml := sm.line; have mk := sm.skipped; have mfl := sm.flen
  split
  · rename_i hlt
    simp only [ml] at hlt
    refine fin_gen _ ?_ ?_ ?_ ?_ ?_ _ ?_
    · exact ⟨(by simp [VIdx]), (by show M.skipped ≤ 1; rw [mk]; exact hk),
        (by show M.flen = 262 * 341 - M.skipped; rw [mfl, mk]; exact hfl),
        (by intro e'; simp at e'), (by intro e'; simp at e'), (by intro e'; simp at e'),
        (fun _ => by show M.line + 1 < 240; rw [ml]; exact hlt),
        (by show phLo _ 4 ≤ M.fpos
            simp only [phLo, line0, ml, mk, mf, hf]
            split
            · rename_i h0; revert h0 hl; generalize x.line = l; bv_decide
            · revert hl hk; generalize x.skipped = k; generalize x.line = l; bv_decide),
        (by intro e'; simp only at e'; rw [sm.vbl, hv] at e'; exact absurd e' (by decide))⟩
    · show M.fpos < line0 _ + (M.line + 1) * 341
      simp only [line0, ml, mk, mf, hf]
      revert hl hk; generalize x.skipped = k; generalize x.line = l; bv_decide
    · show M.fpos < M.hitPos; rw [mf, sm.hitPos]; exact h.hit
    · show M.fpos < M.overflowPos; rw [mf, sm.overflowPos]; exact h.ovf
    · show M.suppressVbl = false; rw [sm.suppressVbl]; exact hs
    · simp only [PhR, e]; exact sm.tv
  · rename_i hlt
    simp only [ml] at hlt
    have h239 : x.line = 239 := by revert hl hlt; generalize x.line = l; bv_decide
    refine fin_gen _ ?_ ?_ ?_ ?_ ?_ _ ?_
    · exact ⟨(by simp [VIdx]), (by show M.skipped ≤ 1; rw [mk]; exact hk),
        (by show M.flen = 262 * 341 - M.skipped; rw [mfl, mk]; exact hfl),
        (by intro e'; simp at e'),
        (fun _ => by show M.line + 1 = 240; rw [ml, h239]; decide),
        (by intro e'; simp at e'), (by intro e'; simp at e'),
        (by show phLo _ 7 ≤ M.fpos
            simp only [phLo, line0, mk, mf, hf, h239]
            revert hk; generalize x.skipped = k; bv_decide),
        (by intro e'; simp only at e'; rw [sm.vbl, hv] at e'; exact absurd e' (by decide))⟩
    · show M.fpos < M.flen
      simp only [mfl, mf, hf, hfl, line0, h239]
      revert hk; generalize x.skipped = k; bv_decide
    · show M.fpos < M.hitPos; rw [mf, sm.hitPos]; exact h.hit
    · show M.fpos < M.overflowPos; rw [mf, sm.overflowPos]; exact h.ovf
    · show M.suppressVbl = false; rw [sm.suppressVbl]; exact hs
    · simp only [PhR, e]; exact sm.tv

theorem phase7 (x : NES) (h : PhaseAt x) (e : x.evIdx = 7) :
    W (handleEv x) ∧ mu (handleEv x) = 0 ∧ PhR x.evIdx (tv x) (tv (handleEv x)) := by
  have hf := h.pos
  rw [e] at hf; simp only [phPos] at hf
  have hk := h.w.skip
  have hfl := h.w.flen
  have hs := supp_false x h.w
    (by rw [hf, hfl]; revert hk; generalize x.skipped = k; bv_decide)
    (by rw [hf, hfl]; revert hk; generalize x.skipped = k; bv_decide)
  have hv : x.vbl = false := by
    cases hv : x.vbl
    · rfl
    · have := h.w.vbl hv; rw [e] at this; exact absurd this (by decide)
  have h0 : x.fpos - x.flen = 0 := by rw [hf]; simp
  unfold handleEv; rw [if_neg h.n1, if_neg h.n2]; simp only [e]
  refine fin_gen _ ?_ ?_ ?_ ?_ ?_ _ ?_
  · exact ⟨(by simp [VIdx]), (show (0 : UInt32) ≤ 1 by decide), (show (262 * 341 : UInt32) = 262 * 341 - 0 by decide), (fun _ => rfl),
      (fun _ => h.w.line240 (Or.inr (Or.inr (Or.inr e)))),
      (by intro e'; simp at e'), (by intro e'; simp at e'),
      (by show (0 : UInt32) ≤ x.fpos - x.flen; rw [h0]; decide),
      (by intro e'; simp only at e'; rw [hv] at e'; exact absurd e' (by decide))⟩
  · show x.fpos - x.flen < 342; rw [h0]; decide
  · show x.fpos - x.flen < NONE; rw [h0]; decide
  · show x.fpos - x.flen < NONE; rw [h0]; decide
  · exact hs
  · simp only [PhR]; rfl

end Smb.Hardware.Ppu
