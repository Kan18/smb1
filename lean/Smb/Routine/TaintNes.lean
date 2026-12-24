import Smb.Refine

/-!
# A concrete machine with tainted RAM cells, and its soundness

The startup frames read the controller every frame from frame 8, but only to store the pad in a few
RAM cells that nothing else reads before the title menu does. `TN` runs one representative `NES`
(`n`) together with a set of RAM cells (`taint`) whose contents may differ; the controller fields
`pad0`, `sh0`, `padBit` are free as well. `Agree t c` says the concrete state `c` is one of the
states `t` stands for: equal to `n` outside those cells and fields.

`TN` is a `Bus`, so the generic `CPU.step` runs on it. Its reads set `bad` when they could observe a
difference: a tainted cell (directly or through OAM DMA), or `$4016` unless the representative's bit 0
of `pad0` and `sh0` has been fixed to the concrete one (`ioOk`, set by a fork). `TSim m₁ m₂` (as
`Smb.Refine`'s `Sim`) says that whenever `m₂` on `t` doesn't go `bad`, `m₁` on every `c` with
`Agree t c` returns the same value and ends agreeing.

The base of the proof is that the PPU and bus functions never read the free fields:
`f (graft s x) = graft (f s) x`, where `graft s x` is `s` with `x`'s RAM and pad fields.
-/
open Smb

set_option linter.unusedSimpArgs false
namespace Smb.Routine.TaintNes
open NES


/-- `s` with `x`'s RAM and pad fields. -/
@[reducible] def graft (s x : NES) : NES := { s with ram := x.ram, pad0 := x.pad0, sh0 := x.sh0, padBit := x.padBit }

@[simp] theorem graft_prg (s x : NES) : (graft s x).prg = s.prg := rfl
@[simp] theorem graft_chr (s x : NES) : (graft s x).chr = s.chr := rfl
@[simp] theorem graft_vertical (s x : NES) : (graft s x).vertical = s.vertical := rfl
@[simp] theorem graft_pc (s x : NES) : (graft s x).pc = s.pc := rfl
@[simp] theorem graft_a (s x : NES) : (graft s x).a = s.a := rfl
@[simp] theorem graft_x (s x : NES) : (graft s x).x = s.x := rfl
@[simp] theorem graft_y (s x : NES) : (graft s x).y = s.y := rfl
@[simp] theorem graft_s (s x : NES) : (graft s x).s = s.s := rfl
@[simp] theorem graft_p (s x : NES) : (graft s x).p = s.p := rfl
@[simp] theorem graft_ram (s x : NES) : (graft s x).ram = x.ram := rfl
@[simp] theorem graft_ctrl (s x : NES) : (graft s x).ctrl = s.ctrl := rfl
@[simp] theorem graft_mask (s x : NES) : (graft s x).mask = s.mask := rfl
@[simp] theorem graft_oamaddr (s x : NES) : (graft s x).oamaddr = s.oamaddr := rfl
@[simp] theorem graft_w (s x : NES) : (graft s x).w = s.w := rfl
@[simp] theorem graft_fx (s x : NES) : (graft s x).fx = s.fx := rfl
@[simp] theorem graft_rbuf (s x : NES) : (graft s x).rbuf = s.rbuf := rfl
@[simp] theorem graft_vbl (s x : NES) : (graft s x).vbl = s.vbl := rfl
@[simp] theorem graft_spr0 (s x : NES) : (graft s x).spr0 = s.spr0 := rfl
@[simp] theorem graft_ovf (s x : NES) : (graft s x).ovf = s.ovf := rfl
@[simp] theorem graft_iolatch (s x : NES) : (graft s x).iolatch = s.iolatch := rfl
@[simp] theorem graft_v (s x : NES) : (graft s x).v = s.v := rfl
@[simp] theorem graft_t (s x : NES) : (graft s x).t = s.t := rfl
@[simp] theorem graft_ntram (s x : NES) : (graft s x).ntram = s.ntram := rfl
@[simp] theorem graft_pal (s x : NES) : (graft s x).pal = s.pal := rfl
@[simp] theorem graft_oam (s x : NES) : (graft s x).oam = s.oam := rfl
@[simp] theorem graft_fpos (s x : NES) : (graft s x).fpos = s.fpos := rfl
@[simp] theorem graft_flen (s x : NES) : (graft s x).flen = s.flen := rfl
@[simp] theorem graft_overflowPos (s x : NES) : (graft s x).overflowPos = s.overflowPos := rfl
@[simp] theorem graft_hitPos (s x : NES) : (graft s x).hitPos = s.hitPos := rfl
@[simp] theorem graft_line (s x : NES) : (graft s x).line = s.line := rfl
@[simp] theorem graft_sp0x (s x : NES) : (graft s x).sp0x = s.sp0x := rfl
@[simp] theorem graft_sp0data (s x : NES) : (graft s x).sp0data = s.sp0data := rfl
@[simp] theorem graft_nextEv (s x : NES) : (graft s x).nextEv = s.nextEv := rfl
@[simp] theorem graft_evIdx (s x : NES) : (graft s x).evIdx = s.evIdx := rfl
@[simp] theorem graft_odd (s x : NES) : (graft s x).odd = s.odd := rfl
@[simp] theorem graft_dead (s x : NES) : (graft s x).dead = s.dead := rfl
@[simp] theorem graft_nmiPending (s x : NES) : (graft s x).nmiPending = s.nmiPending := rfl
@[simp] theorem graft_frameDone (s x : NES) : (graft s x).frameDone = s.frameDone := rfl
@[simp] theorem graft_skipped (s x : NES) : (graft s x).skipped = s.skipped := rfl
@[simp] theorem graft_suppressVbl (s x : NES) : (graft s x).suppressVbl = s.suppressVbl := rfl
@[simp] theorem graft_nmiLine (s x : NES) : (graft s x).nmiLine = s.nmiLine := rfl
@[simp] theorem graft_nmiPolled (s x : NES) : (graft s x).nmiPolled = s.nmiPolled := rfl
@[simp] theorem graft_dmaPending (s x : NES) : (graft s x).dmaPending = s.dmaPending := rfl
@[simp] theorem graft_dmaPage (s x : NES) : (graft s x).dmaPage = s.dmaPage := rfl
@[simp] theorem graft_pad0 (s x : NES) : (graft s x).pad0 = x.pad0 := rfl
@[simp] theorem graft_pad1 (s x : NES) : (graft s x).pad1 = s.pad1 := rfl
@[simp] theorem graft_sh0 (s x : NES) : (graft s x).sh0 = x.sh0 := rfl
@[simp] theorem graft_sh1 (s x : NES) : (graft s x).sh1 = s.sh1 := rfl
@[simp] theorem graft_strobe (s x : NES) : (graft s x).strobe = s.strobe := rfl
@[simp] theorem graft_bus (s x : NES) : (graft s x).bus = s.bus := rfl
@[simp] theorem graft_padRead (s x : NES) : (graft s x).padRead = s.padRead := rfl
@[simp] theorem graft_padBit (s x : NES) : (graft s x).padBit = x.padBit := rfl
@[simp] theorem graft_ioLow (s x : NES) : (graft s x).ioLow = s.ioLow := rfl
@[simp] theorem graft_ioBit5 (s x : NES) : (graft s x).ioBit5 = s.ioBit5 := rfl
@[simp] theorem graft_ioHigh (s x : NES) : (graft s x).ioHigh = s.ioHigh := rfl
@[simp] theorem graft_polls (s x : NES) : (graft s x).polls = s.polls := rfl
@[simp] theorem graft_unmodelled (s x : NES) : (graft s x).unmodelled = s.unmodelled := rfl
@[simp] theorem graft_cyc (s x : NES) : (graft s x).cyc = s.cyc := rfl


@[simp] theorem line0_graft (s x : NES) : line0 (graft s x) = line0 s := rfl
@[simp] theorem phPos_graft (s x : NES) (p : UInt8) : phPos (graft s x) p = phPos s p := rfl
@[simp] theorem chrAt_graft (s x : NES) (p : UInt16) : chrAt (graft s x) p = chrAt s p := rfl
@[simp] theorem ntRead_graft (s x : NES) (p : UInt16) : ntRead (graft s x) p = ntRead s p := rfl
@[simp] theorem ntIndex_graft (s x : NES) (p : UInt16) : ntIndex (graft s x) p = ntIndex s p := rfl
@[simp] theorem prgAt_graft (s x : NES) (p : UInt16) : prgAt (graft s x) p = prgAt s p := rfl
@[simp] theorem vramInc_graft (s x : NES) : vramInc (graft s x) = vramInc s := rfl
@[simp] theorem rendering_graft (s x : NES) : rendering (graft s x) = rendering s := rfl
@[simp] theorem ppuMemRead_graft (s x : NES) (p : UInt16) : ppuMemRead (graft s x) p = ppuMemRead s p := rfl
@[simp] theorem bgOpaque_graft (s x : NES) (v : UInt16) (px : UInt32) : bgOpaque (graft s x) v px = bgOpaque s v px := rfl

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]
theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by simp [h]

syntax "gsimp" : tactic
macro_rules | `(tactic| gsimp) => `(tactic| dsimp only [graft_prg, graft_chr, graft_vertical, graft_pc, graft_a, graft_x, graft_y, graft_s, graft_p, graft_ram, graft_ctrl, graft_mask, graft_oamaddr, graft_w, graft_fx, graft_rbuf, graft_vbl, graft_spr0, graft_ovf, graft_iolatch, graft_v, graft_t, graft_ntram, graft_pal, graft_oam, graft_fpos, graft_flen, graft_overflowPos, graft_hitPos, graft_line, graft_sp0x, graft_sp0data, graft_nextEv, graft_evIdx, graft_odd, graft_dead, graft_nmiPending, graft_frameDone, graft_skipped, graft_suppressVbl, graft_nmiLine, graft_nmiPolled, graft_dmaPending, graft_dmaPage, graft_pad0, graft_pad1, graft_sh0, graft_sh1, graft_strobe, graft_bus, graft_padRead, graft_padBit, graft_ioLow, graft_ioBit5, graft_ioHigh, graft_polls, graft_unmodelled, graft_cyc, line0_graft, phPos_graft, chrAt_graft, ntRead_graft, ntIndex_graft, prgAt_graft, vramInc_graft, rendering_graft, ppuMemRead_graft, bgOpaque_graft])

syntax "gtac" : tactic
macro_rules | `(tactic| gtac) => `(tactic| (gsimp; repeat' (first | (split <;> (rename_i h; (try simp only [h, ↓reduceIte, Bool.false_eq_true, ite_true, ite_false]))) | (rw [← sched_graft]) | (rw [← handleEv_graft]) | (rw [← ppuEvents_graft]) | (rw [← advancePpu_graft]) | rfl)))

theorem sched_go_graft (n : Nat) (s x : NES) : sched.go n (graft s x) = graft (sched.go n s) x := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases h1 : s.evIdx ≥ 8
    · simp only [sched.go, h1, ↓reduceIte]
    by_cases h2 : (s.phPos s.evIdx != NONE) = true
    · have h2' : ((graft s x).phPos s.evIdx != NONE) = true := h2
      simp only [sched.go, h1, h2, h2', ↓reduceIte]; rfl
    · have h2' : ¬ ((graft s x).phPos s.evIdx != NONE) = true := h2
      simp only [sched.go, h1, h2, h2', ↓reduceIte]
      exact ih { s with evIdx := s.evIdx + 1 }

theorem sched_graft (s x : NES) : sched (graft s x) = graft (sched s) x := by
  simp only [sched]; rw [sched_go_graft]

theorem fetchSprite0_graft (s x : NES) : fetchSprite0 (graft s x) = graft (fetchSprite0 s) x := by
  unfold fetchSprite0; gtac

set_option simprocs false in
theorem lineHit_graft (s x : NES) (f : UInt32) : lineHit (graft s x) f = lineHit s f := by
  unfold lineHit; (try simp only [bgOpaque_graft, line0_graft, graft_prg, graft_chr, graft_vertical, graft_pc, graft_a, graft_x, graft_y, graft_s, graft_p, graft_ram, graft_ctrl, graft_mask, graft_oamaddr, graft_w, graft_fx, graft_rbuf, graft_vbl, graft_spr0, graft_ovf, graft_iolatch, graft_v, graft_t, graft_ntram, graft_pal, graft_oam, graft_fpos, graft_flen, graft_overflowPos, graft_hitPos, graft_line, graft_sp0x, graft_sp0data, graft_nextEv, graft_evIdx, graft_odd, graft_dead, graft_nmiPending, graft_frameDone, graft_skipped, graft_suppressVbl, graft_nmiLine, graft_nmiPolled, graft_dmaPending, graft_dmaPage, graft_pad0, graft_pad1, graft_sh0, graft_sh1, graft_strobe, graft_bus, graft_padRead, graft_padBit, graft_ioLow, graft_ioBit5, graft_ioHigh, graft_polls, graft_unmodelled, graft_cyc]); rfl

set_option simprocs false in
theorem spriteOverflow_go_graft (s x : NES) (n i m c : Nat) (d : UInt32) :
    spriteOverflow.go (graft s x) n i m c d = spriteOverflow.go s n i m c d := by
  induction n generalizing i m c d with
  | zero => rfl
  | succ n ih => unfold spriteOverflow.go; simp only [ih, line0_graft, graft_prg, graft_chr, graft_vertical, graft_pc, graft_a, graft_x, graft_y, graft_s, graft_p, graft_ram, graft_ctrl, graft_mask, graft_oamaddr, graft_w, graft_fx, graft_rbuf, graft_vbl, graft_spr0, graft_ovf, graft_iolatch, graft_v, graft_t, graft_ntram, graft_pal, graft_oam, graft_fpos, graft_flen, graft_overflowPos, graft_hitPos, graft_line, graft_sp0x, graft_sp0data, graft_nextEv, graft_evIdx, graft_odd, graft_dead, graft_nmiPending, graft_frameDone, graft_skipped, graft_suppressVbl, graft_nmiLine, graft_nmiPolled, graft_dmaPending, graft_dmaPage, graft_pad0, graft_pad1, graft_sh0, graft_sh1, graft_strobe, graft_bus, graft_padRead, graft_padBit, graft_ioLow, graft_ioBit5, graft_ioHigh, graft_polls, graft_unmodelled, graft_cyc]

theorem spriteOverflow_graft (s x : NES) : spriteOverflow (graft s x) = spriteOverflow s := by
  unfold spriteOverflow; simp only [spriteOverflow_go_graft, graft_prg, graft_chr, graft_vertical, graft_pc, graft_a, graft_x, graft_y, graft_s, graft_p, graft_ram, graft_ctrl, graft_mask, graft_oamaddr, graft_w, graft_fx, graft_rbuf, graft_vbl, graft_spr0, graft_ovf, graft_iolatch, graft_v, graft_t, graft_ntram, graft_pal, graft_oam, graft_fpos, graft_flen, graft_overflowPos, graft_hitPos, graft_line, graft_sp0x, graft_sp0data, graft_nextEv, graft_evIdx, graft_odd, graft_dead, graft_nmiPending, graft_frameDone, graft_skipped, graft_suppressVbl, graft_nmiLine, graft_nmiPolled, graft_dmaPending, graft_dmaPage, graft_pad0, graft_pad1, graft_sh0, graft_sh1, graft_strobe, graft_bus, graft_padRead, graft_padBit, graft_ioLow, graft_ioBit5, graft_ioHigh, graft_polls, graft_unmodelled, graft_cyc]

/-- `handleEv`'s line-end arm, before the line count. -/
def a6pre (s : NES) : NES :=
  if s.mask &&& 0x18 != 0 then
    let s := fetchSprite0 { s with v := incY s.v }
    { s with oamaddr := 0, v := (s.v &&& 0xFBE0) ||| (s.t &&& 0x041F) }
  else { s with sp0x := 0x100 }

def a6 (s : NES) : NES :=
  let s := a6pre s
  let s := { s with line := s.line + 1 }
  if s.line < (240 : UInt32) then sched { s with evIdx := 4 } else sched { s with evIdx := 7 }

theorem a6pre_graft (s x : NES) : a6pre (graft s x) = graft (a6pre s) x := by
  unfold a6pre
  by_cases h : (s.mask &&& 0x18 != 0) = true
  · have h' : ((graft s x).mask &&& 0x18 != 0) = true := h
    rw [ite_t h, ite_t h', show ({ graft s x with v := incY (graft s x).v } : NES) = graft { s with v := incY s.v } x
      from rfl, fetchSprite0_graft]
  · have h' : ¬ ((graft s x).mask &&& 0x18 != 0) = true := h
    rw [ite_f h, ite_f h']

theorem a6_graft (s x : NES) : a6 (graft s x) = graft (a6 s) x := by
  unfold a6
  rw [a6pre_graft]
  by_cases h : (a6pre s).line + 1 < (240 : UInt32)
  · have h' : ({ graft (a6pre s) x with line := (graft (a6pre s) x).line + 1 } : NES).line < 240 := h
    rw [ite_t h', ite_t h]; rw [← sched_graft]
  · have h' : ¬ ({ graft (a6pre s) x with line := (graft (a6pre s) x).line + 1 } : NES).line < 240 := h
    rw [ite_f h', ite_f h]; rw [← sched_graft]

theorem handleEv_graft (s x : NES) : handleEv (graft s x) = graft (handleEv s) x := by
  unfold handleEv
  rw [lineHit_graft, spriteOverflow_graft]
  simp only [graft_hitPos, graft_nextEv, graft_overflowPos, graft_evIdx]
  split
  · rw [← sched_graft]
  split
  · rw [← sched_graft]
  split
  · rw [← sched_graft]
  · rw [← sched_graft]
  · rw [← sched_graft]
  · rw [← sched_graft]
  · rw [← sched_graft]
  · exact a6_graft s x
  · rw [← sched_graft]
  · rfl

theorem ppuEvents_go_graft (n : Nat) (s x : NES) : ppuEvents.go n (graft s x) = graft (ppuEvents.go n s) x := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases h : s.fpos ≥ s.nextEv
    · have h' : (graft s x).fpos ≥ (graft s x).nextEv := h
      simp only [ppuEvents.go, h, h', ↓reduceIte]; rw [handleEv_graft, ih]
    · have h' : ¬ (graft s x).fpos ≥ (graft s x).nextEv := h
      simp only [ppuEvents.go, h, h', ↓reduceIte]

theorem ppuEvents_graft (s x : NES) : ppuEvents (graft s x) = graft (ppuEvents s) x := ppuEvents_go_graft 64 s x

theorem advancePpu_graft (s x : NES) (d : UInt32) : advancePpu (graft s x) d = graft (advancePpu s d) x := by
  unfold advancePpu
  by_cases h : s.fpos + d ≥ s.nextEv
  · rw [ite_t (show ({ graft s x with fpos := (graft s x).fpos + d } : NES).fpos ≥ _ from h), ite_t h]
    exact ppuEvents_graft { s with fpos := s.fpos + d } x
  · rw [ite_f (show ¬ ({ graft s x with fpos := (graft s x).fpos + d } : NES).fpos ≥ _ from h), ite_f h]

/-- The controller latch a cycle start may perform on the free fields. -/
def latchX (s x : NES) : NES := if (s.cyc + 1) &&& 1 == 0 && s.strobe then { x with sh0 := x.pad0 } else x

theorem beginCycle_graft (s x : NES) : beginCycle (graft s x) = graft (beginCycle s) (latchX s x) := by
  unfold beginCycle latchX; dsimp only
  by_cases h : ((s.cyc + 1) &&& 1 == 0 && s.strobe) = true
  · have h' : ((graft s x).cyc + 1 &&& 1 == 0 && (graft s x).strobe) = true := h
    simp only [h, h', ↓reduceIte]; rw [← advancePpu_graft]
  · have h' : ¬ ((graft s x).cyc + 1 &&& 1 == 0 && (graft s x).strobe) = true := h
    simp only [h, h', ↓reduceIte, Bool.false_eq_true]; rw [← advancePpu_graft]

theorem endCycle_graft (s x : NES) : endCycle (graft s x) = graft (endCycle s) x := by
  unfold endCycle; rw [advancePpu_graft]; dsimp only; rw [← advancePpu_graft]

theorem tickS_graft (s x : NES) : tickS (graft s x) = graft (tickS s) (latchX s x) := by
  unfold tickS; rw [beginCycle_graft, endCycle_graft]

theorem ioDecay_graft (s x : NES) : ioDecay (graft s x) = graft (ioDecay s) x := rfl

theorem ppuRegRead_graft (s x : NES) (a : UInt16) :
    ppuRegRead (graft s x) a = ((ppuRegRead s a).1, graft (ppuRegRead s a).2 x) := by
  unfold ppuRegRead; rw [ioDecay_graft]
  dsimp only [graft_prg, graft_chr, graft_vertical, graft_pc, graft_a, graft_x, graft_y, graft_s, graft_p, graft_ram, graft_ctrl, graft_mask, graft_oamaddr, graft_w, graft_fx, graft_rbuf, graft_vbl, graft_spr0, graft_ovf, graft_iolatch, graft_v, graft_t, graft_ntram, graft_pal, graft_oam, graft_fpos, graft_flen, graft_overflowPos, graft_hitPos, graft_line, graft_sp0x, graft_sp0data, graft_nextEv, graft_evIdx, graft_odd, graft_dead, graft_nmiPending, graft_frameDone, graft_skipped, graft_suppressVbl, graft_nmiLine, graft_nmiPolled, graft_dmaPending, graft_dmaPage, graft_pad0, graft_pad1, graft_sh0, graft_sh1, graft_strobe, graft_bus, graft_padRead, graft_padBit, graft_ioLow, graft_ioBit5, graft_ioHigh, graft_polls, graft_unmodelled, graft_cyc, line0_graft, phPos_graft, chrAt_graft, ntRead_graft, ntIndex_graft, prgAt_graft, vramInc_graft, rendering_graft, ppuMemRead_graft, bgOpaque_graft]
  split <;> rfl

theorem ppuMemWrite_graft (s x : NES) (a : UInt16) (b : UInt8) :
    ppuMemWrite (graft s x) a b = graft (ppuMemWrite s a b) x := by
  unfold ppuMemWrite setNt setPal
  dsimp only [graft_prg, graft_chr, graft_vertical, graft_pc, graft_a, graft_x, graft_y, graft_s, graft_p, graft_ram, graft_ctrl, graft_mask, graft_oamaddr, graft_w, graft_fx, graft_rbuf, graft_vbl, graft_spr0, graft_ovf, graft_iolatch, graft_v, graft_t, graft_ntram, graft_pal, graft_oam, graft_fpos, graft_flen, graft_overflowPos, graft_hitPos, graft_line, graft_sp0x, graft_sp0data, graft_nextEv, graft_evIdx, graft_odd, graft_dead, graft_nmiPending, graft_frameDone, graft_skipped, graft_suppressVbl, graft_nmiLine, graft_nmiPolled, graft_dmaPending, graft_dmaPage, graft_pad0, graft_pad1, graft_sh0, graft_sh1, graft_strobe, graft_bus, graft_padRead, graft_padBit, graft_ioLow, graft_ioBit5, graft_ioHigh, graft_polls, graft_unmodelled, graft_cyc, line0_graft, phPos_graft, chrAt_graft, ntRead_graft, ntIndex_graft, prgAt_graft, vramInc_graft, rendering_graft, ppuMemRead_graft, bgOpaque_graft]
  split
  · rfl
  split <;> rfl

theorem setOam_graft (s x : NES) (i : Nat) (b : UInt8) : setOam (graft s x) i b = graft (setOam s i b) x := rfl

/-- `ppuRegWrite`'s register cases, after the guard and the flags. -/
def prwTail (s : NES) (a : UInt16) (b : UInt8) (earlyEnable : Bool) (start : UInt32) : NES :=
  let reg : UInt16 := a &&& 7
  if reg == 0 then
    let nt : UInt16 := (b &&& 3).toUInt16
    let t : UInt16 := (s.t &&& (0xF3FF : UInt16)) ||| (nt <<< (10 : UInt16))
    { s with ctrl := b, t }
  else if reg == 1 then
    let s := { s with mask := b }
    let s := if earlyEnable then { s with overflowPos := spriteOverflow s } else s
    if s.evIdx == 5 || s.evIdx == 6 then
      let firstX := if s.fpos ≥ start then s.fpos - start else 0
      let hit := if s.hitPos != NONE && s.hitPos ≤ s.fpos + 3 then s.hitPos else lineHit s firstX
      sched { s with hitPos := hit, evIdx := 5 }
    else s
  else if reg == 3 then { s with oamaddr := b }
  else if reg == 4 then
    let i := s.oamaddr
    { s.setOam i.toNat (if i &&& 3 == 2 then b &&& 0xE3 else b) with oamaddr := i + 1 }
  else if reg == 5 then
    if !s.w then
      let hi : UInt16 := (b >>> 3).toUInt16
      { s with t := (s.t &&& (0xFFE0 : UInt16)) ||| hi, fx := b &&& 7, w := true }
    else
      let fy : UInt16 := (b &&& 7).toUInt16
      let cy : UInt16 := (b &&& 0xF8).toUInt16
      { s with t := (s.t &&& (0x8C1F : UInt16)) ||| (fy <<< (12 : UInt16)) ||| (cy <<< (2 : UInt16)), w := false }
  else if reg == 6 then
    if !s.w then
      let hi : UInt16 := (b &&& 0x3F).toUInt16
      { s with t := (s.t &&& (0x00FF : UInt16)) ||| (hi <<< (8 : UInt16)), w := true }
    else
      let t : UInt16 := (s.t &&& (0xFF00 : UInt16)) ||| b.toUInt16
      { s with t, v := t, w := false }
  else if reg == 7 then
    let v := s.v
    let inc := vramInc s
    { ppuMemWrite s v b with v := (v + inc) &&& 0x7FFF }
  else s

/-- The flags `ppuRegWrite` computes before writing: `(earlyEnable, unsupported)`. -/
def prwFlags (s : NES) (a : UInt16) (b : UInt8) : Bool × Bool :=
  let reg := a &&& 7
  let oldRender := s.mask &&& 0x18 != 0
  let newRender := b &&& 0x18 != 0
  let start := line0 s + s.line * 341
  let earlyEnable := !oldRender && newRender && s.line < 240 && s.fpos ≥ start &&
    s.fpos - start ≤ 60 && s.sp0x == 0x100 && s.oamaddr == 0
  let oy := (s.oam.get! 0).toUInt32
  let h : UInt32 := if s.ctrl &&& 0x20 != 0 then 16 else 8
  let lateEnable := !oldRender && newRender && s.sp0x == 0x100 && s.oamaddr == 0 && s.fpos ≥ line0 s &&
    (s.line ≥ 240 || (!(s.line ≥ oy && s.line - oy < h) &&
      !(s.fpos ≥ start + 251 && s.fpos ≤ start + 257) && spriteOverflow { s with mask := b } == NONE))
  let unsupported :=
    (s.dead == 0 && s.fpos ≥ 21 * 341 + 257 && reg == 1 && oldRender != newRender && !earlyEnable && !lateEnable) ||
    (rendering s && (reg == 3 || reg == 4 || reg == 7 ||
    (reg == 0 && (s.ctrl ^^^ b) &&& 0x38 != 0) ||
    (!s.spr0 && s.fpos ≥ line0 s &&
      ((reg == 5 && !s.w && b &&& 7 != s.fx) ||
       (reg == 6 && s.w && ((s.t &&& 0xFF00) ||| b.toUInt16) != s.v)))))
  (earlyEnable, unsupported)

def prwBase (s : NES) (b : UInt8) : NES := { s with iolatch := b, ioLow := s.cyc, ioBit5 := s.cyc, ioHigh := s.cyc }

def prw (s : NES) (a : UInt16) (b : UInt8) : NES :=
  if (prwBase s b).dead != 0 && (a &&& 7 == 0 || a &&& 7 == 1 || a &&& 7 == 5 || a &&& 7 == 6) then prwBase s b else
  prwTail { prwBase s b with unmodelled := (prwBase s b).unmodelled || (prwFlags (prwBase s b) a b).2, iolatch := b }
    a b (prwFlags (prwBase s b) a b).1 (line0 (prwBase s b) + (prwBase s b).line * 341)

theorem prwBase_graft (s x : NES) (b : UInt8) : prwBase (graft s x) b = graft (prwBase s b) x := rfl

theorem ppuRegWrite_eq (s : NES) (a : UInt16) (b : UInt8) : ppuRegWrite s a b = prw s a b := rfl

theorem prwFlags_graft (s x : NES) (a : UInt16) (b : UInt8) : prwFlags (graft s x) a b = prwFlags s a b := by
  unfold prwFlags
  rw [show ({ graft s x with mask := b } : NES) = graft { s with mask := b } x from rfl, spriteOverflow_graft]
  rfl

theorem prwTail_graft (s x : NES) (a : UInt16) (b : UInt8) (e : Bool) (st : UInt32) :
    prwTail (graft s x) a b e st = graft (prwTail s a b e st) x := by
  unfold prwTail
  dsimp only
  by_cases h0 : (a &&& 7 == 0) = true
  · simp only [h0, ↓reduceIte]
  by_cases h1 : (a &&& 7 == 1) = true
  · simp only [h0, h1, ↓reduceIte, Bool.false_eq_true]
    have hs : ∀ y : NES, (if e then ({ { y with mask := b } with overflowPos := spriteOverflow { y with mask := b } } : NES)
        else { y with mask := b }) = (if e then ({ { y with mask := b } with overflowPos := spriteOverflow { y with mask := b } } : NES)
        else { y with mask := b }) := fun _ => rfl
    have hm : (if e then ({ { graft s x with mask := b } with overflowPos := spriteOverflow { graft s x with mask := b } } : NES)
        else { graft s x with mask := b }) = graft (if e then ({ { s with mask := b } with overflowPos := spriteOverflow { s with mask := b } } : NES)
        else { s with mask := b }) x := by
      rw [show ({ graft s x with mask := b } : NES) = graft { s with mask := b } x from rfl, spriteOverflow_graft]
      split <;> rfl
    rw [hm]
    generalize (if e then ({ { s with mask := b } with overflowPos := spriteOverflow { s with mask := b } } : NES)
        else { s with mask := b }) = y
    by_cases h5 : (y.evIdx == 5 || y.evIdx == 6) = true
    · have h5' : ((graft y x).evIdx == 5 || (graft y x).evIdx == 6) = true := h5
      simp only [h5, h5', ↓reduceIte]
      rw [lineHit_graft, ← sched_graft]
    · have h5' : ¬ ((graft y x).evIdx == 5 || (graft y x).evIdx == 6) = true := h5
      simp only [h5, h5', ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : (a &&& 7 == 3) = true
  · simp only [h0, h1, h3, ↓reduceIte, Bool.false_eq_true]
  by_cases h4 : (a &&& 7 == 4) = true
  · simp only [h0, h1, h3, h4, ↓reduceIte, Bool.false_eq_true]; rw [setOam_graft]
  by_cases h5 : (a &&& 7 == 5) = true
  · simp only [h0, h1, h3, h4, h5, ↓reduceIte, Bool.false_eq_true]
    by_cases hw : s.w = true
    · have hw' : (graft s x).w = true := hw
      simp only [hw, hw', Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    · have hw' : ¬ (graft s x).w = true := hw
      simp only [hw, hw', Bool.not_false, ↓reduceIte, Bool.false_eq_true, Bool.not_eq_true]
  by_cases h6 : (a &&& 7 == 6) = true
  · simp only [h0, h1, h3, h4, h5, h6, ↓reduceIte, Bool.false_eq_true]
    by_cases hw : s.w = true
    · have hw' : (graft s x).w = true := hw
      simp only [hw, hw', Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    · have hw' : ¬ (graft s x).w = true := hw
      simp only [hw, hw', Bool.not_false, ↓reduceIte, Bool.false_eq_true, Bool.not_eq_true]
  by_cases h7 : (a &&& 7 == 7) = true
  · simp only [h0, h1, h3, h4, h5, h6, h7, ↓reduceIte, Bool.false_eq_true]
    rw [ppuMemWrite_graft]; rfl
  · simp only [h0, h1, h3, h4, h5, h6, h7, ↓reduceIte, Bool.false_eq_true]

theorem ppuRegWrite_graft (s x : NES) (a : UInt16) (b : UInt8) :
    ppuRegWrite (graft s x) a b = graft (ppuRegWrite s a b) x := by
  rw [ppuRegWrite_eq, ppuRegWrite_eq]
  unfold prw
  rw [prwBase_graft, prwFlags_graft]
  by_cases hg : ((prwBase s b).dead != 0 && (a &&& 7 == 0 || a &&& 7 == 1 || a &&& 7 == 5 || a &&& 7 == 6)) = true
  · have hg' : ((graft (prwBase s b) x).dead != 0 && (a &&& 7 == 0 || a &&& 7 == 1 || a &&& 7 == 5 || a &&& 7 == 6)) = true := hg
    rw [ite_t hg', ite_t hg]
  · have hg' : ¬ ((graft (prwBase s b) x).dead != 0 && (a &&& 7 == 0 || a &&& 7 == 1 || a &&& 7 == 5 || a &&& 7 == 6)) = true := hg
    rw [ite_f hg', ite_f hg, ← prwTail_graft]; rfl

/-! ## Bus cycles -/

theorem graft_self (s : NES) : graft s s = s := rfl

theorem latchX_ram (s x : NES) : (latchX s x).ram = x.ram := by unfold latchX; split <;> rfl
theorem latchX_pad0 (s x : NES) : (latchX s x).pad0 = x.pad0 := by unfold latchX; split <;> rfl

theorem beginCycle_free (s : NES) : beginCycle s = graft (beginCycle s) (latchX s s) := by
  have := beginCycle_graft s s; rwa [graft_self] at this

def padReadOf (a : UInt16) : UInt8 := if a == 0x4016 then 1 else if a == 0x4017 then 2 else 0

def rcMid (s : NES) (a : UInt16) : UInt8 × NES :=
    if a < 0x2000 then (s.ram.get! (a &&& 0x7FF).toNat, s)
    else if a < 0x4000 then ppuRegRead s a
    else if a == 0x4016 || a == 0x4017 then
      let port : UInt8 := if a == 0x4016 then 1 else 2
      let pad := if port == 1 then s.pad0 else s.pad1
      let sh := if port == 1 then s.sh0 else s.sh1
      let bit := if s.strobe then pad &&& 1 else if s.padRead == port then s.padBit else sh &&& 1
      let shift := !s.strobe && s.padRead != port
      (s.bus &&& 0xE0 ||| bit, { s with
        padBit := bit, sh0 := if shift && port == 1 then (sh >>> 1) ||| 0x80 else s.sh0,
        sh1 := if shift && port == 2 then (sh >>> 1) ||| 0x80 else s.sh1 })
    else if a ≥ 0x8000 then (s.prgAt a, s)
    else (s.bus, { s with unmodelled := s.unmodelled || a == 0x4015 })

def rcEnd (r : UInt8) (s : NES) (a : UInt16) : UInt8 × NES :=
  let s := endCycle { s with bus := r, padRead := padReadOf a }
  if a ≥ 0x2000 && a < 0x4000 && a &&& 7 == 2 then
    let r := (r &&& 0x9F) ||| (if s.spr0 then 0x40 else 0) ||| (if s.ovf then 0x20 else 0)
    (r, { s with bus := r, iolatch := r })
  else (r, s)

theorem readCycle_eq (s : NES) (a : UInt16) :
    readCycle s a = rcEnd (rcMid (beginCycle s) a).1 (rcMid (beginCycle s) a).2 a := rfl

theorem rcEnd_graft (r : UInt8) (s x : NES) (a : UInt16) :
    rcEnd r (graft s x) a = ((rcEnd r s a).1, graft (rcEnd r s a).2 x) := by
  unfold rcEnd
  rw [show ({ graft s x with bus := r, padRead := padReadOf a } : NES) = graft { s with bus := r, padRead := padReadOf a } x
    from rfl, endCycle_graft]
  split <;> rfl

/-- What a read cycle's middle does to the free fields: RAM and `pad0` stay, `sh0` stays unless `$4016` is read. -/
structure FreeStep (x x' : NES) (a : UInt16) : Prop where
  ram : x'.ram = x.ram
  pad0 : x'.pad0 = x.pad0
  sh0 : a ≠ 0x4016 → x'.sh0 = x.sh0

theorem rcMid_graft (s x : NES) (a : UInt16)
    (hram : a < 0x2000 → x.ram.get! (a &&& 0x7FF).toNat = s.ram.get! (a &&& 0x7FF).toNat)
    (h16 : a = 0x4016 → s.padRead ≠ 1 ∧ x.pad0 &&& 1 = s.pad0 &&& 1 ∧ x.sh0 &&& 1 = s.sh0 &&& 1)
    (h17 : a = 0x4017 → s.padRead ≠ 2) :
    ∃ x', FreeStep x x' a ∧ rcMid (graft s x) a = ((rcMid s a).1, graft (rcMid s a).2 x') := by
  unfold rcMid
  by_cases h1 : a < 0x2000
  · refine ⟨x, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
    simp only [h1, ↓reduceIte, graft_ram]; rw [hram h1]
  by_cases h2 : a < 0x4000
  · refine ⟨x, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
    simp only [h1, h2, ↓reduceIte]; rw [ppuRegRead_graft]
  by_cases h3 : (a == 0x4016 || a == 0x4017) = true
  · simp only [h1, h2, h3, ↓reduceIte]
    by_cases h4 : a = 0x4016
    · subst h4
      obtain ⟨hp, hb0, hb1⟩ := h16 rfl
      let x' : NES := { x with padBit := (if s.strobe then x.pad0 &&& 1 else x.sh0 &&& 1), sh0 := (if !s.strobe then (x.sh0 >>> 1) ||| 0x80 else x.sh0) }
      refine ⟨x', ⟨rfl, rfl, fun h => absurd rfl h⟩, ?_⟩
      have hp' : (s.padRead == 1) = false := by simpa using hp
      cases hs : s.strobe <;> simp [hs, hp', hb0, hb1, x', hp]
    · have h5 : a = 0x4017 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at h3; exact h3.resolve_left h4
      subst h5
      have hp' : (s.padRead == 2) = false := by simpa using h17 rfl
      let x' : NES := { x with padBit := (if s.strobe then s.pad1 &&& 1 else s.sh1 &&& 1) }
      refine ⟨x', ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
      cases hs : s.strobe <;> simp [hs, hp', x']
  · refine ⟨x, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
    simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
    split <;> rfl

/-- The free fields the pad read uses, bit 0 only. -/
def Bits (x s : NES) : Prop := x.pad0 &&& 1 = s.pad0 &&& 1 ∧ x.sh0 &&& 1 = s.sh0 &&& 1

theorem latchX_bits {s x : NES} (h : Bits x s) : Bits (latchX s x) (latchX s s) := by
  unfold latchX; split
  · exact ⟨h.1, h.1⟩
  · exact h

theorem beginCycle_ram (s : NES) : (beginCycle s).ram = s.ram := by
  rw [beginCycle_free]; exact latchX_ram s s
theorem beginCycle_pad0 (s : NES) : (beginCycle s).pad0 = s.pad0 := by
  rw [beginCycle_free]; exact latchX_pad0 s s
theorem beginCycle_sh0 (s : NES) : (beginCycle s).sh0 = (latchX s s).sh0 := by
  rw [beginCycle_free]

/-- Cell agreement at a RAM address. -/
def CellEq (x s : NES) (a : UInt16) : Prop := a < 0x2000 → x.ram.get! (a &&& 0x7FF).toNat = s.ram.get! (a &&& 0x7FF).toNat

theorem readCycle_graft (s x : NES) (a : UInt16) (hram : CellEq x s a)
    (h16 : a = 0x4016 → (beginCycle s).padRead ≠ 1 ∧ Bits x s)
    (h17 : a = 0x4017 → (beginCycle s).padRead ≠ 2) :
    ∃ x', x'.ram = x.ram ∧ x'.pad0 = x.pad0 ∧ (a ≠ 0x4016 → x'.sh0 = (latchX s x).sh0) ∧
      readCycle (graft s x) a = ((readCycle s a).1, graft (readCycle s a).2 x') := by
  rw [readCycle_eq, readCycle_eq, beginCycle_graft]
  have hb := beginCycle_free s
  obtain ⟨x', hfs, hm⟩ := rcMid_graft (beginCycle s) (latchX s x) a
    (fun h => by rw [latchX_ram, beginCycle_ram]; exact hram h)
    (fun h => by
      obtain ⟨hp, hbits⟩ := h16 h
      have := latchX_bits hbits
      refine ⟨hp, ?_, ?_⟩
      · rw [latchX_pad0, beginCycle_pad0]; exact hbits.1
      · rw [beginCycle_sh0]; exact this.2)
    h17
  rw [hm, rcEnd_graft]
  exact ⟨x', by rw [hfs.ram, latchX_ram], by rw [hfs.pad0, latchX_pad0], fun h => hfs.sh0 h, rfl⟩

/-- The rep's own free fields after a read (the lemma at `x := s`). -/
theorem readCycle_free (s : NES) (a : UInt16) (h16 : a = 0x4016 → (beginCycle s).padRead ≠ 1)
    (h17 : a = 0x4017 → (beginCycle s).padRead ≠ 2) :
    (readCycle s a).2.ram = s.ram ∧ (readCycle s a).2.pad0 = s.pad0 ∧
      (a ≠ 0x4016 → (readCycle s a).2.sh0 = (latchX s s).sh0) := by
  obtain ⟨x', h1, h2, h3, h4⟩ := readCycle_graft s s a (fun _ => rfl)
    (fun h => ⟨h16 h, rfl, rfl⟩) h17
  rw [graft_self] at h4
  have e : (readCycle s a).2 = graft (readCycle s a).2 x' := congrArg Prod.snd h4
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; exact h1
  · rw [e]; exact h2
  · intro h; rw [e]; exact h3 h

theorem readCycle_bits {s x : NES} {a : UInt16} (hb : Bits x s) (h16 : a ≠ 0x4016)
    (h17 : a = 0x4017 → (beginCycle s).padRead ≠ 2) {x' : NES} (hp : x'.pad0 = x.pad0)
    (hs : x'.sh0 = (latchX s x).sh0) : Bits x' (readCycle s a).2 := by
  obtain ⟨_, h2, h3⟩ := readCycle_free s a (fun h => absurd h h16) h17
  have := latchX_bits hb
  refine ⟨?_, ?_⟩
  · rw [hp, h2]; exact hb.1
  · rw [hs, h3 h16]; exact this.2

theorem endCycle_free (s : NES) : endCycle s = graft (endCycle s) s := by
  have := endCycle_graft s s; rwa [graft_self] at this
theorem ppuRegWrite_free (s : NES) (a : UInt16) (b : UInt8) : ppuRegWrite s a b = graft (ppuRegWrite s a b) s := by
  have := ppuRegWrite_graft s s a b; rwa [graft_self] at this

/-- The addresses one OAM DMA reads, checked on the representative run. -/
def dmaGoOk (ok : UInt16 → Bool) : Nat → UInt16 → NES → Bool
  | 0, _, _ => true
  | n + 1, i, s =>
    let a := (s.dmaPage.toUInt16 <<< 8) ||| i
    let r := readCycle s a
    ok a && dmaGoOk ok n (i + 1) (endCycle { ppuRegWrite (beginCycle r.2) 0x2004 r.1 with bus := r.1, padRead := 0 })

theorem upd_bus_graft (P L : NES) (v : UInt8) :
    ({ graft P L with bus := v, padRead := 0 } : NES) = graft { P with bus := v, padRead := 0 } L := rfl

def dmaStep (s : NES) (i : UInt16) : NES :=
  let r := readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)
  endCycle { ppuRegWrite (beginCycle r.2) 0x2004 r.1 with bus := r.1, padRead := 0 }

theorem go_succ (n : Nat) (i : UInt16) (s : NES) : oamDma.go (n + 1) i s = oamDma.go n (i + 1) (dmaStep s i) := rfl

theorem dmaGoOk_succ (ok : UInt16 → Bool) (n : Nat) (i : UInt16) (s : NES) :
    dmaGoOk ok (n + 1) i s = (ok ((s.dmaPage.toUInt16 <<< 8) ||| i) && dmaGoOk ok n (i + 1) (dmaStep s i)) := rfl

theorem endCycle_ram (y : NES) : (endCycle y).ram = y.ram := by rw [endCycle_free]
theorem endCycle_pad0 (y : NES) : (endCycle y).pad0 = y.pad0 := by rw [endCycle_free]
theorem endCycle_sh0 (y : NES) : (endCycle y).sh0 = y.sh0 := by rw [endCycle_free]
theorem ppuRegWrite_ram (y : NES) (a : UInt16) (b : UInt8) : (ppuRegWrite y a b).ram = y.ram := by rw [ppuRegWrite_free]
theorem ppuRegWrite_pad0 (y : NES) (a : UInt16) (b : UInt8) : (ppuRegWrite y a b).pad0 = y.pad0 := by rw [ppuRegWrite_free]
theorem ppuRegWrite_sh0 (y : NES) (a : UInt16) (b : UInt8) : (ppuRegWrite y a b).sh0 = y.sh0 := by rw [ppuRegWrite_free]

set_option maxHeartbeats 50000 in
theorem dmaStep_graft (s x : NES) (i : UInt16) (hc : CellEq x s ((s.dmaPage.toUInt16 <<< 8) ||| i))
    (h16 : ((s.dmaPage.toUInt16 <<< 8) ||| i) ≠ 0x4016) (h17 : ((s.dmaPage.toUInt16 <<< 8) ||| i) ≠ 0x4017)
    :
    ∃ x', x'.ram = x.ram ∧ (Bits x s → Bits x' (dmaStep s i)) ∧ (dmaStep s i).ram = s.ram ∧ dmaStep (graft s x) i = graft (dmaStep s i) x' := by
  obtain ⟨x1, hr1, hp1, hs1, hrc⟩ := readCycle_graft s x _ hc (fun h => absurd h h16) (fun h => absurd h h17)
  have hb1 := fun hb : Bits x s => readCycle_bits hb h16 (fun h => absurd h h17) hp1 (hs1 h16)
  obtain ⟨rr, _, _⟩ := readCycle_free s _ (fun h => absurd h h16) (fun h => absurd h h17)
  have hd : ∀ y : NES, dmaStep y i = endCycle { ppuRegWrite (beginCycle (readCycle y ((y.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (readCycle y ((y.dmaPage.toUInt16 <<< 8) ||| i)).1 with bus := (readCycle y ((y.dmaPage.toUInt16 <<< 8) ||| i)).1, padRead := 0 } :=
    fun _ => rfl
  rw [hd, hd, show (graft s x).dmaPage = s.dmaPage from rfl, hrc]
  generalize readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i) = R at hb1 rr ⊢
  have hbb := fun hb : Bits x s => latchX_bits (hb1 hb)
  refine ⟨latchX R.2 x1, by rw [latchX_ram, hr1], fun hb => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [endCycle_pad0]; show (latchX R.2 x1).pad0 &&& 1 = (ppuRegWrite (beginCycle R.2) 0x2004 R.1).pad0 &&& 1
    rw [ppuRegWrite_pad0, beginCycle_pad0, latchX_pad0]; exact (hb1 hb).1
  · rw [endCycle_sh0]; show (latchX R.2 x1).sh0 &&& 1 = (ppuRegWrite (beginCycle R.2) 0x2004 R.1).sh0 &&& 1
    rw [ppuRegWrite_sh0, beginCycle_sh0]; exact (hbb hb).2
  · rw [endCycle_ram]; show (ppuRegWrite (beginCycle R.2) 0x2004 R.1).ram = s.ram
    rw [ppuRegWrite_ram, beginCycle_ram, rr]
  · rw [beginCycle_graft, ppuRegWrite_graft, upd_bus_graft, endCycle_graft]

theorem go_graft (ok : UInt16 → Bool) (xr sr : ByteArray)
    (hsafe : ∀ a, ok a = true → (a < 0x2000 → xr.get! (a &&& 0x7FF).toNat = sr.get! (a &&& 0x7FF).toNat) ∧
      a ≠ 0x4016 ∧ a ≠ 0x4017) (n : Nat) :
    ∀ (i : UInt16) (s x : NES), x.ram = xr → s.ram = sr → dmaGoOk ok n i s = true →
    ∃ x', x'.ram = xr ∧ (Bits x s → Bits x' (oamDma.go n i s)) ∧ (oamDma.go n i s).ram = sr ∧
      oamDma.go n i (graft s x) = graft (oamDma.go n i s) x' := by
  induction n with
  | zero => intro i s x hx hs _; exact ⟨x, hx, id, hs, rfl⟩
  | succ n ih =>
    intro i s x hx hs hok
    rw [dmaGoOk_succ, Bool.and_eq_true] at hok
    obtain ⟨hc, h16, h17⟩ := hsafe _ hok.1
    obtain ⟨x1, hr1, hb1, hsr, he⟩ := dmaStep_graft s x i (fun h => by rw [hx, hs]; exact hc h) h16 h17
    obtain ⟨x2, hr2, hb2, hsr2, he2⟩ := ih (i + 1) (dmaStep s i) x1 (by rw [hr1, hx]) (by rw [hsr, hs]) hok.2
    refine ⟨x2, hr2, ?_, ?_, ?_⟩
    · rw [go_succ]; exact fun hb => hb2 (hb1 hb)
    · rw [go_succ]; exact hsr2
    · rw [go_succ, go_succ, he, he2]

def dmaPre2 (s : NES) (h : UInt16) : NES :=
  let s := (readCycle s h).2
  if s.cyc &&& 1 != 0 then (readCycle s h).2 else s

def dmaPre (s : NES) (h : UInt16) : NES :=
  dmaPre2 { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } h

theorem oamDma_eq (s : NES) (h : UInt16) : oamDma s h = oamDma.go 256 0 (dmaPre s h) := rfl

/-- A read's address is out of the free fields' reach. -/
def SafeAddr (x s : NES) (a : UInt16) : Prop := CellEq x s a ∧ a ≠ 0x4016 ∧ a ≠ 0x4017

theorem safeAddr_of {x s x' s' : NES} {a : UInt16} (h : SafeAddr x s a) (hx : x'.ram = x.ram) (hs : s'.ram = s.ram) :
    SafeAddr x' s' a := ⟨fun h' => by rw [hx, hs]; exact h.1 h', h.2⟩

theorem readCycle_safe (s x : NES) (a : UInt16) (hs : SafeAddr x s a) :
    ∃ x', x'.ram = x.ram ∧ (Bits x s → Bits x' (readCycle s a).2) ∧ (readCycle s a).2.ram = s.ram ∧
      readCycle (graft s x) a = ((readCycle s a).1, graft (readCycle s a).2 x') := by
  obtain ⟨hc, h16, h17⟩ := hs
  obtain ⟨x1, hr1, hp1, hs1, hrc⟩ := readCycle_graft s x a hc (fun h => absurd h h16) (fun h => absurd h h17)
  exact ⟨x1, hr1, fun hb => readCycle_bits hb h16 (fun h => absurd h h17) hp1 (hs1 h16),
    (readCycle_free s a (fun h => absurd h h16) (fun h => absurd h h17)).1, hrc⟩

theorem dmaPre2_graft (s x : NES) (h : UInt16) (hs : SafeAddr x s h) :
    ∃ x', x'.ram = x.ram ∧ (Bits x s → Bits x' (dmaPre2 s h)) ∧ (dmaPre2 s h).ram = s.ram ∧
      dmaPre2 (graft s x) h = graft (dmaPre2 s h) x' := by
  obtain ⟨x1, hr1, hb1, hsr1, he1⟩ := readCycle_safe s x h hs
  obtain ⟨x2, hr2, hb2, hsr2, he2⟩ := readCycle_safe (readCycle s h).2 x1 h (safeAddr_of hs hr1 hsr1)
  unfold dmaPre2
  rw [he1]
  dsimp only
  by_cases hc : ((readCycle s h).2.cyc &&& 1 != 0) = true
  · have hc' : ((graft (readCycle s h).2 x1).cyc &&& 1 != 0) = true := hc
    rw [ite_t hc', ite_t hc, he2]
    exact ⟨x2, by rw [hr2, hr1], fun hb => hb2 (hb1 hb), by rw [hsr2, hsr1], rfl⟩
  · have hc' : ¬ ((graft (readCycle s h).2 x1).cyc &&& 1 != 0) = true := hc
    rw [ite_f hc', ite_f hc]
    exact ⟨x1, hr1, hb1, hsr1, rfl⟩

theorem dmaPre_graft (s x : NES) (h : UInt16) (hs : SafeAddr x s h) :
    ∃ x', x'.ram = x.ram ∧ (Bits x s → Bits x' (dmaPre s h)) ∧ (dmaPre s h).ram = s.ram ∧
      dmaPre (graft s x) h = graft (dmaPre s h) x' :=
  dmaPre2_graft { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } x h hs

/-- The checks an OAM DMA started by a read of `h` passes on the representative. -/
def dmaOk (ok : UInt16 → Bool) (s : NES) (h : UInt16) : Bool := ok h && dmaGoOk ok 256 0 (dmaPre s h)

theorem oamDma_graft (ok : UInt16 → Bool) (s x : NES) (h : UInt16)
    (hsafe : ∀ a, ok a = true → SafeAddr x s a) (hok : dmaOk ok s h = true) :
    ∃ x', x'.ram = x.ram ∧ (Bits x s → Bits x' (oamDma s h)) ∧ (oamDma s h).ram = s.ram ∧
      oamDma (graft s x) h = graft (oamDma s h) x' := by
  simp only [dmaOk, Bool.and_eq_true] at hok
  obtain ⟨x1, hr1, hb1, hsr1, he1⟩ := dmaPre_graft s x h (hsafe _ hok.1)
  obtain ⟨x2, hr2, hb2, hsr2, he2⟩ := go_graft ok x.ram s.ram (fun a ha => hsafe a ha) 256 0 (dmaPre s h) x1
    hr1 hsr1 hok.2
  rw [oamDma_eq, oamDma_eq, he1, he2]
  exact ⟨x2, hr2, fun hb => hb2 (hb1 hb), hsr2, rfl⟩

theorem rdS_graft (ok : UInt16 → Bool) (s x : NES) (a : UInt16) (hsafe : ∀ b, ok b = true → SafeAddr x s b)
    (hdma : s.dmaPending = true → dmaOk ok s a = true) (hc : CellEq x s a)
    (h16 : a = 0x4016 → s.dmaPending = false ∧ (beginCycle s).padRead ≠ 1 ∧ Bits x s)
    (h17 : a = 0x4017 → s.dmaPending = false ∧ (beginCycle s).padRead ≠ 2) :
    ∃ x', x'.ram = x.ram ∧ (a ≠ 0x4016 → Bits x s → Bits x' (rdS s a).2) ∧ (rdS s a).2.ram = s.ram ∧
      rdS (graft s x) a = ((rdS s a).1, graft (rdS s a).2 x') := by
  unfold rdS
  rw [show (graft s x).dmaPending = s.dmaPending from rfl]
  by_cases hd : s.dmaPending = true
  · have hok := hdma hd
    obtain ⟨x1, hr1, hb1, hsr1, he1⟩ := oamDma_graft ok s x a hsafe hok
    have hsa : SafeAddr x s a := hsafe a (by simp only [dmaOk, Bool.and_eq_true] at hok; exact hok.1)
    obtain ⟨x2, hr2, hb2, hsr2, he2⟩ := readCycle_safe (oamDma s a) x1 a (safeAddr_of hsa hr1 hsr1)
    simp only [hd, ↓reduceIte]
    rw [he1, he2]
    exact ⟨x2, by rw [hr2, hr1], fun _ hb => hb2 (hb1 hb), by rw [hsr2, hsr1], rfl⟩
  · have hd' : s.dmaPending = false := by simpa using hd
    simp only [hd', Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x1, hr1, hp1, hs1, he⟩ := readCycle_graft s x a hc (fun h => ⟨(h16 h).2.1, (h16 h).2.2⟩)
      (fun h => (h17 h).2)
    obtain ⟨rr, _, _⟩ := readCycle_free s a (fun h => (h16 h).2.1) (fun h => (h17 h).2)
    exact ⟨x1, hr1, fun h hb => readCycle_bits hb h (fun h' => (h17 h').2) hp1 (hs1 h), rr, he⟩

/-- The free fields after a write: the cycle's latch, and the written RAM cell. -/
def wrX (s x : NES) (a : UInt16) (b : UInt8) : NES :=
  if a < 0x2000 then { latchX s x with ram := (latchX s x).ram.set! (a &&& 0x7FF).toNat b } else latchX s x

theorem wrS_graft (s x : NES) (a : UInt16) (b : UInt8) : wrS (graft s x) a b = graft (wrS s a b) (wrX s x a b) := by
  unfold wrS wrX
  rw [beginCycle_graft, upd_bus_graft]
  generalize ({ beginCycle s with bus := b, padRead := 0 } : NES) = B
  generalize latchX s x = L
  by_cases h1 : a < 0x2000
  · simp only [h1, ↓reduceIte]; rw [← endCycle_graft]; rfl
  by_cases h2 : a < 0x4000
  · simp only [h1, h2, ↓reduceIte]; rw [ppuRegWrite_graft, ← endCycle_graft]
  by_cases h3 : (a == 0x4014) = true
  · simp only [h1, h2, h3, ↓reduceIte]; rw [← endCycle_graft]
  by_cases h4 : (a == 0x4016) = true
  · simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true]; rw [← endCycle_graft]
  by_cases h5 : (a == 0x4015 && b &&& 0x10 != 0) = true
  · simp only [h1, h2, h3, h4, h5, ↓reduceIte, Bool.false_eq_true]; rw [← endCycle_graft]
  · simp only [h1, h2, h3, h4, h5, ↓reduceIte, Bool.false_eq_true]; rw [← endCycle_graft]

theorem wrS_free (s : NES) (a : UInt16) (b : UInt8) : wrS s a b = graft (wrS s a b) (wrX s s a b) := by
  have := wrS_graft s s a b; rwa [graft_self] at this

theorem tickS_free (s : NES) : tickS s = graft (tickS s) (latchX s s) := by
  have := tickS_graft s s; rwa [graft_self] at this

/-! ## The tainted machine -/

/-- The RAM cell an address reaches. -/
def cellOf (a : UInt16) : Nat := (a &&& 0x7FF).toNat

/-- A representative NES, RAM cells that may differ (`taint` byte nonzero), whether the next `$4016` read
is covered by the representative's bit 0 of `pad0`/`sh0` (`ioOk`), and whether the step left what this
machine can follow (`bad`). -/
structure TN where
  n : NES
  taint : ByteArray
  ioOk : Bool
  bad : Bool

def TN.clean (t : TN) (i : Nat) : Bool := t.taint.get! i == 0

/-- An address a DMA may read: a clean RAM cell, or anything but the controller ports. -/
def okOf (t : TN) (a : UInt16) : Bool := if a < 0x2000 then t.clean (cellOf a) else a != 0x4016 && a != 0x4017

/-- A read the tainted machine can follow. -/
def readOk (t : TN) (a : UInt16) : Bool :=
  (if t.n.dmaPending then dmaOk (okOf t) t.n a else true) &&
  (if a < 0x2000 then t.clean (cellOf a)
   else if a == 0x4016 then t.ioOk && !t.n.dmaPending && (beginCycle t.n).padRead != 1
   else if a == 0x4017 then !t.n.dmaPending && (beginCycle t.n).padRead != 2
   else true)

def TN.rd (t : TN) (a : UInt16) : UInt8 × TN :=
  let r := NES.rdS t.n a
  (r.1, { t with n := r.2, bad := t.bad || !readOk t a, ioOk := t.ioOk && a != 0x4016 })

def TN.wr (t : TN) (a : UInt16) (b : UInt8) : TN :=
  { t with n := NES.wrS t.n a b, taint := if a < 0x2000 then t.taint.set! (cellOf a) 0 else t.taint }

instance : Bus TN where
  regs t := Bus.regs t.n
  setRegs t r := { t with n := Bus.setRegs t.n r }
  read := TN.rd
  write := TN.wr
  idle t := { t with n := NES.tickS t.n }
  unsupported t := { t with n := { t.n with unmodelled := true } }
  nmiPending t := t.n.nmiPending
  clearNmiPending t := { t with n := { t.n with nmiPending := false } }
  nmiPolled t := t.n.nmiPolled
  setNmiPolled t b := { t with n := { t.n with nmiPolled := b } }

/-- `c` is one of the states `t` stands for. -/
structure Agree (t : TN) (c : NES) : Prop where
  gr : graft t.n c = c
  nsize : t.n.ram.size = 0x800
  csize : c.ram.size = 0x800
  tsize : t.taint.size = 0x800
  ram : ∀ i, i < 0x800 → t.taint.get! i = 0 → c.ram.get! i = t.n.ram.get! i
  io : t.ioOk = true → Bits c t.n

/-- `m₁` on any state `t` stands for is followed by `m₂` on `t`, unless `m₂` goes `bad`. -/
def TSim {α : Type} (m₁ : StateM NES α) (m₂ : StateM TN α) : Prop :=
  (∀ t, (m₂.run t).2.bad = false → t.bad = false) ∧
  ∀ c t, Agree t c → (m₂.run t).2.bad = false →
    (m₁.run c).1 = (m₂.run t).1 ∧ Agree (m₂.run t).2 (m₁.run c).2

namespace TSim

theorem run_bind {σ α β : Type} (x : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem pure {α : Type} (a : α) : TSim (Pure.pure a) (Pure.pure a) :=
  ⟨fun _ h => h, fun _ _ hr _ => ⟨rfl, hr⟩⟩

theorem bind {α β : Type} {m₁ : StateM NES α} {m₂ : StateM TN α}
    {f₁ : α → StateM NES β} {f₂ : α → StateM TN β}
    (hm : TSim m₁ m₂) (hf : ∀ a, TSim (f₁ a) (f₂ a)) : TSim (m₁ >>= f₁) (m₂ >>= f₂) := by
  refine ⟨fun t h => ?_, fun s t hr h => ?_⟩
  · rw [run_bind] at h
    exact hm.1 t ((hf _).1 _ h)
  · rw [run_bind] at h ⊢
    rw [run_bind]
    obtain ⟨hv, hr'⟩ := hm.2 s t hr ((hf _).1 _ h)
    rw [hv]
    exact (hf _).2 _ _ hr' h

theorem ite {α : Type} {c : Prop} [Decidable c] {a₁ b₁ : StateM NES α} {a₂ b₂ : StateM TN α}
    (ha : c → TSim a₁ a₂) (hb : ¬c → TSim b₁ b₂) : TSim (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

/-- A primitive that changes only the representative, by a function commuting with `graft`, and keeps RAM and pads. -/
theorem agree_map {t : TN} {c : NES} (h : Agree t c) (f : NES → NES) (hf : ∀ s x, f (graft s x) = graft (f s) x)
    (hram : ∀ s, (f s).ram = s.ram) (hp0 : ∀ s, (f s).pad0 = s.pad0) (hs0 : ∀ s, (f s).sh0 = s.sh0) :
    Agree { t with n := f t.n } (f c) := by
  have hc : f c = graft (f t.n) c := by
    conv => lhs; rw [← h.gr]
    exact hf _ _
  refine ⟨?_, ?_, ?_, h.tsize, ?_, ?_⟩
  · rw [hc]
  · show (f t.n).ram.size = _; rw [hram]; exact h.nsize
  · rw [hram]; exact h.csize
  · intro i hi ht; show (f c).ram.get! i = (f t.n).ram.get! i; rw [hram, hram]; exact h.ram i hi ht
  · intro hio; show (f c).pad0 &&& 1 = (f t.n).pad0 &&& 1 ∧ (f c).sh0 &&& 1 = (f t.n).sh0 &&& 1
    rw [hp0, hp0, hs0, hs0]; exact h.io hio

open CPU

theorem getRegs : TSim (getRegs (σ := NES)) (getRegs (σ := TN)) := by
  refine ⟨fun _ h => h, fun c t hr _ => ⟨?_, hr⟩⟩
  show Bus.regs c = Bus.regs t.n
  rw [← hr.gr]; rfl

theorem modRegs (f : Regs → Regs) : TSim (modRegs (σ := NES) f) (modRegs (σ := TN) f) := by
  refine ⟨fun _ h => h, fun c t hr _ => ⟨rfl, ?_⟩⟩
  have he : Bus.regs c = Bus.regs t.n := by rw [← hr.gr]; rfl
  show Agree { t with n := Bus.setRegs t.n (f (Bus.regs t.n)) } (Bus.setRegs c (f (Bus.regs c)))
  rw [he]
  exact agree_map hr (fun s => Bus.setRegs s (f (Bus.regs t.n))) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

theorem unsupported : TSim (unsupported (σ := NES)) (unsupported (σ := TN)) := by
  refine ⟨fun _ h => h, fun c t hr _ => ⟨rfl, ?_⟩⟩
  exact agree_map hr (fun s => { s with unmodelled := true }) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

theorem nmiPending : TSim (nmiPending (σ := NES)) (nmiPending (σ := TN)) := by
  refine ⟨fun _ h => h, fun c t hr _ => ⟨?_, hr⟩⟩
  show c.nmiPending = t.n.nmiPending
  rw [← hr.gr]

theorem nmiPolled : TSim (nmiPolled (σ := NES)) (nmiPolled (σ := TN)) := by
  refine ⟨fun _ h => h, fun c t hr _ => ⟨?_, hr⟩⟩
  show c.nmiPolled = t.n.nmiPolled
  rw [← hr.gr]

theorem clearNmiPending : TSim (clearNmiPending (σ := NES)) (clearNmiPending (σ := TN)) := by
  refine ⟨fun _ h => h, fun c t hr _ => ⟨rfl, ?_⟩⟩
  exact agree_map hr (fun s => { s with nmiPending := false }) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

theorem setNmiPolled (b : Bool) : TSim (setNmiPolled (σ := NES) b) (setNmiPolled (σ := TN) b) := by
  refine ⟨fun _ h => h, fun c t hr _ => ⟨rfl, ?_⟩⟩
  exact agree_map hr (fun s => { s with nmiPolled := b }) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

theorem cellEq_of {t : TN} {c : NES} (h : Agree t c) {a : UInt16} (ha : a < 0x2000 → t.clean (cellOf a) = true) :
    CellEq c t.n a := by
  intro hlt
  have hc := ha hlt
  simp only [TN.clean, beq_iff_eq] at hc
  exact h.ram _ (and_7ff_lt a) hc

theorem rd (a : UInt16) : TSim (rd (σ := NES) a) (rd (σ := TN) a) := by
  refine ⟨fun t h => ?_, fun c t hr h => ?_⟩
  · change (t.bad || !readOk t a) = false at h
    simp only [Bool.or_eq_false_iff] at h
    exact h.1
  · change (t.bad || !readOk t a) = false at h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hok := h.2
    simp only [readOk, Bool.and_eq_true] at hok
    obtain ⟨hdma, hio⟩ := hok
    have hsafe : ∀ b, okOf t b = true → SafeAddr c t.n b := by
      intro b hb
      unfold okOf at hb
      by_cases hlt : b < 0x2000
      · simp only [hlt, ↓reduceIte] at hb
        refine ⟨cellEq_of hr (fun _ => hb), ?_, ?_⟩ <;> (intro he; subst he; exact absurd hlt (by decide))
      · simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
        exact ⟨fun h' => absurd h' hlt, hb.1, hb.2⟩
    have hc : CellEq c t.n a := cellEq_of hr (fun hlt => by simpa [hlt] using hio)
    have h16 : a = 0x4016 → t.n.dmaPending = false ∧ (beginCycle t.n).padRead ≠ 1 ∧ Bits c t.n := by
      intro he; subst he
      simp only [show ¬ ((0x4016 : UInt16) < 0x2000) from by decide, ↓reduceIte, beq_self_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hio
      exact ⟨hio.1.2, hio.2, hr.io hio.1.1⟩
    have h17 : a = 0x4017 → t.n.dmaPending = false ∧ (beginCycle t.n).padRead ≠ 2 := by
      intro he; subst he
      simp only [show ¬ ((0x4017 : UInt16) < 0x2000) from by decide, ↓reduceIte,
        show ((0x4017 : UInt16) == 0x4016) = false from by decide, Bool.false_eq_true, beq_self_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hio
      exact hio
    obtain ⟨x', hr', hb', hsr, he⟩ := rdS_graft (okOf t) t.n c a hsafe
      (fun hd => by simpa [hd] using hdma) hc h16 h17
    have hce : NES.rdS c a = ((NES.rdS t.n a).1, graft (NES.rdS t.n a).2 x') := by
      conv => lhs; rw [← hr.gr]
      exact he
    change (NES.rdS c a).1 = (NES.rdS t.n a).1 ∧
      Agree { t with n := (NES.rdS t.n a).2, bad := t.bad || !readOk t a, ioOk := t.ioOk && a != 0x4016 }
        (NES.rdS c a).2
    rw [hce]
    refine ⟨rfl, ⟨rfl, ?_, ?_, hr.tsize, ?_, ?_⟩⟩
    · show (NES.rdS t.n a).2.ram.size = _; rw [hsr]; exact hr.nsize
    · show x'.ram.size = _; rw [hr']; exact hr.csize
    · intro i hi ht
      show x'.ram.get! i = (NES.rdS t.n a).2.ram.get! i
      rw [hr', hsr]; exact hr.ram i hi ht
    · intro hio'
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hio'
      exact hb' hio'.2 (hr.io hio'.1)

theorem idle : TSim (idle (σ := NES)) (idle (σ := TN)) := by
  refine ⟨fun _ h => h, fun c t hr _ => ⟨rfl, ?_⟩⟩
  change Agree { t with n := NES.tickS t.n } (NES.tickS c)
  have hce : NES.tickS c = graft (NES.tickS t.n) (latchX t.n c) := by
    conv => lhs; rw [← hr.gr]
    exact tickS_graft _ _
  have hn := tickS_free t.n
  rw [hce]
  refine ⟨rfl, ?_, ?_, hr.tsize, ?_, ?_⟩
  · show (NES.tickS t.n).ram.size = _; rw [hn]; show (latchX t.n t.n).ram.size = _; rw [latchX_ram]; exact hr.nsize
  · show (latchX t.n c).ram.size = _; rw [latchX_ram]; exact hr.csize
  · intro i hi ht
    show (latchX t.n c).ram.get! i = (NES.tickS t.n).ram.get! i
    rw [hn]; show (latchX t.n c).ram.get! i = (latchX t.n t.n).ram.get! i
    rw [latchX_ram, latchX_ram]; exact hr.ram i hi ht
  · intro hio
    show Bits (latchX t.n c) (NES.tickS t.n)
    rw [hn]; exact latchX_bits (hr.io hio)

theorem wrX_ram (s x : NES) (a : UInt16) (b : UInt8) :
    (wrX s x a b).ram = if a < 0x2000 then x.ram.set! (cellOf a) b else x.ram := by
  unfold wrX cellOf; split
  · show ByteArray.set! (latchX s x).ram _ b = _; rw [latchX_ram]
  · exact latchX_ram s x

theorem wr (a : UInt16) (b : UInt8) : TSim (wr (σ := NES) a b) (wr (σ := TN) a b) := by
  refine ⟨fun _ h => h, fun c t hr _ => ⟨rfl, ?_⟩⟩
  change Agree { t with n := NES.wrS t.n a b, taint := if a < 0x2000 then t.taint.set! (cellOf a) 0 else t.taint }
    (NES.wrS c a b)
  have hce : NES.wrS c a b = graft (NES.wrS t.n a b) (wrX t.n c a b) := by
    conv => lhs; rw [← hr.gr]
    exact wrS_graft _ _ _ _
  have hn := wrS_free t.n a b
  have hnr : (NES.wrS t.n a b).ram = (wrX t.n t.n a b).ram := by rw [hn]
  rw [hce]
  have hcell : cellOf a < 0x800 := and_7ff_lt a
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show (NES.wrS t.n a b).ram.size = _
    rw [hnr, wrX_ram]; split
    · rw [ByteArray.size_set!]; exact hr.nsize
    · exact hr.nsize
  · show (wrX t.n c a b).ram.size = _
    rw [wrX_ram]; split
    · rw [ByteArray.size_set!]; exact hr.csize
    · exact hr.csize
  · show (if a < 0x2000 then t.taint.set! (cellOf a) 0 else t.taint).size = _
    split
    · rw [ByteArray.size_set!]; exact hr.tsize
    · exact hr.tsize
  · intro i hi ht
    show (wrX t.n c a b).ram.get! i = (NES.wrS t.n a b).ram.get! i
    rw [hnr, wrX_ram, wrX_ram]
    by_cases hlt : a < 0x2000
    · simp only [hlt, ↓reduceIte] at ht ⊢
      by_cases hi' : cellOf a = i
      · subst hi'
        rw [ByteArray.get!_set!_self _ _ _ (by rw [hr.csize]; exact hcell),
          ByteArray.get!_set!_self _ _ _ (by rw [hr.nsize]; exact hcell)]
      · rw [ByteArray.get!_set!_ne _ _ _ _ hi', ByteArray.get!_set!_ne _ _ _ _ hi']
        rw [ByteArray.get!_set!_ne _ _ _ _ hi'] at ht
        exact hr.ram i hi ht
    · simp only [hlt, ↓reduceIte] at ht ⊢
      exact hr.ram i hi ht
  · intro hio
    show Bits (wrX t.n c a b) (NES.wrS t.n a b)
    rw [hn]
    have := latchX_bits (hr.io hio)
    unfold wrX; split <;> exact this

end TSim

namespace TSim
open CPU

syntax "tsim_tac" : tactic
macro_rules
  | `(tactic| tsim_tac) => `(tactic| (
      sim_unfold
      repeat' (first
        | with_reducible exact TSim.getRegs | with_reducible exact TSim.modRegs _
        | with_reducible exact TSim.rd _ | with_reducible exact TSim.wr _ _
        | with_reducible exact TSim.idle | with_reducible exact TSim.unsupported
        | with_reducible exact TSim.clearNmiPending | with_reducible exact TSim.pure _
        | with_reducible exact TSim.setNmiPolled _
        | with_reducible exact TSim.nmiPolled | with_reducible exact TSim.nmiPending
        | with_reducible refine TSim.bind ?_ (fun _ => ?_)
        | with_reducible refine TSim.ite (fun _ => ?_) (fun _ => ?_)
        | split
        | dsimp only
        | simp only [Bool.or_self, Bool.false_or, Bool.or_false])))


theorem fetch : TSim (CPU.fetch (σ := NES)) (CPU.fetch (σ := TN)) := by tsim_tac

end TSim

end Smb.Routine.TaintNes
