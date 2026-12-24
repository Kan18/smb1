import Smb.Level.Surface.CastlePoleA
import Smb.Level.Surface.CastlePoleB
import Smb.Level.Play.CastleStep
import Smb.Level.Play.EndingStep

/-!
# On the pole with `$0E = 5`: a frame of the real game is one of `Stroll`

`pole_routine`: his routine from `$B0E9` to `$B15A`, from the tables. `stroll_hangs`, `stroll_over`, `stroll_off`: a frame with it, if the rest of the
frame (the collision, behind `$B15A`) leaves him where the routine put him; that is a fact about the pole's tiles in column 198 and not proved here.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (X readX)

theorem pole_table {sc : Cells} (h : sc ∈ screens) : last.casesOk poleHints 0xB0E9 0xB15A 0xF7 poleRanges (poleCases sc) = true := by
  simp only [screens, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact pole_table0
  · exact pole_table1
  · exact pole_table2

section
attribute [local irreducible] polePre polePost poleCell poleCases ticks spots poleRanges poleHints last

/-- **His routine on the pole.** -/
theorem pole_routine {sc : Cells} (hs : sc ∈ screens) {p : UInt8 × UInt8} (hp : p ∈ spots) {t : UInt8} (ht : t ∈ ticks) {c : Plan.Core}
    (h : At 0xB0E9 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (pre : Fit (polePre sc p.1 p.2 t) c.p.ram) (m : last.Mem c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15A 0xF7 poleRanges c.p.ram c' ∧
      Fit (if t = 0 then polePost (onward p.1) 2 0x18 else polePost p.1 p.2 t) c'.p.ram := by
  have q : poleCase sc p t ∈ poleCases sc := by
    unfold poleCases; exact List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨t, ht, rfl⟩⟩
  have pre' : ∀ d ∈ (poleCase sc p t).1, d.2.mem (c.p.ram d.1) = true := pre
  exact (Area.cases (pole_table hs) q h hf pre' m).mono fun _ k => ⟨k.1, k.2⟩
end

/-- He is on the pole at `$C00 + x`, facing `f`, at rest, and the screen's left edge is 16 to 128 pixels to his left. -/
structure Hung (x f : UInt8) (r : Ram) : Prop where
  st : r 0x1D = 3
  face : r 0x33 = f
  still : r 0x57 = 0 ∧ r 0x705 = 0
  spot : r 0x6D = 0x0C ∧ r 0x86 = x

/-- The screen as in `screens`. -/
def Shot (r : Ram) : Prop := (r 0x71A = 0x0B ∧ 0xD9 ≤ r 0x71C) ∨ (r 0x71A = 0x0C ∧ r 0x71C ≤ 0x49)

set_option maxHeartbeats 1000000 in
theorem pace_spot {r : Ram} (sh : Shot r) (h : r 0x6D = 0x0C) {x : UInt8} (hx : r 0x86 = x) (lo : 0x59 ≤ x) (hi : x ≤ 0x6B) :
    pace r = (0xC00 + x.toNat) * 256 + (r 0x400).toNat := by
  have e : q32 (hc r) = (0xC00 + x.toUInt32) * 256 + (r 0x400).toUInt32 := by
    simp only [q32, hc, HC.L, HC.D, HC.P, Smb.Bound.SpeedLink.pos16, h, hx, Shot] at *
    generalize r 0x71A = a at *; generalize r 0x71C = b at *; generalize r 0x400 = s at *
    bv_decide
  unfold pace
  rw [e, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_add]
  have := x.toNat_lt
  have := (r 0x400).toNat_lt
  simp
  omega

/-- What a frame on the pole leaves alone from its start `r` to its end `e`. -/
def Unmoved (r e : Ram) : Prop := ∀ a ∈ ([0x45, 0x400, 0x700, 0x703, 0x71A, 0x71C] : List UInt16), e a = r a

theorem quiet_x {r e : Ram} (q : Unmoved r e) {x f x' f' : UInt8} (h : Hung x f r) (z : e 0x57 = 0 ∧ e 0x705 = 0) (hf : e 0x33 = f')
    (_ : x' = x') : readX e = { readX r with face := f' } := by
  simp only [readX, z.1, z.2, h.still.1, h.still.2, hf, q 0x45 (by decide), q 0x700 (by decide), q 0x703 (by decide)]

theorem Unmoved.shot {r e : Ram} (q : Unmoved r e) (s : Shot r) : Shot e := by
  unfold Shot at *; rw [q 0x71A (by decide), q 0x71C (by decide)]; exact s

section
variable {push : Bool} {ground sure : Nat} {r e : Ram} {x f : UInt8}

/-- `$789` has not run down: nothing changes. -/
theorem stroll_hangs (h : Hung x f r) (h' : Hung x f e) (sh : Shot r) (q : Unmoved r e) (lo : 0x59 ≤ x) (hi : x ≤ 0x6B)
    (time : Ticked (stroller sure r) (e 0x789) (e 0x783)) (t0 : e 0x789 ≠ 0) :
    Stroll push ground (stroller sure r) (stroller sure e) := by
  have := Stroll.hangs (push := push) (ground := ground) (c := stroller sure r) h.st time t0
  have e1 : readX e = readX r := by rw [quiet_x (x' := x) q h h'.still h'.face rfl, ← h.face]; rfl
  have e2 : pace e = pace r := by
    rw [pace_spot (q.shot sh) h'.spot.1 h'.spot.2 lo hi, pace_spot sh h.spot.1 h.spot.2 lo hi, q 0x400 (by decide)]
  have : stroller sure e = { stroller sure r with side := e 0x789, run := e 0x783 } := by
    simp only [stroller, e1, e2, h.st, h'.st]
  rw [this]; assumption

/-- `$789` has run down at `$C59`: 14 pixels further, still on the pole. `side` is `$789` at his routine. -/
theorem stroll_over {side : UInt8} (h : Hung 0x59 1 r) (h' : Hung 0x67 2 e) (sh : Shot r) (q : Unmoved r e)
    (time : Ticked (stroller sure r) side (e 0x783)) (t0 : side = 0) (t1 : e 0x789 = 0x18) :
    Stroll push ground (stroller sure r) (stroller sure e) := by
  have := Stroll.over (push := push) (ground := ground) (c := stroller sure r) h.st h.face time t0
  have e1 : readX e = { readX r with face := 2 } := quiet_x (x' := 0x67) q h h'.still h'.face rfl
  have e2 : pace e = pace r + 14 * 256 := by
    rw [pace_spot (q.shot sh) h'.spot.1 h'.spot.2 (by decide) (by decide), pace_spot sh h.spot.1 h.spot.2 (by decide) (by decide), q 0x400 (by decide)]
    simp; omega
  have : stroller sure e = { stroller sure r with x := { (stroller sure r).x with face := 2 }, side := 0x18, run := e 0x783, p := (stroller sure r).p + 14 * 256 } := by
    simp only [stroller, e1, e2, h.st, h'.st, t1]
  rw [this]; assumption

/-- `$789` has run down at `$C67`: 4 pixels further, and off the pole. -/
theorem stroll_off {side : UInt8} (h : Hung 0x67 2 r) (st : e 0x1D ≠ 3) (still : e 0x57 = 0 ∧ e 0x705 = 0) (face : e 0x33 = 2)
    (spot : e 0x6D = 0x0C ∧ e 0x86 = 0x6B) (sh : Shot r) (q : Unmoved r e)
    (time : Ticked (stroller sure r) side (e 0x783)) (t0 : side = 0) (t1 : e 0x789 = 0x18) :
    Stroll push ground (stroller sure r) (stroller ground e) := by
  have := Stroll.off (push := push) (ground := ground) (c := stroller sure r) h.st h.face time t0 st
  have e1 : readX e = readX r := by rw [quiet_x (x' := 0x67) q h still face rfl, ← h.face]; rfl
  have e2 : pace e = pace r + 4 * 256 := by
    rw [pace_spot (q.shot sh) spot.1 spot.2 (by decide) (by decide), pace_spot sh h.spot.1 h.spot.2 (by decide) (by decide), q 0x400 (by decide)]
    simp; omega
  have : stroller ground e = ⟨e 0x1D, (stroller sure r).x, 0x18, e 0x783, (stroller sure r).p + 4 * 256, ground⟩ := by
    simp only [stroller, e1, e2, t1]
  rw [this]; assumption
end

#print axioms pole_routine
#print axioms stroll_hangs
#print axioms stroll_over
#print axioms stroll_off
end Smb.Level.Surface.Home
