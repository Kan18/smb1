import Smb.Level.InsProbe

/-! # A few more instructions: `dec`, `inc`, loads of Y, and the branches on carry -/
namespace Smb.Level.Ins
open Smb Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Sim Smb.Sim.Reader

section
set_option maxRecDepth 20000
variable {prg : Ram} {pc : UInt16} (r : Rom pc) {a x y s p : UInt8} {m : Ram} (hi : p &&& 4 ≠ 0)
include r hi

omit r hi in
theorem dec_fn (v p : UInt8) : shiftFn 5 v p = (v - 1, nz p (v - 1)) := by
  simp [shiftFn]
omit r hi in
theorem inc_fn (v p : UInt8) : shiftFn 4 v p = (v + 1, nz p (v + 1)) := by
  simp [shiftFn]

theorem dec_abs {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xCE) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, nz p (m (base b c) - 1)⟩, upd m (base b c) (m (base b c) - 1)) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e3 : ¬ 0x2000 ≤ base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e4 : ¬ (0x2000 : UInt16) ≤ b.toUInt16 ||| c.toUInt16 <<< 8 := fun h => e3 (by unfold base; exact h)
  ins1 [h0, h1, h2, e1, e2, e3, dec_fn, rmwBase, Mach.isCtrl]
  exact fun h => absurd h e4

theorem inc_zp {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xE6) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, nz p (m b.toUInt16 + 1)⟩, upd m b.toUInt16 (m b.toUInt16 + 1)) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7, zp_ge, inc_fn]

theorem ldy_abs {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xAC) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, m (base b c), s, nz p (m (base b c))⟩, m) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  ins1 [h0, h1, h2, e1, e2]

theorem bcc {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x90) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    {n t : UInt16} (hn : pc + 2 = n) (ht : relTarget pc b = t)
    (hr : 0x8000 ≤ t ∧ t ≤ 0xFFF0) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨if p &&& 1 = 0 then t else n, a, x, y, s, p⟩, m) := by
  subst hn ht
  ins1 [h0, h1, hr.1, hr.2]
end
end Smb.Level.Ins
