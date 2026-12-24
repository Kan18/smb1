import Smb.Model.Play.Gfx

/-!
# `GfxShape` for `gfxApply`

On the 13 horizontal cells of `Smb.Bound.SpeedLink.hc`, `PlayerGfxHandler` changes nothing except `$755`, which
becomes `$3AD` or is kept, kept only on a blink skip (`$79E ≠ 0`, `$09` odd): `gfxApply_hc` and `gfxApply_755`.
-/
namespace Smb.Model.Play

/-- The horizontal cells of `Smb.Bound.SpeedLink.hc` other than `$755`. -/
def hcOther : List UInt16 := [0x6D, 0x86, 0x400, 0x71A, 0x71C, 0x71B, 0x71D, 0x3A1, 0x57, 0x6FF, 0x785, 0x09]

/-- **`GfxShape`**, first half: the handler changes none of the horizontal cells but
`$755` (the second half is `gfxApply_755`). -/
theorem gfxApply_hc (r : Ram) {i : UInt16} (h : i ∈ hcOther) : gfxApply r i = r i := by
  have e : hcOther.all (fun i => !gfxW.contains i) = true := by decide
  have := List.all_eq_true.mp e i h
  exact gfxApply_keep r (by simpa using this)

theorem gfx_shape (r : Ram) :
    (∀ i ∈ hcOther, gfxApply r i = r i) ∧
    (gfxApply r 0x755 = r 0x3AD ∨ (gfxApply r 0x755 = r 0x755 ∧ r 0x79E ≠ 0 ∧ r 0x09 % 2 = 1)) :=
  ⟨fun _ h => gfxApply_hc r h, gfxApply_755 r⟩

end Smb.Model.Play
