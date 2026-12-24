import Smb.Exec.Play.Gfx
import Smb.Model.Play.Ram
import Std.Tactic.BVDecide

/-!
# `PlayerGfxHandler` (`$EEE9`, called at `$AF16`) on the model cells

The handler draws Mario (sprite page, not modelled) and, on the way, writes four model cells:
`PlayerChangeSizeFlag` `$70B`, `PlayerAnimCtrl` `$70D`, `PlayerAnimTimer` `$781`, and the saved screen X
`Player_Pos_ForScroll` `$755`.

* **Blink skip** (`gfxBlink`): `InjuryTimer` `$79E` ≠ 0 and `FrameCounter` `$09` odd: the handler returns at
  once (`$EEF1`), so nothing is written, **`$755` included** (it keeps its old value).
* Otherwise, by `GameEngineSubroutine` `$0E` and `$70B`:
  * `$0E` = `$0B` (dying): no animation;
  * `$70B` ≠ 0 (size change, `$F0B0`, `gfxSize`): every fourth frame (`$09 & 3` = 0) `$70D` + 1, and at 10
    both `$70D` and `$70B` := 0;
  * else `PlayerGfxProcessing` (`$EFEC`, `gfxProc`), by `Player_State` `$1D`: climbing (3), falling (2), jumping
    or swimming (1), on the ground (other). The animating cases call `gfxAnim n` (`$F06F`): when `$781` = 0,
    `$781` := `PlayerAnimTimerSet` `$70C` and `$70D` := `$70D` + 1, or 0 once it reaches `n`.
  * then `RenderPlayerSub` (`$EFBE`): `$755` := `Player_Rel_XPos` `$3AD`.

So `$755` is either `$3AD` or kept, and kept only on a blink skip (`gfxApply_755`).
-/
namespace Smb.Model.Play

theorem gfxAnim_keep (n : UInt8) (r : Ram) {i : UInt16} (h1 : i ≠ 0x781) (h2 : i ≠ 0x70D) : gfxAnim n r i = r i := by
  unfold gfxAnim; simp only [cond_eq_if]; repeat' split
  all_goals simp [Ram.set, h1, h2]

theorem gfxProc_keep (r : Ram) {i : UInt16} (h1 : i ≠ 0x781) (h2 : i ≠ 0x70D) : gfxProc r i = r i := by
  unfold gfxProc; simp only [cond_eq_if]; repeat' split
  all_goals simp [Ram.set, h2, gfxAnim_keep _ _ h1 h2]

theorem gfxSize_keep (r : Ram) {i : UInt16} (h1 : i ≠ 0x70B) (h2 : i ≠ 0x70D) : gfxSize r i = r i := by
  unfold gfxSize; simp only [cond_eq_if]; repeat' split
  all_goals simp [Ram.set, h1, h2]

/-- **Only `gfxW` changes.** -/
theorem gfxApply_keep (r : Ram) {i : UInt16} (h : gfxW.contains i = false) : gfxApply r i = r i := by
  simp only [gfxW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨n1, n2, n3, n4⟩ := h
  unfold gfxApply; simp only [cond_eq_if]; repeat' split
  all_goals simp [Ram.set, n4, gfxSize_keep _ n1 n2, gfxProc_keep _ n3 n2]

/-- **The saved screen X**: `$3AD`, or kept, and kept only on a blink skip (`$79E ≠ 0`, `$09` odd). -/
theorem gfxApply_755 (r : Ram) :
    gfxApply r 0x755 = r 0x3AD ∨ (gfxApply r 0x755 = r 0x755 ∧ r 0x79E ≠ 0 ∧ r 0x09 % 2 = 1) := by
  unfold gfxApply
  cases hb : gfxBlink r
  · left; simp [Ram.set]
  · right
    simp only [gfxBlink, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
    refine ⟨rfl, hb.1, ?_⟩
    have h := hb.2
    revert h; generalize r 0x09 = v; intro h; bv_decide

end Smb.Model.Play
