import Smb.Model.Game.Ext

/-!
# The narrow tests on `E` give the machine conditions

the wide step chooses `blockObj` and `blockMT`'s narrow branch by a test on `E` (`blockObjT`, `blockMTT`,
`Ext.lean`, from `e.blocks`). Each lemma: in play (`playPhase x`, the branch of `ExtRel` that carries the
facts), `ExtRel x e` and the test give a condition on the machine RAM `x`: `Smb.Sim.blockMTNarrow` for `blockMT`,
`noBounce` for `blockObj` (`blockObjNarrow` then follows on the machine split).
-/
namespace Smb.Model.Game
open Smb.Model.Play

theorem extRel_blocks {x : Ram} {e : Ext} (h : ExtRel x e) (hp : playPhase x = true) : e.blocks = blocksOf x := by
  unfold ExtRel at h; rw [if_pos hp] at h; exact h.2.2.2

theorem blockOf_pending {x : Ram} {i : UInt16} (h : blkPending (blockOf x i) = false) : x (0x3EC + i) = 0 := by
  unfold blockOf at h
  split at h
  · simpa [blkPending] using h
  · rename_i hc; simp only [Bool.or_eq_true, not_or] at hc; simpa using hc.1

theorem blockOf_noBounce {x : Ram} {i : UInt16} (h : blkBounce (blockOf x i) = false) :
    x (0x26 + i) &&& 0xF != 1 := by
  unfold blockOf at h
  split at h
  · simpa [blkBounce] using h
  · rename_i hc; simp only [Bool.or_eq_true, not_or] at hc; simpa using hc.2

theorem blockMT_link {x : Ram} {e : Ext} (h : ExtRel x e) (hp : playPhase x = true) (ht : blockMTT e = true) :
    Smb.Sim.blockMTNarrow x = true := by
  have hb := extRel_blocks h hp
  simp only [blockMTT, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, hb, blocksOf] at ht
  have h0 := blockOf_pending ht.1
  have h1 := blockOf_pending ht.2
  simp only [UInt16.reduceAdd] at h0 h1
  simp [Smb.Sim.blockMTNarrow, h0, h1]

theorem blockObj_link {x : Ram} {e : Ext} (h : ExtRel x e) (hp : playPhase x = true) (ht : blockObjT e = true) :
    noBounce x = true := by
  have hb := extRel_blocks h hp
  simp only [blockObjT, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, hb, blocksOf] at ht
  have h0 := blockOf_noBounce ht.1
  have h1 := blockOf_noBounce ht.2
  simp only [UInt16.reduceAdd] at h0 h1
  simp [noBounce, h0, h1]

end Smb.Model.Game
