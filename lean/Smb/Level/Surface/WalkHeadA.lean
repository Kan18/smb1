import Smb.Level.Surface.WalkKit

/-! # `Smb.Level.Play.Area.Checks` for `walk`: h9, hC, hA, growAnim, growSize, firstAnim9, firstSize9, firstAnimA, firstSizeA, last9, lastC, lastA, hB -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_h9 : walkKit.head st9 (lastStill walkKit.downs) waiting (walkKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem walk_hC : walkKit.head stC (lastStill walkKit.downs) waiting (walkKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem walk_hA : walkKit.head stA (lastStill walkKit.downs) waiting (walkKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem walk_growAnim : walkKit.head (stGrow due4) (lastAnim walkKit.downs) waiting (walkKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem walk_growSize : walkKit.head (stGrow ago4) (lastSize walkKit.downs) waiting (walkKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem walk_firstAnim9 : walkKit.head (stFirst 9 0xF9 due4) (lastAnim walkKit.downs) waiting (walkKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem walk_firstSize9 : walkKit.head (stFirst 9 0xF9 ago4) (lastSize walkKit.downs) waiting (walkKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem walk_firstAnimA : walkKit.head (stFirst 0xA 0xF1 due4) (lastAnim walkKit.downs) waiting (walkKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem walk_firstSizeA : walkKit.head (stFirst 0xA 0xF1 ago4) (lastSize walkKit.downs) waiting (walkKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem walk_last9 : walkKit.head (stLast 9 0xC5) (lastBack walkKit.downs) waiting (walkKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem walk_lastC : walkKit.head (stLast 0xC 0xC1) (lastBack walkKit.downs) waiting (walkKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem walk_lastA : walkKit.head (stLast 0xA 0xC9) (lastBack walkKit.downs) waiting (walkKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem walk_hB : walkKit.head stB lastDies dying walkKit.dies := ⟨headHints, by native_decide⟩

end Smb.Level.Surface
