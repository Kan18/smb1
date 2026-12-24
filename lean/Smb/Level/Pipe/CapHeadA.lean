import Smb.Level.Pipe.CapKit

/-! # `Smb.Level.Play.Area.Checks` for `cap`: h9, hC, hA, growAnim, growSize, firstAnim9, firstSize9, firstAnimA, firstSizeA, last9, lastC, lastA, hB -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cap_h9 : capKit.head st9 (lastStill capKit.downs) waiting (capKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem cap_hC : capKit.head stC (lastStill capKit.downs) waiting (capKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem cap_hA : capKit.head stA (lastStill capKit.downs) waiting (capKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem cap_growAnim : capKit.head (stGrow due4) (lastAnim capKit.downs) waiting (capKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem cap_growSize : capKit.head (stGrow ago4) (lastSize capKit.downs) waiting (capKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem cap_firstAnim9 : capKit.head (stFirst 9 0xF9 due4) (lastAnim capKit.downs) waiting (capKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem cap_firstSize9 : capKit.head (stFirst 9 0xF9 ago4) (lastSize capKit.downs) waiting (capKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem cap_firstAnimA : capKit.head (stFirst 0xA 0xF1 due4) (lastAnim capKit.downs) waiting (capKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem cap_firstSizeA : capKit.head (stFirst 0xA 0xF1 ago4) (lastSize capKit.downs) waiting (capKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem cap_last9 : capKit.head (stLast 9 0xC5) (lastBack capKit.downs) waiting (capKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem cap_lastC : capKit.head (stLast 0xC 0xC1) (lastBack capKit.downs) waiting (capKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem cap_lastA : capKit.head (stLast 0xA 0xC9) (lastBack capKit.downs) waiting (capKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem cap_hB : capKit.head stB lastDies dying capKit.dies := ⟨headHints, by native_decide⟩

end Smb.Level.Pipe
