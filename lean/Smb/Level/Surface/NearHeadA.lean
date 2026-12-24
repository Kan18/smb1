import Smb.Level.Surface.NearKit

/-! # `Smb.Level.Play.Area.Checks` for `near`: h9, hC, hA, growAnim, growSize, firstAnim9, firstSize9, firstAnimA, firstSizeA, last9, lastC, lastA, hB -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_h9 : nearKit.head st9 (lastStill nearKit.downs) waiting (nearKit.frozen waiting) := ⟨nearHints, by native_decide⟩
theorem near_hC : nearKit.head stC (lastStill nearKit.downs) waiting (nearKit.frozen waiting) := ⟨nearHints, by native_decide⟩
theorem near_hA : nearKit.head stA (lastStill nearKit.downs) waiting (nearKit.frozen waiting) := ⟨nearHints, by native_decide⟩
theorem near_growAnim : nearKit.head (stGrow due4) (lastAnim nearKit.downs) waiting (nearKit.frozen waiting) := ⟨nearHints, by native_decide⟩
theorem near_growSize : nearKit.head (stGrow ago4) (lastSize nearKit.downs) waiting (nearKit.frozen waiting) := ⟨nearHints, by native_decide⟩
theorem near_firstAnim9 : nearKit.head (stFirst 9 0xF9 due4) (lastAnim nearKit.downs) waiting (nearKit.frozen swelling) := ⟨nearHints, by native_decide⟩
theorem near_firstSize9 : nearKit.head (stFirst 9 0xF9 ago4) (lastSize nearKit.downs) waiting (nearKit.frozen swelling) := ⟨nearHints, by native_decide⟩
theorem near_firstAnimA : nearKit.head (stFirst 0xA 0xF1 due4) (lastAnim nearKit.downs) waiting (nearKit.frozen swelling) := ⟨nearHints, by native_decide⟩
theorem near_firstSizeA : nearKit.head (stFirst 0xA 0xF1 ago4) (lastSize nearKit.downs) waiting (nearKit.frozen swelling) := ⟨nearHints, by native_decide⟩
theorem near_last9 : nearKit.head (stLast 9 0xC5) (lastBack nearKit.downs) waiting (nearKit.frozen waking) := ⟨nearHints, by native_decide⟩
theorem near_lastC : nearKit.head (stLast 0xC 0xC1) (lastBack nearKit.downs) waiting (nearKit.frozen waking) := ⟨nearHints, by native_decide⟩
theorem near_lastA : nearKit.head (stLast 0xA 0xC9) (lastBack nearKit.downs) waiting (nearKit.frozen waking) := ⟨nearHints, by native_decide⟩
theorem near_hB : nearKit.head stB lastDies dying nearKit.dies := ⟨nearHints, by native_decide⟩

end Smb.Level.Surface
