import Smb.Level.Pipe.BlankKit

/-! # `Smb.Level.Play.Area.Checks` for `blank`: h9, hC, hA, growAnim, growSize, firstAnim9, firstSize9, firstAnimA, firstSizeA, last9, lastC, lastA, hB -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem blank_h9 : blankKit.head st9 (lastStill blankKit.downs) waiting (blankKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem blank_hC : blankKit.head stC (lastStill blankKit.downs) waiting (blankKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem blank_hA : blankKit.head stA (lastStill blankKit.downs) waiting (blankKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem blank_growAnim : blankKit.head (stGrow due4) (lastAnim blankKit.downs) waiting (blankKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem blank_growSize : blankKit.head (stGrow ago4) (lastSize blankKit.downs) waiting (blankKit.frozen waiting) := ⟨headHints, by native_decide⟩
theorem blank_firstAnim9 : blankKit.head (stFirst 9 0xF9 due4) (lastAnim blankKit.downs) waiting (blankKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem blank_firstSize9 : blankKit.head (stFirst 9 0xF9 ago4) (lastSize blankKit.downs) waiting (blankKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem blank_firstAnimA : blankKit.head (stFirst 0xA 0xF1 due4) (lastAnim blankKit.downs) waiting (blankKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem blank_firstSizeA : blankKit.head (stFirst 0xA 0xF1 ago4) (lastSize blankKit.downs) waiting (blankKit.frozen swelling) := ⟨headHints, by native_decide⟩
theorem blank_last9 : blankKit.head (stLast 9 0xC5) (lastBack blankKit.downs) waiting (blankKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem blank_lastC : blankKit.head (stLast 0xC 0xC1) (lastBack blankKit.downs) waiting (blankKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem blank_lastA : blankKit.head (stLast 0xA 0xC9) (lastBack blankKit.downs) waiting (blankKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem blank_hB : blankKit.head stB lastDies dying blankKit.dies := ⟨headHints, by native_decide⟩

end Smb.Level.Pipe
