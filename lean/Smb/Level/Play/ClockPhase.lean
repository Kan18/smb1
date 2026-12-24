import Smb.Level.Play.ClockModes

/-!
# `$77F` in the timers' loop

`phaseJointIn` is `timersJoint` for the same loop, `$8100` to `$8119`, for any area, and says what it does to `$77F`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- `dec $77F; bpl`, else `$14`. -/
def phaseTick (u : UInt8) : UInt8 := if u - 1 < 0x80 then u - 1 else 0x14
def phaseCases : List (Cells × Cells) := allBytes.map fun u => ([(0x77F, .set [u])], [(0x77F, .set [phaseTick u])])

/-- The timers go down. -/
structure Phasing (r r' : Ram) : Prop where
  phase : r' 0x77F = phaseTick (r 0x77F)
  same : ∀ a, a < 0x800 → inRanges clockRanges a = false → r' a = r a

def phaseJointIn (A : Area) {hints : String} (hp : A.casesOk hints 0x8100 0x8119 0xFC clockRanges phaseCases = true) : Joint A where
  cut := timersCut
  eff := Phasing
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [timersCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    refine (Area.cases hp (List.mem_map.2 ⟨c.p.ram 0x77F, mem_allBytes _, rfl⟩)
      ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p))
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem).mono ?_
    rintro c' ⟨q, post⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩, ⟨?_, q.same⟩,
      fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
    simpa [VS.mem] using post _ (List.mem_singleton.2 rfl)

end Smb.Level.Play
