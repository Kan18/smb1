import Smb.Level.Play.Checks
import Smb.Level.Play.HoleCut
import Smb.Level.PushTimer
import Smb.Level.Room.CalmDown

/-!
# `$723` and `$785` in normal control

The scroll handler leaves the screen alone while the scroll lock `$723` or the timer `$785` of a push is not 0. No frame of `Area.Checks` follows them. Here the frame of normal control at any
size (`h8`, `tBack`) has both held as well, but for the three places where one changes, each a cut of its own: the timers' loop (`coolJoint`) and the push (`shoveJoint`) for `$785`, and
the check for a fall below the screen (`holeJoint`) for `$723`. The grab of the pole also changes `$723`; no frame of these checks gets to it.
`Area.LockChecks` is what is run for an area; `LockWalk*` and `LockNear*` are the checks for the two areas of the surface.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Level.Room (lower lowerCases)

/-- The mode, with the two cells. -/
def lockHolds (m : Follow) : Follow := { m with held := 0x723 :: 0x785 :: m.held }
/-- The same with `$B5`, from the check for a fall below the screen on. -/
def lockEnds (m : Follow) : Follow := { m with held := 0x723 :: 0x785 :: 0xB5 :: m.held }
def lockCells : List UInt16 := 0x723 :: 0x785 :: 0xB5 :: allCells

/-! ## The two cuts -/

def coolHints : String := frameHints ++ "track 785\n"

/-- The timers' loop. -/
structure Cooled (r r' : Ram) : Prop where
  timer : r' 0x785 = lower (r 0x785)
  same : ∀ a, a < 0x800 → inRanges clockRanges a = false → r' a = r a

def coolJoint (A : Area) (hp : A.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (lowerCases 0x785) = true) : Joint A where
  cut := timersCut
  eff := Cooled
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [timersCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    refine (((Area.casesAt hp (List.mem_map.2 ⟨c.p.ram 0x785, Play.mem_allBytes _, rfl⟩) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
      (mem_flags _ (VS.sub_sound h2 hh.p)) (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha)).mono ?_
    rintro c' ⟨q, k⟩
    exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩, ⟨by simpa [VS.mem] using k _ (List.mem_singleton.2 rfl), q.same⟩,
      fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩

/-- `pushJoint`, with `$785`. -/
def shoveJoint (A : Area) (hl : A.limitsOk = true) (hf : A.pushOk = true) : Joint A where
  cut := pushCut
  eff := Push.Shoved
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    have fl := mem_flags _ (VS.sub_sound hpre hh.p)
    refine (Push.shove (S := A.spec) (V := V) (s := x.s) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp⟩ fl (by decide)
      fun m hm => Area.quiet_keep (f.mem.quiet hl) (fun a ha => hm a (by revert a; decide))).mono ?_
    rintro c' ⟨a, x', y, q, m, I, h3, _, eff⟩
    have m' : A.Mem c'.p.ram := by rw [I.ram]; exact f.mem.pushed hl hf eff.pushed
    refine ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [I.prg]; exact f.code i hi, I.nmi, ?_, m'⟩, by rw [I.ram]; exact eff, fun a ha => ?_⟩
    · refine ⟨by rw [I.regs], by rw [I.regs], rfl, rfl, rfl, by rw [I.regs]; exact flags_mem _ h3, by rw [I.regs]; exact Ins.irq h3,
        I.bad, fun d hd => ?_, m'.glob, fun _ _ => rfl⟩
      obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
      rw [I.ram, eff.1 d.1 ?_]
      · exact hh.cells d hd
      · intro h
        simp only [Push.pushed, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> rw [h] at hn <;> exact absurd hn (by decide)
    · rw [I.ram]; exact eff.1 a (by revert a; decide)

/-! ## The frame -/

section
variable {A : Area} {s0 top : Nat} (k : A.Kit s0 top) (hc : A.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (lowerCases 0x785) = true)
  (hh : A.puts holeCells = true) (h : A.loadKeeps (0x723 :: 0x785 :: 0xB5 :: loadAll) = true)
def Area.Kit.lockLoad : Joint A := loadJointIn A k.lim k.need k.fits k.loads (0x723 :: 0x785 :: 0xB5 :: loadAll) h
def Area.Kit.lockHead : List (Station A) :=
  [(.must, pauseJoint A k.lim, lockHolds waiting), (.gate, coolJoint A hc, lockHolds waiting), (.must, k.incJ, lockHolds waiting), (.each, k.moveJ, lockHolds (moving [])),
    (.opt, k.aim, lockHolds (moving [])), (.opt, k.sink, lockHolds (moving [])), (.opt, shoveJoint A k.lim k.push, lockHolds (pushed [])), (.opt, holeJoint A k.lim hh, lockEnds (pushed []))]
def Area.Kit.lockTail : List (Station A) :=
  [(.opt, hitJoint A k.lim [9, 0xA, 0xB, 0xC] k.hitL, lockEnds (foes [0x70B] small)), (.opt, hitJoint A k.lim [0xB] k.hitB, lockEnds (foes [0x70B] small)),
    (.must, k.lockLoad h, lockEnds (foes [0x70B] small))]
end

/-- What is run for an area. -/
structure Area.LockChecks {A : Area} {s0 top : Nat} (k : A.Kit s0 top) : Prop where
  cool : A.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (lowerCases 0x785) = true
  hole : A.puts holeCells = true
  keeps : A.loadKeeps (0x723 :: 0x785 :: 0xB5 :: loadAll) = true
  start : A.startOk lockCells = true
  gate : ∃ h, A.gateOk h lockCells = true
  head : ∃ h, A.tripOk h (some (0xAEF6, lastBack k.downs)) none (lockHolds waiting) (cuts2 (k.lockHead cool hole)) [gateBox st8] [] = true
  tail : ∃ h, A.tripOk h none none (lockEnds (foes [0x70B] [])) (cuts2 (k.lockTail keeps)) (lastBack k.downs) [] = true

end Smb.Level.Play
