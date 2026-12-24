import Smb.Bound.Opening33Step
import Smb.Routine.Scroll

/-! The extra five cells needed beyond SpeedLink.hc, including their
canonicalization, timer and collision footprints. -/
namespace Smb.Bound.Opening33
open Smb.Model.Play Smb.Model.Game Smb.Sim SpeedLink SpeedPlay SurfaceTiming

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem canon_x {r : Ram} {v : Game} (cg : v.ram = canon r)
    (mode : r 0x770 = 1) (task : r 0x772 = 3) : readX (toRam v) = readX r := by
  unfold readX
  congr 1 <;> apply toRam_eq_of_canon cg <;> simp only [track,mode,task] <;> rfl

theorem shell_x (r : Ram) (a b : UInt8) :
    readX (timersApply (afterPause r a b)) = readX r := by
  have tm (z : Ram) : readX (timersApply z) = readX z := by
    cases h : z 0x776 &&& 1 != 0 <;> cases k : (z 0x747 != 0 && z 0x747 - 1 != 0) <;>
      simp only [readX,timersApply,h,k,Bool.cond_false,Bool.cond_true] <;> rfl
  rw [tm]
  simp (config := {decide := true}) [readX,afterPause,pauseSt,pauseApply,Ram.set]

theorem source_x (r : Ram) (a b : UInt8) :
    readX (source (controlRam r a b)) = readX r := by
  refine Eq.trans ?_ (shell_x r a b)
  unfold controlRam
  generalize timersApply (afterPause r a b) = z
  unfold source jumpApply
  split <;> simp (config := {decide := true}) [readX,ctrlInApply,crouchApply,coreApply,
    Ram.set]

def stopped (x : X) (v : UInt8) : X :=
  {x with v, md := bif x.v != 0 then (bif x.v &&& 0x80 == 0 then 1 else 2) else x.md}

theorem end_x (q : Ram) :
    readX (normalEnd q) = stopped (readX (raw (source q))) (normalEnd q 0x57) := by
  let m := raw (source q)
  have keep (i : UInt16) (hi : i ∈ ([0x705,0x33,0x45,0x700,0x703] : List UInt16)) :
      normalEnd q i = ctrl2Apply m i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    all_goals
      simp (config := {decide := true}) (disch := decide) only [normalEnd,engIdleApply,Ram.set,
        ite_false,gfxApply_keep,relApply,holeApply,bgcApply_keep]
      unfold preProbe scrollApply
      simp (config := {decide := true}) (disch := decide) only [relApply,Smb.Routine.scrollRam_frame]
      rfl
  unfold readX stopped
  rw [keep 0x705 (by decide),keep 0x33 (by decide),keep 0x45 (by decide),
      keep 0x700 (by decide),keep 0x703 (by decide)]
  rfl

theorem stopped_ok (x : X) (v : UInt8) (stop : v = x.v ∨ v = 0) :
    let y := stopped x v
    (0 < forward y.v → y.md = 1) ∧ mag y.v ≤ mag x.v ∧
    credit y ≤ credit x ∧ (forward x.v = 0 → credit y = 559) := by
  cases x
  simp only [stopped,forward,credit,mag,bne] at *
  bv_decide

#print axioms source_x
#print axioms end_x
#print axioms stopped_ok
end Smb.Bound.Opening33
