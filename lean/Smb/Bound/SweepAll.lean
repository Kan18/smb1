import Smb.Bound.SweepFence
import Smb.Bound.SweepBatch016
import Smb.Bound.SweepBatch032
import Smb.Bound.SweepBatch048
import Smb.Bound.SweepBatch064
import Smb.Bound.SweepBatch080
import Smb.Bound.SweepBatch096
import Smb.Bound.SweepBatch112
import Smb.Bound.SweepBatch128
import Smb.Bound.SweepBatch144
import Smb.Bound.SweepBatch161
import Smb.Bound.SweepBatch162
import Smb.Bound.SweepBatch163

/-! The cartridge prefix checked in independent, composable blocks. -/
namespace Smb.Bound.Sweep.Batches
open Smb.Plan Smb.Level Smb.Level.Pipe Smb.Goal

theorem seg016 : Segment NotControllable initialLayer at016 16 :=
  segment_of_check (ord := pins) preControl_sound check016

theorem land016 : Fence NotControllable initialLayer at016 16 :=
  fence_of_check (ord := pins) preControl_sound check016

theorem seg032 : Segment NotControllable at016 at032 16 :=
  segment_of_check (ord := pins) preControl_sound check032

theorem land032 : Fence NotControllable at016 at032 16 :=
  fence_of_check (ord := pins) preControl_sound check032

theorem seg048 : Segment NotControllable at032 at048 16 :=
  segment_of_check (ord := pins) preControl_sound check048

theorem land048 : Fence NotControllable at032 at048 16 :=
  fence_of_check (ord := pins) preControl_sound check048

theorem seg064 : Segment NotControllable at048 at064 16 :=
  segment_of_check (ord := pins) preControl_sound check064

theorem land064 : Fence NotControllable at048 at064 16 :=
  fence_of_check (ord := pins) preControl_sound check064

theorem seg080 : Segment NotControllable at064 at080 16 :=
  segment_of_check (ord := pins) preControl_sound check080

theorem land080 : Fence NotControllable at064 at080 16 :=
  fence_of_check (ord := pins) preControl_sound check080

theorem seg096 : Segment NotControllable at080 at096 16 :=
  segment_of_check (ord := pins) preControl_sound check096

theorem land096 : Fence NotControllable at080 at096 16 :=
  fence_of_check (ord := pins) preControl_sound check096

theorem seg112 : Segment NotControllable at096 at112 16 :=
  segment_of_check (ord := pins) preControl_sound check112

theorem land112 : Fence NotControllable at096 at112 16 :=
  fence_of_check (ord := pins) preControl_sound check112

theorem seg128 : Segment NotControllable at112 at128 16 :=
  segment_of_check (ord := pins) preControl_sound check128

theorem land128 : Fence NotControllable at112 at128 16 :=
  fence_of_check (ord := pins) preControl_sound check128

theorem seg144 : Segment NotControllable at128 at144 16 :=
  segment_of_check (ord := pins) preControl_sound check144

theorem land144 : Fence NotControllable at128 at144 16 :=
  fence_of_check (ord := pins) preControl_sound check144

theorem seg161 : Segment NotControllable at144 at161 17 :=
  segment_of_check (ord := pins) preControl_sound check161

theorem land161 : Fence NotControllable at144 at161 17 :=
  fence_of_check (ord := pins) preControl_sound check161

theorem seg162 : Segment NotControllable at161 at162 1 :=
  segment_of_check (ord := phased) preControl_sound check162

theorem land162 : Fence NotControllable at161 at162 1 :=
  fence_of_check (ord := phased) preControl_sound check162

theorem seg163 : Segment NotControllable at162 at163 1 :=
  segment_of_check (ord := phased) preControl_sound check163

theorem land163 : Fence NotControllable at162 at163 1 :=
  fence_of_check (ord := phased) preControl_sound check163

theorem total : Segment NotControllable initialLayer at163 163 :=
  (((((((((((seg016).comp seg032).comp seg048).comp seg064).comp seg080).comp seg096).comp seg112).comp seg128).comp seg144).comp seg161).comp seg162).comp seg163

theorem landTotal : Fence NotControllable initialLayer at163 163 :=
  (((((((((((land016).comp land032).comp land048).comp land064).comp land080).comp land096).comp land112).comp land128).comp land144).comp land161).comp land162).comp land163

theorem exact_control {c d : Plan.Core} {k : Nat} {E : Cls}
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d)
    (early : k ≤ 163) (hit : control d.p.ram) :
    k = 163 ∧ Admitted at163.ready d :=
  landTotal.equality_case boot path early hit

theorem handoff (deadline : Nat) :
    Leg pipeSpec deadline (Seed initialLayer) (Mature at163 163) :=
  landTotal.leg (by decide) pipeSpec (fun _ z => z) deadline

theorem no_control {c d : Plan.Core} {k : Nat} {E : Cls}
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d) (hit : control d.p.ram) :
    163 ≤ k := total.before_control boot path hit

theorem pipe : pipeSpec.Bound 196 :=
  total.bound pipeSpec (fun _ z => z)

theorem exitBound : CpuCleanBound 196 :=
  (bound_oneOne _).mp (Pipe.Bound.oneOne pipe)

theorem every_input (l : List UInt8) (short : l.length < 196) :
    left (NES.runFrames l initial) = false ∧
    pipeRam (ramOf (NES.runFrames l initial)) = false ∧ cpuFault l = false := by
  obtain ⟨q,f⟩ := total.bound every (fun _ z => z) l short (every_run l initial)
  obtain ⟨x,y⟩ := Bool.or_eq_false_iff.mp q
  exact ⟨x,y,f⟩

#print axioms every_input
#print axioms exitBound
#print axioms no_control
#print axioms exact_control
#print axioms handoff
end Smb.Bound.Sweep.Batches
