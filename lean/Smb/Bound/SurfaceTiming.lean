import Smb.Bound.SpeedPlay
import Smb.Bound.ExitCrossing
import Smb.Movement.LaunchCheck

/-! Surface contact is measured at the side probe, before the pole snap.
The path accounting follows the old LocalBound.HorizontalDistance argument.
The concrete moving constructor below uses the RAM controller and scroll
functions. Collision and rendering have separate completion conditions. -/
namespace Smb.Bound.SurfaceTiming
open Smb.Model.Play Smb.Sim SpeedLink SpeedPlay

def preProbe (r : Ram) :=
  relApply (scrollApply (ctrl2Apply (mvConc (physicsApply (crouchApply (ctrlInApply r))))))

/-- Completion on the ordinary no-push row. Rendering either records relative
X or takes the even-frame blink skip. Nothing constrains non-horizontal RAM. -/
def renderHC (a : HC) (skip : Bool) := {a with p755 := if skip then a.p755 else a.D.toUInt8}

private theorem renderStep (a : HC) (sp : UInt8) (td lk zs skip : Bool) :
    renderHC (stepC a .move sp td lk zs 0 true) skip = stepC a .move sp td lk zs 0 skip := by
  cases a
  simp only [renderHC,stepC,HC.D,HC.P,HC.L,pos16,HC.mk.injEq]
  bv_decide

theorem controllerStep {r pausedRam core next : Ram} (p : hc pausedRam = hc r)
    (unpaused : pausedRam 0x776 &&& 1 = 0) (timed : hc core = hc (timersApply pausedRam))
    (spring : core 0x70E = 0) (j : J r) (skip : Bool)
    (parity : skip = true → r 0x09 &&& 1 = 0)
    (finish : hc next = renderHC (hc (preProbe core)) skip) : HStepK .move r next := by
  have hj := j
  simp only [J,jc,Bool.and_eq_true,beq_iff_eq] at hj
  have hs : speedOk (r 0x57) = true := by simp only [hc] at hj; simp only [hj]
  have plat : r 0x3A1 = 0 := by simp only [hc] at hj; simp only [hj]
  obtain ⟨speed,zs,eq⟩ := play_concrete r pausedRam core p unpaused timed spring hs plat
  let m := mvConc (physicsApply (crouchApply (ctrlInApply core)))
  refine ⟨m 0x57,tdecOf pausedRam,!(ctrl2Apply m 0x723 == 0),zs,0,skip,speed,parity,?_⟩
  rw [finish,show hc (preProbe core) = _ from eq,renderStep]

/-- Each constructor costs one run or more. HStepK includes both screen
clamps and the two signed one-pixel ImpedePlayerMove alternatives. -/
inductive Row (r t : Ram) : Prop
  | controller (p q : Ram) (skip : Bool) (shell : hc p = hc r)
      (unpaused : p 0x776 &&& 1 = 0) (timed : hc q = hc (timersApply p))
      (spring : q 0x70E = 0) (blink : skip = true → r 0x09 &&& 1 = 0)
      (finish : hc t = renderHC (hc (preProbe q)) skip)
  | collision (k : Kind) (actual : HStepK k r t)
  | idle (same : hc t = hc r)

theorem row_bound {r t : Ram} (row : Row r t) (j : J r) (world : leftL r < 0xFF00) :
    phi t ≤ phi r + 640 ∧ J t := by
  cases row with
  | controller p q skip shell np tm spring blink finish =>
    exact hstep_kind j world (controllerStep shell np tm spring j skip blink finish)
  | collision k h => exact hstep_ok j world ⟨k,h⟩
  | idle h => simpa only [phi,J,h] using And.intro (Nat.le_add_right (phi r) 640) j

attribute [local irreducible] phi J hc

theorem path_bound (r : Nat → Ram) (n : Nat) (j : J (r 0))
    (rows : ∀ i < n, Row (r i) (r (i+1)) ∧ leftL (r i) < 0xFF00) :
    phi (r n) ≤ phi (r 0) + 640*n ∧ J (r n) := by
  induction n with
  | zero => exact ⟨by simp,j⟩
  | succ n ih =>
    obtain ⟨old,inv⟩ := ih (fun i hi => rows i (by omega))
    obtain ⟨step,region⟩ := rows n (by omega)
    obtain ⟨advance,inv'⟩ := row_bound step inv region
    exact ⟨Nat.le_trans advance (by simpa only [Nat.mul_succ,Nat.add_assoc] using Nat.add_le_add_right old 640),inv'⟩

/-- The side probe reads absolute metatile column 198 with one of the
ROM's horizontal offsets. The RAM is observed before entering the pole script. -/
def PoleProbe (r : Ram) := ∃ d : UInt8, d ≤ 13 ∧ (pixP r + d.toUInt16) >>> 4 = 198

private theorem column_floor (x l : UInt16) (sub d : UInt8) (small : d ≤ 13)
    (col : (x+d.toUInt16) >>> 4 = 198) :
    (807680 : UInt32) ≤ (if x-l < 0x8000 then x.toUInt32 <<< 8 ||| sub.toUInt32 else l.toUInt32 <<< 8) := by
  bv_decide

theorem probe_floor {r : Ram} (hit : PoleProbe r) : 807680 ≤ phi r := by
  obtain ⟨d,small,col⟩ := hit
  unfold phi
  exact column_floor _ _ _ _ small col

/-- A shadow render at the pre-contact position costs no displacement.
This lets the last moving run use the cap even when the actual grab snaps X. -/
theorem final_move {r p q : Ram} (shell : hc p = hc r) (active : p 0x776 &&& 1 = 0)
    (timed : hc q = hc (timersApply p)) (spring : q 0x70E = 0)
    (inv : J r) (world : leftL r < 0xFF00) : phi (preProbe q) ≤ phi r + 640 := by
  let u := preProbe q
  let y := Ram.set u 0x755 (hc u).D.toUInt8
  have upd : hc y = renderHC (hc u) false := by unfold y renderHC hc; rfl
  have step := controllerStep shell active timed spring inv false (by simp) upd
  have pos : phi y = phi u := by unfold phi phi32 hc; rfl
  exact pos ▸ (hstep_kind inv world step).1

/-- Earlier normal updates may take either wall push or a clamp. The last
observation is before collision, rendering, and any pole-position snap. -/
theorem pole_runs (r : Nat → Ram) (n : Nat) (p q : Ram)
    (start : phi (r 0) = 10240) (inv : J (r 0))
    (rows : ∀ i < n, Row (r i) (r (i+1)) ∧ leftL (r i) < 0xFF00)
    (shell : hc p = hc (r n)) (active : p 0x776 &&& 1 = 0)
    (timed : hc q = hc (timersApply p)) (spring : q 0x70E = 0) (world : leftL (r n) < 0xFF00)
    (pole : PoleProbe (preProbe q)) : 1246 ≤ n+1 := by
  obtain ⟨cap,j⟩ := path_bound r n inv rows
  have last := final_move shell active timed spring j world
  have hit := probe_floor pole
  rw [start] at cap
  omega

#print axioms pole_runs
end Smb.Bound.SurfaceTiming
