import Smb.Bound.SurfaceGame
import Smb.Model.Play.BgcShape

namespace Smb.Bound.SurfaceTiming
open Smb.Model.Play Smb.Routine Smb.Model.Game Smb.Sim SpeedLink SpeedPlay

def pushCode : Option UInt8 → UInt8
  | none => 0
  | some s => if s = 1 then 1 else 2

private def push (a : HC) (i : UInt8) : HC :=
  let l := i == 1 && a.spd < 0x80
  let r := i == 2 && 0x80 ≤ a.spd-1
  let p := if l then a.P-1 else if r then a.P+1 else a.P
  {a with
    pg := (p >>> 8).toUInt8
    px := p.toUInt8
    spd := if l || r then 0 else a.spd
    t785 := if l || r then 0x10 else a.t785}

private theorem push_none (a : HC) : push a 0 = a := by
  cases a; simp only [push,HC.P,pos16,HC.mk.injEq]; bv_decide

private theorem push_some (r : Ram) (s : UInt8) :
    hc (impedeRam s r) = push (hc r) (pushCode (some s)) := by
  simp only [push,pushCode,hc,HC.P,pos16,impedeRam,impedeInto,HC.mk.injEq,bne]
  bv_decide

private theorem footprint {r u : Ram} (same : ∀ i ∈ hcAll, r i = u i) : hc r = hc u := by
  apply hc_frame; intro i hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> exact same _ (by decide)

theorem collision (r : Ram) : hc (bgcApply r) = push (hc r) (pushCode (bgcImpede r)) := by
  cases h : bgcImpede r with
  | none =>
    rw [pushCode,push_none]
    exact footprint (fun i hi => by simpa only [h] using bgc_shape r hi)
  | some s =>
    rw [← push_some]
    exact footprint (fun i hi => by simpa only [h] using bgc_shape r hi)

private theorem renderPush (a : HC) (sp i : UInt8) (td lk zs skip : Bool) :
    renderHC (push (stepC a .move sp td lk zs 0 true) i) skip =
    stepC a .move sp td lk zs i skip := by
  cases a
  simp only [renderHC,push,stepC,HC.D,HC.P,HC.L,HC.R,pos16,HC.mk.injEq]
  bv_decide

private theorem gfxRender (r : Ram) :
    hc (gfxApply (relApply r)) = renderHC (hc r) (gfxBlink (relApply r)) := by
  have low : ((hc r).D).toUInt8 = r 0x86 - r 0x71C := by change ((pos16 (r 0x6D) (r 0x86) - pos16 (r 0x71A) (r 0x71C)).toUInt8) = _; unfold pos16; bv_decide
  have slot : gfxApply (relApply r) 0x755 = if gfxBlink (relApply r) then r 0x755 else (hc r).D.toUInt8 := by
    rw [low]
    unfold gfxApply
    cases blink : gfxBlink (relApply r) <;> rfl
  simp (disch := decide) only [hc,renderHC,gfxApply_hc,slot]
  rfl

/-- Empty-loop, idle-parser completion: the ordinary BGC result, PlayerHole,
a fresh relative position for graphics, the cleared flag slot and idle parser. -/
def normalEnd (q : Ram) : Ram :=
  let x := holeApply (bgcApply (preProbe q))
  engIdleApply ((gfxApply (relApply x)).set 0x41C 0)

private theorem hole_cells (r : Ram) : hc (holeApply r) = hc r := by
  apply hc_frame
  intro i hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> simp [holeApply]

theorem normalEnd_step {r p q : Ram} (shell : hc p = hc r) (active : p 0x776 &&& 1 = 0)
    (timed : hc q = hc (timersApply p)) (spring : q 0x70E = 0) (inv : J r) :
    HStepK .move r (normalEnd q) := by
  let x := preProbe q
  let y := holeApply (bgcApply x)
  let skip := gfxBlink (relApply y)
  let m := mvConc (physicsApply (crouchApply (ctrlInApply q)))
  have hs : speedOk (r 0x57) = true ∧ r 0x3A1 = 0 := by
    simp only [J,jc,Bool.and_eq_true,beq_iff_eq,hc] at inv; simp only [inv,and_self]
  obtain ⟨speed,zs,model⟩ := play_concrete r p q shell active timed spring hs.1 hs.2
  have motion : hc x = stepC (hc r) .move (m 0x57) (tdecOf p) (!(ctrl2Apply m 0x723 == 0)) zs 0 true := model
  have g : hc (normalEnd q) = hc (gfxApply (relApply y)) := by rfl
  have hy : hc y = push (hc x) (pushCode (bgcImpede x)) := (hole_cells _).trans (collision x)
  have parity : skip = true → r 9 &&& 1 = 0 := by
    intro b
    have odd := (Bool.and_eq_true_iff.mp b).2
    change ((relApply y 9 &&& 1) != 0) = true at odd
    have tick : y 9 = r 9 + 1 := by
      have t := congrArg HC.fc (hy.trans (congrArg (fun a => push a (pushCode (bgcImpede x))) motion))
      exact t
    change ((y 9 &&& 1) != 0) = true at odd
    rw [tick] at odd
    exact (show ∀ f : UInt8, ((f+1 &&& 1) != 0) = true → f &&& 1 = 0 by intro f; simp only [bne]; bv_decide) _ odd
  refine ⟨m 0x57,tdecOf p,!(ctrl2Apply m 0x723 == 0),zs,pushCode (bgcImpede x),skip,speed,parity,?_⟩
  rw [g,gfxRender,hy,motion]
  exact renderPush .. 

#print axioms normalEnd_step
end Smb.Bound.SurfaceTiming
