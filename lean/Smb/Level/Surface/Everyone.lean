import Smb.Level.Surface.TenLeg
import Smb.Level.Surface.WideOthers
import Smb.Level.Surface.LateGrab

/-!
# 1943 from one class

`bound_of_common`: the bound follows from

* `X`, a class that every tick keeps from the exit pipe to the pole (`CarriedOn X`), for a Mario of any size;
* what it says in normal control (`Gives X F`) and in the first ten moves of small Mario (`Takes F`);
* `Costly X`: any grab costs 124 frames (`HoldW 124`), or it comes late enough (`Paid`), before charge 1416.

Nobody gets over the pole, so no grab on its right side is asked for.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit
open Smb.Level.Surface.Home (Hold HoldW holds_door)

variable {X F : Smb.Level.Cls} {q : Nat} {c c' : Plan.Core}

/-- **What a grab costs**, for a Mario of any size: 124 frames, or it comes late enough. -/
def Costly (X : Smb.Level.Cls) : Prop :=
  ∀ {q c c'}, q < 1416 → X q c → X (q + 1) c' → Moded c.p.ram → Tick oneOne c 1 c' → Clocks 0 10000 0 (q + 1) c' → (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) → HoldW 124 (q + 1) c' ∨ Paid (q + 1) c'

/-- Small Mario behind the tenth move. -/
def Ten (X : Smb.Level.Cls) (d : Nat) : Smb.Level.Cls := fun q c => 10 ≤ d ∧ X q c
/-- Everyone else, `j` charges on. -/
def Others (X : Smb.Level.Cls) (j : Nat) : Smb.Level.Cls := fun q c => OpenBy j q c ∧ X q c

theorem Moded.goes (h : Moded c.p.ram) (A : CarriedOn X) (x : X q c) (t : Tick oneOne c 1 c') : X (q + 1) c' := A.next x h.idle.2.2 t

theorem Nearing.moded (h : Nearing q c) : Moded c.p.ram := .inl h.calm.engine

/-- **What `bound_1943_of_ends` asks, from the class.** -/
theorem ends_of_common (A : CarriedOn X) (G : Gives X F) (Tk : Takes F) (Co : Costly X) : Ends X (Under (Together Screened)) (Ten X) (Others X) (fun k q c => Hold k q c ∨ Paid q c) (fun k q c => HoldW k q c ∨ Paid q c) where
  start N E M := (ten_start A G Tk (fun hd _ x => ⟨hd, x⟩) posed_whole (fun h => h.screened.1.right) N E M).mono (fun _ _ h => h)
    fun _ _ _ h => h.imp id fun h => h.imp (fun ⟨k, a, b⟩ => ⟨k, .inl a, b⟩) id
  stay _ n p t _ _ := ⟨p.1, n.moded.goes A p.2 t⟩
  next _ n p t _ := ⟨Nat.le_succ_of_le p.1, n.moded.goes A p.2 t⟩
  grab := by
    intro d q c c' hq n _ p t C
    have d10 : 10 ≤ d := p.1
    exact ⟨124, by omega, (Co (by omega) p.2 (n.moded.goes A p.2 t) n.moded t ⟨C.entry, C.aligned, C.untouched, C.up, by omega, C.clock, by omega⟩ C.on).imp (·.1) id⟩
  along p := p.2
  short := fun {q c} h r => ⟨(short_nearing h.1).2.roams.opens r, h.1.2.2⟩
  ripe := by
    intro d q c hq n p
    have k := n.clock
    exact ⟨⟨⟨n.entry, n.aligned, n.untouched, n.up, by omega, k, by omega⟩, n.moded⟩, p.2⟩
  stopped h x r _ := ⟨h.roams.opens r, x⟩
  late h := ⟨h.opens, h.along⟩
  costs :=
    { opens := fun h => h.1
      next := fun h _ t o => ⟨o, h.1.mode.goes A h.2 t⟩
      grab := by
        intro j q c c' h hq t C
        have x := h.1.mode.goes A h.2 t
        exact ⟨124, by omega, by omega, Co hq h.2 x h.1.mode t (C.toClocks.weaken (by decide) (by decide)) C.on⟩ }

/-- **1943 from one class.** -/
theorem bound_of_common (A : CarriedOn X) (G : Gives X F) (Tk : Takes F) (Co : Costly X) : Smb.Plan.CpuCleanBound 1943 :=
  bound_1943_of_ends A (under_counted (posed_whole.weaken fun _ => And.left)) (ends_of_common A G Tk Co) door_or_paid walks_or_paid

#print axioms bound_of_common
end Smb.Level.Surface.Wide
