import Smb.Sim.RoutOneTwo

/-!
Nested AutoControlPlayer calls. Stage.frameS hardcodes the main call chain,
so keep the nested return frame explicit. Compose backwards from the
continuation because the nested RTS target is not a Bnd.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play

structure ShiftStage (Inv : Ram → Prop) (r : Ram) (pc : UInt16) (sp : UInt8)
    (stk : Ram → Prop) (c : Plan.Core) : Prop where
  here : At pc sp c
  agree : AgreeM c.p.ram r
  inv : Inv c.p.ram
  frm : stk c.p.ram

def ShiftCtrl (Inv : Ram → Prop) (F : Fns) (sp : UInt8) (stk : Ram → Prop)
    (ret : UInt16) (outStk : Ram → Prop) : Prop :=
  ∀ (r : Ram) (Q : Plan.Core → Prop),
    RunC (ShiftStage Inv (ctrlPart F r) ret (sp+2) outStk) [ret,0xAEF6] 0xAEF6 Q →
    RunC (ShiftStage Inv r 0xB0E9 sp stk) VC 0xAEF6 Q

end Smb.Sim
