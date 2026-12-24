import Smb.Exec.Play.Step
import Smb.Exec.Game.Step
/-!
# The wide step against the narrow step

* `playStepW_ofO`: `FnsW.ofO F` reproduces `playStep F`.
* `full_ofO` / `playStepW_narrow`: the wide model whose four wide branches are the narrow ones (tests on `E` true) is the narrow full model.
  This is the form `HandlerRun` uses: `Fns0W.full G` is proved by a case split at each site, the narrow
  branch being the narrow proved row; no hypothesis on intermediate RAMs is needed.
* `playStepW_G`: `FnsW.ofG F` reproduces `playStepG F` (fireball `[(r, e)]`).
-/
namespace Smb.Sim
open Smb.Model.Play

theorem tailEngW_ofO {E : Type} (F : FnsO E) : tailEngW (FnsW.ofO F) = tailEng F := by
  funext o
  simp only [tailEngW, tailEng, engineOutW, engineOut, FnsW.ofO, enginePre, enginePost, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem playStepW_ofO {E : Type} (F : FnsO E) (j₁ j₂ : UInt8) (e : E) (r : Ram) :
    playStepW (FnsW.ofO F) j₁ j₂ e r = playStep F j₁ j₂ e r := by
  simp only [playStepW, playStep, tailOutW, tailOut, coreOutW, coreOut, routOutW, routOut, tailEngW_ofO,
    ctrlPreW, ctrlPart]
  rfl

theorem full_ofO {E : Type} (G : Fns0O E) : (Fns0W.ofO G).full = FnsW.ofO G.full := by
  simp only [Fns0W.full, Fns0W.ofO, FnsW.ofO, Fns0O.full, ite_self]

/-- **`playStepW_narrow`**: with the wide branches equal to the narrow ones, the wide step is the narrow step. -/
theorem playStepW_narrow {E : Type} (G : Fns0O E) (j₁ j₂ : UInt8) (e : E) (r : Ram) :
    playStepW (Fns0W.ofO G).full j₁ j₂ e r = playStep G.full j₁ j₂ e r := by
  rw [full_ofO, playStepW_ofO]

/-- `FnsG` as a wide instance. -/
def FnsW.ofG {E : Type} (F : Smb.Exec.Game.FnsG E) : FnsW E :=
  { d := F.o.d, other := F.o.other, rout := F.o.rout, enemies := F.o.enemies, fireball := fun e r => [(r, e)],
    blockMT := F.blockMT, blockObj := F.o.blockObj, flag := F.flag, ctrlE := F.ctrlE,
    engEndE := F.engEndE }

theorem tailEngW_G {E : Type} (F : Smb.Exec.Game.FnsG E) : tailEngW (FnsW.ofG F) = Smb.Exec.Game.tailEngG F := by
  funext o
  simp only [tailEngW, Smb.Exec.Game.tailEngG, engineOutW, Smb.Exec.Game.engineOutG, FnsW.ofG,
    Smb.Exec.Game.enginePreG, Smb.Exec.Game.enginePostMid, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem playStepW_G {E : Type} (F : Smb.Exec.Game.FnsG E) (j₁ j₂ : UInt8) (e : E) (r : Ram) :
    playStepW (FnsW.ofG F) j₁ j₂ e r = Smb.Exec.Game.playStepG F j₁ j₂ e r := by
  simp only [playStepW, Smb.Exec.Game.playStepG, tailOutW, Smb.Exec.Game.tailOutG, coreOutW,
    Smb.Exec.Game.coreOutG, routOutW, Smb.Exec.Game.routOutG, tailEngW_G, ctrlPreW, Smb.Exec.Game.ctrlPre]
  rfl

#print axioms playStepW_narrow
#print axioms playStepW_ofO
#print axioms playStepW_G

end Smb.Sim
