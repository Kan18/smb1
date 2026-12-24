import Smb.Model.Game.RelStepInputs
import Smb.Model.Game.RelStepPaused
import Smb.Sim.Leaf.BootOk
import Smb.Sim.RealHandlerBody
import Smb.Model.Game.ExtLinks

namespace Smb.Model.Game
open Smb.Plan Smb.Sim

/-- Only open ROM row implementations and the parser event remain parameters.
Entry acceptance uses the checked demo tables and the handler entry certificate. -/
def certifiedModel (w : WideRows) : RelModel := relModel w Leaf.Ok.HandlerEntryOk

theorem certified_start (w : WideRows) {c : Plan.Core} (h : Smb.Boot.Start c) :
    (certifiedModel w).Ok c ∧ ∃ g, (certifiedModel w).Abs c g ∧ (certifiedModel w).Init g :=
  Leaf.Ok.initial_description_ok h

/-- Discharge the extension-to-machine branch implications for the actual
handler's block rows, for any strengthening of the game invariant. -/
theorem handler_links (w : WideRows) {I : Ext → Smb.Model.Play.Ram → Prop}
    (he : ∀ e r, I e r → ExtRel r e) : LinksW I w.handler where
  blockMT e r h hm ht test := blockMT_link (he e r h) (by simp [playPhase,hm,ht]) test
  blockObj e r h hm ht test := blockObj_link (he e r h) (by simp [playPhase,hm,ht]) test

/-- While the pause debounce timer is running, either controller may supply any
byte. Every actual wide-handler tail outcome returns with a one-frame model edge. -/
theorem paused_tail_closure {δ : Type} [Device δ] (t : Mach δ) (w : WideRows)
    {c : Plan.Core} {g : Game} (hg : Abs c g) (mode : c.p.ram 0x770 = 1)
    (task : c.p.ram 0x772 = 3) (pausedNow : paused c.p.ram = true) (timer : c.p.ram 0x777 ≠ 0)
    {I : Ext → Smb.Model.Play.Ram → Prop} (he : ∀ e r, I e r → ExtRel r e)
    (tail : RealHandler.TailOut w.handler.full I g.ext c.p.ram t.core)
    (saved : ChainCase.SavedFrame t.p.ram) :
    t.Done 5 ∧ ∃ g' b, (certifiedModel w).Abs (enterCore (Mach.run 5 t).core) g' ∧
      Outcome.next g' 1 ∈ (certifiedModel w).step g b := by
  obtain ⟨j,k,o,ho,st⟩ := tail
  have pause : paused (afterPause c.p.ram j k) = true := by
    simpa [paused,afterPause,pauseSt,Smb.Model.Play.pauseApply,Smb.Model.Play.pauseOn,
      Smb.Model.Play.Ram.set,mode,task,timer] using pausedNow
  obtain ⟨done_,g',b,ha,hn⟩ := paused_stage_next t hg pause ho st (he _ _) saved
  refine ⟨done_,g',b,ha,?_⟩
  change Outcome.next g' 1 ∈ relStep w g b
  simpa [cost,task] using hn

#print axioms paused_tail_closure
#print axioms handler_links
#print axioms certified_start
end Smb.Model.Game
