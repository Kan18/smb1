import Smb.Model.Game.RoomContactCases
import Smb.Model.Game.RoomContactFallback

/-! 1-1 specialization of the map-independent collision observations. -/
namespace Smb.Model.Game.RoomContact
open Smb Smb.Sim Smb.Sim.Bgc Smb.Model.Play Smb.Movement Smb.Routine.BonusBG
open Smb.Goal.BonusFaithDP BonusFoot
open BonusCoinLink (tR bufMapOf projections_agree)
open BonusFrame (Collision)
set_option maxRecDepth 12000

theorem Effect.collision {r out : Ram} {down : Bool} (e : Effect r out down)
    (h : Start r) (room : RoomBuf (bufMapOf r)) : Collision r out down := by
  rcases e.buffer with ⟨quiet,map⟩ | ⟨v,pick,res⟩
  · refine ⟨e.motion,?_,?_⟩
    · rw [map]; exact coinMono_refl _
    · intro c take
      rw [no_selection h room quiet] at take
      contradiction
  · obtain ⟨mono,gone⟩ := coin_posts h pick res
    exact ⟨e.motion,mono,gone⟩

theorem returned {P : Ram} (image : PrgEq P BonusHead.rom) {r : Ram} (h : Start r)
    (spring : r 0x70E = 0) (speed : r 0x57 ≠ 128) (room : RoomBuf (bufMapOf r))
    {down : Bool} (nf : (collideF (bufMapOf r) down (tR r)).evt ≠ 1)
    (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    let v := BonusHead.run r a x y p cyc 2000 P
    v.regs.pc = 0xB15D ∧ v.bad = false ∧ v.regs.s = 0xF7 ∧ Collision r v.ram down := by
  obtain ⟨pc,bad,sp,e⟩ := returned_supported image h spring speed (room_supported room _) nf a x y p cyc irq
  exact ⟨pc,bad,sp,e.collision h room⟩

private theorem transport {r a b : Ram} {down : Bool} (c : Collision r a down)
    (motion : tR b = tR a) (map : bufMapOf b = bufMapOf a) : Collision r b down := by
  refine ⟨motion.trans c.motion,?_,?_⟩
  · rw [map]; exact c.mono
  · rw [map]; exact c.gone

theorem model_of_return (G : Fns0) {r : Ram} (small : r 0x754 = 1) (play : inPlay r = true)
    (engine : r 0x0E = 8) (link : Fallback G r) {down : Bool}
    (c : Collision r (BonusHead.applyHead r 2000) down) :
    let out := G.full.bgc r
    Collision r out down ∧ out 0x0A = r 0x0A ∧ inPlay out = true ∧ out 0x0E = 8 := by
  obtain ⟨mv,map,rest⟩ := model_observations G small play engine link
  exact ⟨transport c mv map,rest⟩

/-- Instantiate r at SurfaceTiming.preProbe q. No separate probe, landing,
or coin-selection assumptions are needed. -/
theorem model_nonfire (G : Fns0) {r : Ram} (h : Start r) (spring : r 0x70E = 0)
    (speed : r 0x57 ≠ 128) (room : RoomBuf (bufMapOf r)) (play : inPlay r = true)
    (link : Fallback G r) {down : Bool} (nf : (collideF (bufMapOf r) down (tR r)).evt ≠ 1) :
    let out := G.full.bgc r
    Collision r out down ∧ out 0x0A = r 0x0A ∧ inPlay out = true ∧ out 0x0E = 8 := by
  obtain ⟨effect,rest⟩ := model_supported G h spring speed (room_supported room _) play link nf
  exact ⟨effect.collision h room,rest⟩

/- Compare the head cartridge cells to the already certified withHead row.
This is the same observation argument as BonusHeadStage.observed_agree. -/
private theorem head_post (G : Fns0) {r out : Ram} (h : BonusHead.HeadRoom r)
    (cells : BonusHead.Cells r out) (down : Bool) : Collision r out down := by
  have model := (BonusHead.faithful G r h).1
  obtain ⟨motion,mono,gone⟩ := Bound.BonusRoomLink.head_successor G
    (show AgreeM r r from fun _ _ => rfl) h down
  apply transport (a := (BonusHead.withHead G).full.bgc r) ⟨motion,mono,gone⟩
  · exact cells.1.trans model.1.symm
  · apply BonusCoinLink.bufMapOf_congr
    intro i lo hi
    have buf : Routine.BonusHandleCoin.inBuf i = true := by
      unfold Routine.BonusHandleCoin.inBuf
      rw [decide_eq_true lo,decide_eq_true hi]; rfl
    rw [cells.2 i buf,model.2 i buf]

/-- Head coins terminate before the foot check, even with other probes on coins. -/
theorem model_head (G : Fns0) {r : Ram} (h : BonusHead.HeadRoom r)
    (play : inPlay r = true) (link : Fallback G r) (down : Bool) :
    let out := G.full.bgc r
    Collision r out down ∧ out 0x0A = r 0x0A ∧ inPlay out = true ∧ out 0x0E = 8 :=
  by
    obtain ⟨cells,rest⟩ := model_head_cells G h play link
    exact ⟨head_post G h cells down,rest⟩

#print axioms model_head

open Smb.Plan Smb.Hardware

theorem nonfire {δ : Type} [Device δ] (t : Mach δ) {inv r} (st : Stage inv r 0xB15A 0xF7 t.core)
    (h : Start t.p.ram) (spring : t.p.ram 0x70E = 0) (speed : t.p.ram 0x57 ≠ 128)
    (room : RoomBuf (bufMapOf r)) {down : Bool} (nf : (collideF (bufMapOf r) down (tR r)).evt ≠ 1)
    (k : Nat) (before : ∀ j, j < k → pcAt t j ≠ 0xB15D) (arrived : pcAt t k = 0xB15D) :
    Collision r (Mach.run k t).p.ram down := by
  obtain ⟨map,motion⟩ := projections_agree st.agree
  rw [←map] at room
  rw [←map,←motion] at nf
  have effect := nonfire_supported t st h spring speed (room_supported room _) nf k before arrived
  obtain ⟨mv,mono,gone⟩ := effect.collision h room
  constructor <;> first | rw [←map,←motion]; assumption | rw [←map]; assumption

#print axioms returned
#print axioms model_nonfire
#print axioms nonfire
end Smb.Model.Game.RoomContact
