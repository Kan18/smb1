import Smb.Level.Room.WideSlow
import Smb.Level.Room.RoomSearchSound

/-!
# Small Mario, first player: a frame of the search is a frame of the cartridge

`Exact f c`: his state after `f` frames of play is one of layer `f` of the search `RoomSearch`. `exact_frame`: a handler run from there leaves him
as he was (a paused frame), or takes him to layer `f + 1`, or he is too far to the left for good (`Short`).
-/
namespace Smb.Level.Room
open Smb Smb.Plan Smb.Goal Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Model.Game Smb.Movement Smb.Bound.Sweep
open Smb.Bound.RoomPaths (room_step)
open Smb.Routine.BonusMapKeep (CoinSub)
open Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Goal.BonusRoom (bonusMap bonusStart)
open Smb.Goal.BonusDP (Good good_start T0)
open Smb.Model.Game.BonusCoinLink (tR bufMapOf bufMapOf_congr cellAddr)
open Smb.Goal.BonusFaithDP (RoomBuf CoinMono CoinGone CoversM layerS startM startM_covers runFromS search_step Far)

theorem CoinSub.trans' {a b c : Map} (h : CoinSub a b) (k : CoinSub b c) : CoinSub a c := by
  intro x y hy
  rcases h x y hy with e | ⟨e1, e2⟩
  · rw [e]; exact k x y hy
  · rcases k x y hy with e | ⟨_, e⟩
    · exact .inr ⟨e ▸ e1, e2⟩
    · rw [e] at e1; exact absurd e1 (by decide)

/-- Layer `f` of the search, on the cartridge. -/
structure Exact (f : Nat) (c : Plan.Core) : Prop where
  entry : Entry calm.Between c
  small : Small c.p.ram
  map : CoinSub (bufMapOf c.p.ram) bonusMap
  high : c.p.ram 0xB5 = 1
  good : Good (tR c.p.ram)
  covers : CoversM (layerS 2 f) (tR c.p.ram) (bufMapOf c.p.ram)

theorem room_of {B : Map} (h : CoinSub B bonusMap) : RoomBuf B := (room_step h default (bonusStart)).buf

theorem speed_of {r : Ram} (h : Good (tR r)) : r 0x9F + 0x40 < 0x80 := by
  have v := h.2.2.1
  unfold BonusDP.VelInv BonusDP.velOk tR at v
  dsimp only at v
  revert v
  generalize r 0x9F = a; generalize r 0x433 = b; generalize r 0x709 = d; generalize r 0x70A = e
  bv_decide

section
attribute [local irreducible] calm roomWide tR bufMapOf Smb.Routine.BonusBG.tStepF layerS

theorem Exact.ready {f : Nat} {c : Plan.Core} (ok : runFromS 2 T0 0 (layerS 2 0) = true) (hf : f < T0) (h : Exact f c)
    (w : Roams c.p.ram) (n : nine.mem (c.p.ram 0x7F8) = true) : Ready c.p.ram := by
  refine ⟨?_, h.small, room_of h.map, speed_of h.good, fun b => (search_step (by decide) ok hf h.good h.covers _ (room_step h.map _ _)).1⟩
  simp only [calmState, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨by simp [VS.mem, w.eight], by simp [VS.mem, w.timer], by simp [VS.mem, w.size], by simp [VS.mem, h.high], n⟩

/-- `Far` of the search in the terms of `Short`. -/
theorem short_of {r : Ram} (m : roomWide.Mem r) {rem : Nat} (h : Far rem (tR r)) : Short rem (r 0x57) (pace r) := by
  obtain ⟨h1, h2⟩ := h
  have le : q32 (hc r) ≤ (tR r).pos := by
    obtain ⟨l1, l2⟩ := wide_screen m
    revert h1
    unfold tR
    simp only [q32, HC.D, HC.P, HC.L, hc, l1, l2, pos16]
    generalize r 0x6D = a; generalize r 0x86 = b; generalize r 0x400 = d
    intro h1
    bv_decide
  have e : (tR r).s.v = r 0x57 := by unfold tR; rfl
  rw [e] at h2
  have := UInt32.le_iff_toNat_le.1 le
  unfold Short pace
  omega

theorem exact_frame {f : Nat} {c : Plan.Core} (ok : runFromS 2 T0 0 (layerS 2 0) = true) (hf : f < T0) (h : Exact f c)
    (w : Roams c.p.ram) (n : nine.mem (c.p.ram 0x7F8) = true) {k : Nat} {c' : Plan.Core} (t : Tick oneOne c k c') :
    c'.p.ram 0x0E = 8 ∧ (Exact f c' ∨ Exact (f + 1) c' ∨ Far (T0 - f - 1) (tR c'.p.ram)) := by
  have r := h.ready ok hf w n
  obtain ⟨_, e, p | ⟨b, q⟩⟩ := (calm_frame h.entry r).2 k c' t
  · obtain ⟨p1, p2, -, -⟩ := p.same
    have s {a} (ha : a ∈ hisCells ++ stateCells) : c'.p.ram a = c.p.ram a := p.1 a (by revert ha; revert a; native_decide)
    exact ⟨(s (by decide)).trans w.eight, .inl ⟨e, ⟨(s (by decide)).trans h.small.size, (s (by decide)).trans h.small.player⟩, p2 ▸ h.map,
      (s (by decide)).trans h.high, p1 ▸ h.good, by rw [p1, p2]; exact h.covers⟩⟩
  · have st := (search_step (by decide) ok hf h.good h.covers (padIn c.p.ram b) (room_step h.map _ _)).2 (by rw [← q.pose]; unfold tR; rfl)
    rw [← q.pose] at st
    refine ⟨(q.state _ (by decide)).trans w.eight, .inr ?_⟩
    rcases st.2 _ q.mono q.gone with g | g
    · exact .inl ⟨e, q.small, CoinSub.trans' q.sub h.map, q.high, st.1, g⟩
    · exact .inr g
end

/-! ## The start -/
private theorem start_map : ((List.range 32).all fun x => (List.range 13).all fun y =>
    (gAt RoomLoad.arrival.g (cellAddr x y)).sub (.set [bonusMap.tile x y])) = true := by native_decide

theorem RoomStart.exact {c : Plan.Core} (h : RoomStart c) (d : Decimal c.p.ram) (s : Small c.p.ram) : Exact 0 c := by
  have z {a : UInt16} {v : UInt8} (e : (gAt RoomLoad.arrival.g a).sub (.set [v]) = true) : c.p.ram a = v := by
    simpa [VS.mem] using VS.sub_sound e (h.fits.glob a)
  have t : tR c.p.ram = bonusStart := by
    unfold tR
    rw [z (a := 0x57) (v := 0) (by native_decide), z (a := 0x705) (v := 0) (by native_decide), z (a := 0x700) (v := 0) (by native_decide), z (a := 0x33) (v := 1) (by native_decide), z (a := 0x45) (v := 0) (by native_decide),
      z (a := 0x1D) (v := 2) (by native_decide), z (a := 0x783) (v := 0) (by native_decide), z (a := 0x703) (v := 0) (by native_decide), z (a := 0xCE) (v := 0x30) (by native_decide), z (a := 0x416) (v := 0x68) (by native_decide),
      z (a := 0x9F) (v := 2) (by native_decide), z (a := 0x433) (v := 0x58) (by native_decide), z (a := 0x709) (v := 0x28) (by native_decide), z (a := 0x70A) (v := 0x28) (by native_decide), z (a := 0x708) (v := 0) (by native_decide),
      z (a := 0x706) (v := 0) (by native_decide), z (a := 0x0D) (v := 0) (by native_decide), z (a := 0x6D) (v := 0) (by native_decide), z (a := 0x86) (v := 0x18) (by native_decide), z (a := 0x400) (v := 0) (by native_decide),
      z (a := 0xB5) (v := 1) (by native_decide), z (a := 0x490) (v := 0xFF) (by native_decide), z (a := 0x784) (v := 0) (by native_decide)]
    rfl
  have map : CoinSub (bufMapOf c.p.ram) bonusMap := by
    intro x y hy
    by_cases hx : x < 32
    · refine .inl ?_
      rw [Model.Game.BonusCoinLink.tile_bufMap _ x y hx hy]
      have k := List.all_eq_true.1 (List.all_eq_true.1 start_map x (List.mem_range.2 hx)) y (List.mem_range.2 hy)
      exact z k
    · refine .inl ?_
      rw [show (bufMapOf c.p.ram).tile x y = 0 from mapOf_outside (fun a b => c.p.ram (cellAddr a b)) _ (by omega),
        Smb.Routine.BonusMapKeep.bonusMap_oob _ _ (by omega) hy]
  refine ⟨h.entry_calm d.tens, s, map, z (by native_decide), t ▸ good_start, ?_⟩
  rw [t]
  exact startM_covers (room_of map)

end Smb.Level.Room
