import Smb.Level.Surface.TreadBox
import Smb.Level.Surface.HitTwice

/-!
# A stomp in the frame in which control comes back: where he is

In that frame his collision box is still the one of the frame before, and the goombas are where `Herd` says. So it has to be known that this box is the one for his place: `Fitted`, carried up to that frame (`fitted_carried`).
Then he is not further than pixel 2806 + n/2 if he stomps one (`Healing.tread_place`), which is the place in `LastFrame.low`. No check of the enemies' half is new.
-/
namespace Smb.Level.Surface.Tread
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Routine.EnemyBox (at16)
open Smb.Level.Surface.Steer (Boxed px_at px_place to_foes wake_hurt wakeL late_tick half_wide)
open Smb.Level.Surface.Arcs (half_clear)
open Smb.Bound.SpeedLink (hc)

variable {n w : Nat} {r r' : Ram} {c c' : Plan.Core}

/-- His box is the one for his place, or he has been pushed to the right by a pixel since. -/
def Fitted (r : Ram) : Prop := ∃ m, Stands r m

theorem Fitted.same (h : Fitted r) (e : ∀ i ∈ Steer.boxCells, r' i = r i) : Fitted r' := by
  obtain ⟨m, b, sn, wa, ri, lv⟩ := h
  have ed : edge16 r' = edge16 r := by simp only [edge16]; rw [e 0x71A (by decide), e 0x71C (by decide)]
  refine ⟨m, ?_, by rw [ed]; exact sn, ?_, ?_, lv⟩
  · unfold HisBox at b ⊢; rw [ed, e 0x4AC (by decide), e 0x4AE (by decide)]; exact b
  · rw [e 0x6D (by decide), e 0x86 (by decide)]; exact wa
  · rw [ed, e 0x71B (by decide), e 0x71D (by decide)]; exact ri

/-- **Behind a frame in which his routine runs.** -/
theorem Made.fitted (M : Made r r') (eA : r' 0x0E = 0xA) (ne : r' 0x747 ≠ r 0x747) (hw : w ≤ 65000) (W : Wide.Whole w r) (H : Hale r') (hi : placeR r < 3200 * 256) : Fitted r' := by
  cases M with
  | paused same => exact absurd (same 0x747 (by decide)) ne
  | runs p d f mv bx l =>
    obtain ⟨g, a, b, t, _⟩ := Perched.front_wide hw W f
    have R := (Wide.runs_whole mv g a b t).shown
    have le : (hc p).L.toNat ≤ (edge16 d).toNat := (Wide.runs_whole mv g a b t).edge.1
    have pl := (Perched.runs_place hw W f mv).1
    have k (i : UInt16) (hi : i ∈ ([0x4AC, 0x4AE, 0x71A, 0x71B, 0x71C, 0x71D] : List UInt16)) : r' i = d i := l.1.kept i (by revert i; decide)
    have ee : edge16 r' = edge16 d := by unfold edge16; rw [k 0x71A (by decide), k 0x71C (by decide)]
    have nd := px_at d
    have nr := px_at r'
    have dq : Wide.dist d = (Push.px d : Int) - (edge16 d).toNat := rfl
    rw [dq] at R
    have pd := px_place d
    have wall : Push.px r' ≤ Push.px d + 1 := by
      rcases l.2 eA with s | s
      · unfold Push.px; rw [s 0x6D (by decide), s 0x86 (by decide)]; omega
      · have : Push.px d < 65536 := by rw [← nd]; exact UInt16.toNat_lt _
        rcases s.2.2 with s | s <;> omega
    have low : (edge16 d) ≤ at16 (d 0x6D) (d 0x86) := UInt16.le_iff_toNat_le.2 (by rw [nd]; omega)
    refine ⟨at16 (d 0x6D) (d 0x86), ?_, ?_, ?_, ?_, ?_⟩
    · unfold Boxed HisBox at bx; unfold HisBox
      rw [ee, k 0x4AC (by decide), k 0x4AE (by decide)]; exact bx
    · rw [ee]
      refine ⟨low, UInt16.le_iff_toNat_le.2 ?_⟩
      rw [UInt16.toNat_sub_of_le _ _ low, nd]; show _ ≤ 239; omega
    · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, nr, nd, show (1 : UInt16).toNat = 1 from rfl]; omega
    · have e := H.firm.edge
      unfold Stride.edge at e
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      exact e.1
    · rw [UInt16.lt_iff_toNat_lt, nd, show (0x4000 : UInt16).toNat = 16384 from rfl]; omega

private theorem box_wake : ∀ i ∈ Steer.boxCells, i ∈ wakeL := by native_decide
private theorem foe_wake : ∀ i ∈ allKept.held, i ∈ wakeL := by native_decide

/-- What the frame in which control comes back does to `$9F`, if he is too far right for the goombas. -/
def Untrod (r r' : Ram) : Prop := r' 0x0E = 8 → r' 0x9F = r 0x9F

/-- **Right of the goombas he stomps nothing** in that frame. -/
theorem untrod (hn : n ≤ 5000) (E : Entry late.Between c) (eA : c.p.ram 0x0E = 0xA) (e7 : c.p.ram 0x747 = 0xC9) (z : c.p.ram 0x70B = 0) (H : Herd n n c.p.ram) (calm : c.p.ram 0x791 = 0)
    (B : Fitted c.p.ram) (far : 5612 + n ≤ 2 * Push.px c.p.ram) (t : Tick oneOne c 1 c') : Untrod c.p.ram c'.p.ram := by
  refine ((late_tick (R := Untrod) E fun d h hf e => ?_).2 1 c' t).2.ram.2
  rw [← e] at eA e7 z H calm B far
  refine (to_foes wake_hurt h hf (by rw [e]; exact E.ram.two) (by rw [e]; exact E.ram.mem) eA e7).bind fun c1 k => ?_
  rcases k with R | A
  · exact Thru.here R.here.bad (R.mem.quiet late_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, fun _ => R.rel _ (by native_decide)⟩
  have s (i : UInt16) (hi : i ∈ wakeL) : c1.p.ram i = d.p.ram i := A.same i hi
  obtain ⟨m, st⟩ := B.same fun i hi => s i (box_wake i hi)
  have g : Arcs.Clear n m c1.p.ram := ⟨A.does, st, by
    rw [px_at]; unfold Push.px at far ⊢; rw [s 0x6D (by native_decide), s 0x86 (by native_decide)]; exact far⟩
  have H1 := H.same fun i hi => s i (foe_wake i hi)
  refine Thru.drop (((half_wide hn hn A.here A.body H1 A.does ((s _ (by native_decide)).trans z) A.free (.inl ((s _ (by native_decide)).trans calm))).both
    (half_clear hn A.here A.body H1 g) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono fun c2 ⟨R, _, o⟩ =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (A.saved i hi), fun e8 => ?_⟩)
  exact ((o.resolve_left fun o => o.ne e8) _ (by native_decide)).trans (s _ (by native_decide))

#print axioms untrod
end Smb.Level.Surface.Tread

namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Tread (Fitted untrod)

variable {n q B : Nat} {c c' : Plan.Core}

/-- **In front of the frame in which control comes back his box is the one for his place.** -/
def Fits (_ : Nat) (c : Plan.Core) : Prop := c.p.ram 0x0E = 0xA → c.p.ram 0x747 = 0xC9 → Fitted c.p.ram

private theorem box_standing : ∀ i ∈ Steer.boxCells, i ∈ Idle.standing := by decide

/-- **`Carried.next`.** -/
theorem fits_next (hB : B < 801280) (V : Void.Bare c.p.ram) (hq : q < 1415) (s : Fits q c) (h : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') : Fits (q + 1) c' := fun eA e7 => by
  have hit (h : Calm n q c) : False := by
    have play := h.play
    obtain ⟨n', h'⟩ := H play.mode eA
    have near := h'.near (by omega)
    have s : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := h.elim (·.sights_hit t h'.sore.1.lock) (·.sights t)
    have := (sight_near h.bare play s).2
    have k := struck_count h.bare play (by omega) t eA
    rw [e7] at k; exact absurd k (by decide)
  rcases h with h | (h | h | h) | h
  · exact (hit (.inl h)).elim
  · cases ((h.tick raised_heights (by omega)).2 1 c' t).2 with
    | on h => have := h.count; rw [e7] at this; exact absurd this (by decide)
    | runs h => have := h.count; rw [e7] at this; exact absurd this (by decide)
    | dying h => rw [h.does] at eA; exact absurd eA (by decide)
  · have near := (Sick.near (.inr (.inl h)) (by omega) : placeR c.p.ram < 777216)
    cases ((h.tick raised_heights (by omega) (by show _ < 806912 + 640; omega) V).2 1 c' t).2 with
    | on h => have := h.count; rw [e7] at this; exact absurd this (by decide)
    | dying h => rw [h.does] at eA; exact absurd eA (by decide)
    | last h' =>
      refine (Area.boxes_ache last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred (by omega)) ⟨h.task, h.small, h.count, h.laid.hale.firm.falls⟩ t).fitted
        eA (fun k => ?_) (by decide) h.wide h'.laid.hale (by omega)
      have := h.count; rw [← k, e7] at this; exact absurd this (by decide)
  · have z : c.p.ram 0x70B = 0 := Shrink.Counting.done (.inr (.inr ⟨h.task, by rw [h.count]; decide, h.size⟩)) (.inr (.inr ⟨h.task, by rw [h.count]; decide⟩))
    rcases ((Wake.wake_frame Wake.hurt_ok h.entry h.task h.count z h.untouched.task).2 1 c' t).2.2 with ⟨_, k, _⟩ | w
    · exact (s h.task h.count).same fun i hi => k.cells i (box_standing i hi)
    · obtain ⟨w, _⟩ := w.engine
      rcases w with ⟨e, _⟩ | ⟨_, u⟩
      · rw [e] at eA; exact absurd eA (by decide)
      · rw [u] at e7; exact absurd e7 (by decide)
  · exact (hit (.inr h)).elim

/-- **It is carried.** -/
theorem fits_carried (hB : B < 801280) : Carried B Fits :=
  ⟨fun _ _ r e => by rw [show _ = (8 : UInt8) from r.cells (by decide)] at e; exact absurd e (by decide), fun hq b s x _ H t _ => fits_next hB b.1.bare hq s x H t⟩

/-- **The place in `LastFrame.low`**: he stomps in the frame in which control comes back. -/
theorem Healing.tread_place (h : Healing Raised B n q c) (hq : q < 1416) (s : Fits q c) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) (up : c'.p.ram 0x9F = 0xFC) (dn : c.p.ram 0x9F < 0x80) :
    2 * Push.px c'.p.ram < 5613 + n := by
  have z : c.p.ram 0x70B = 0 := Shrink.Counting.done (.inr (.inr ⟨h.task, by rw [h.count]; decide, h.size⟩)) (.inr (.inr ⟨h.task, by rw [h.count]; decide⟩))
  have hn : n ≤ 5000 := by have := h.roamed.clock; omega
  have near : 2 * Push.px c.p.ram < 5612 + n := Nat.lt_of_not_le fun far => by
    have e := untrod hn h.roamed.entry h.task h.count z h.roamed.herd h.stomps (s h.task h.count) far t e8
    rw [← e, up] at dn; exact absurd dn (by decide)
  cases ((h.tick raised_heights (by omega)).2 1 c' t).2 with
  | paused h => exact absurd (h.task.symm.trans e8) (by decide)
  | dying h => exact absurd (h.does.symm.trans e8) (by decide)
  | grows _ d => rw [e8] at d; exact absurd d (by decide)
  | free _ _ _ _ _ D _ =>
    have e := Steer.place_drift D
    rw [Steer.px_place, Steer.px_place] at e
    have := (c.p.ram 0x400).toNat_lt; have := (c'.p.ram 0x400).toNat_lt
    omega

#print axioms fits_carried
#print axioms Healing.tread_place
end Smb.Level.Surface.Common
