import Smb.Level.Surface.BlocksTile

/-!
# A tick moves the screen's edge by 3 pixels at most

`edge_near`: from normal control, a jump that waits, or an injury, into control or an injury. What the parts say of the edge in `whole_step`, `Kept` and `Drift`, put together as in `edge_sick`.
-/
namespace Smb.Level.Surface.Blocks
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.SpeedLink (HC hc)
open Common (Path Sick Leapt Raised Carried)

variable {n q B p : Nat} {c c' : Plan.Core} {r r' : Ram}

/-- **One run of his routine moves the edge by 3 pixels at most.** -/
theorem whole_near (W : Wide.Whole p r) (hp : p ≤ 65000) (h : SightMove r r') (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) : (hc r').L.toNat ≤ (hc r).L.toNat + 3 := by
  have l := W.low; have u := W.high
  have w3 : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  obtain ⟨_, x, d, R, ⟨_, a2, _⟩, _, _, _, _, eL, _⟩ := Wide.frame_whole h.toSeeCore W.hale z0 e8 (UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)) (by omega) (W.seen.read W.hale.firm.shown w3 (by omega))
  have := R.edge.2
  rw [a2] at this
  rw [eL]; exact this

theorem near_drift (d : Drift r r') : (hc r').L.toNat ≤ (hc r).L.toNat + 3 := by rw [(Wide.dist_drift d).2.1]; omega

theorem near_sights (h : Common.Calm n q c) (s : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram) : (hc c'.p.ram).L.toNat ≤ (hc c.p.ram).L.toNat + 3 :=
  s.elim (fun s => near_drift s.still.drift) fun s => whole_near h.bare.wide (by decide) s h.play.size h.play.mode

theorem near_sick (V : Void.Bare c.p.ram) (hB : B < 801280) (hq : q < 1415) (h : Sick Raised B n q c) (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) :
    (hc c'.p.ram).L.toNat ≤ (hc c.p.ram).L.toNat + 3 := by
  have dies (d : Common.Dying c') : False := by have d := d.does; rcases e with e | e <;> rw [e] at d <;> exact absurd d (by decide)
  rcases h with h | h | h
  · cases ((h.tick Common.raised_heights (by omega)).2 1 c' t).2 with
    | on _ _ T => exact near_drift T.drift
    | runs _ _ _ T => exact near_drift T.drift
    | dying d => exact (dies d).elim
  · cases ((h.tick Common.raised_heights (by omega) (by show _ < 806912 + 640; omega) V).2 1 c' t).2 with
    | on _ K => exact K.edge.2
    | last _ K => exact K.edge.2
    | dying d => exact (dies d).elim
  · have z : c.p.ram 0x70B = 0 := h.size.resolve_right fun k => by
      have x := Shrink.Counting.done (r := c.p.ram) (.inr (.inr ⟨h.task, by rw [h.count]; decide, h.size⟩)) (.inr (.inr ⟨h.task, by rw [h.count]; decide⟩))
      rw [x] at k; exact absurd k.1 (by decide)
    exact ((Wake.hurt_ends (p := 3162) (by decide) h.entry h.wide h.task h.count z h.untouched.task).2 1 c' t).2.2.edge.2

/-- **Any tick.** `H`, `V` as in `edge_sick` and `Carried.next`. -/
theorem edge_near (V : Void.Bare c.p.ram) (hB : B < 801280) (hq : q < 1415) (x : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') (o : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) :
    (hc c'.p.ram).L.toNat ≤ (hc c.p.ram).L.toNat + 3 := by
  rcases x with h | h | h
  · refine near_sights (.inl h) ?_
    rcases o with e | e
    · exact h.sights t e
    · obtain ⟨_, k⟩ := H h.play.mode e; exact h.sights_hit t k.sore.1.lock
  · exact near_sick V hB hq h t o
  · exact near_sights (.inr h) (h.sights t)

#print axioms edge_near
end Smb.Level.Surface.Blocks
