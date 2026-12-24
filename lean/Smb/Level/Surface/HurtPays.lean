import Smb.Level.Surface.LagClock
import Smb.Level.Surface.LagSmall
import Smb.Level.Surface.BlocksPace

/-!
# What a tick does to `$747`, to his size and to `pace`

For the struck blocks (`BlocksRest`), where `$747` = `$FF` behind a frame may keep a tile waiting (`Loud`), once: who is hurt is small behind it, and a small Mario is not hurt a second time.

* `calm_free`: from normal control into normal control `$747` is 0. `calm_slim`: into an injury he was not small, and is.
* `sick_ends`: a tick while he is hurt. `$747` is `$FF` behind it only if it was in front, he is small if he was, and `pace` gains 640 at most.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room

variable {n q m B : Nat} {c c' : Plan.Core}

/-! ## From normal control -/

theorem open_free (h : Bare n q c) (play : Falling.Playing c.p.ram) (hi : placeR c.p.ram < 806400) (t : Tick oneOne c m c') (e8 : c'.p.ram 0x0E = 8) : c'.p.ram 0x747 = 0 := by
  obtain ⟨m8, z7, z⟩ := play
  have pl := h.placed.2
  have r : Ride (Unjolted OneOn 1261) 3155 c := h.laid.ride.mono (fun g => ⟨g, m8, z7, z, fun _ _ => .inl ⟨rfl, by omega⟩⟩) (Nat.le_refl _)
  rcases ((r.next walk_checks near_checks (one_law (by decide)) (n := 1262) (by decide)).2 m c' t).2 with ⟨d, y⟩ | y | y
  · rcases y.holds with k | k | k
    · rw [e8] at k; exact absurd k.1 (by decide)
    · exact absurd k d
    · rcases k.2.2.1 with k | k
      · exact k.2
      · rw [e8] at k; exact absurd k.1 (by decide)
  · have k := y.engine; rw [e8] at k; exact absurd k (by decide)
  · have k := y.engine; rw [e8] at k; exact absurd k (by decide)

theorem calm_free (h : Path n q c ∨ Leapt n q c) (K : Path n q c → Charted c.p.ram) (hq : q < 1416) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) : c'.p.ram 0x747 = 0 := by
  rcases h with h | h
  · rcases Int.lt_or_le (placeR c.p.ram) 770432 with lo | lo
    · exact open_free h.toHim.bare h.play (Int.lt_trans lo (by decide)) t e8
    · have k := K h
      have hn := h.few hq
      have w := h.way
      have C : Steer.Comer c.p.ram := w.pulled.imp (w.coming lo) fun f => ⟨f.1, fun z => (w.drift f).nears h.aloft.toAiry z (by omega)⟩
      obtain ⟨_, _, e, _⟩ := (Arcs.edge_arcs (by omega) h.roamed.entry h.sound (h.fitE k.ground) h.roamed.herd h.rove C w.shoved w.ahead k.cleared w.arc k.hills lo w.left (k.ways lo) k.whole
        fun near one => w.brisk (by omega) h.rove h.aloft.toAiry one (by omega)).2 1 c' t
      rcases e with e | e
      · cases e with
        | paused s _ _ _ => exact s.play.freeze
        | goes s _ _ _ _ _ => exact s.play.freeze
        | hurt _ o => rw [Hits.Out, e8] at o; exact absurd o (by decide)
        | leaves _ d => rw [e8] at d; exact absurd d (by decide)
        | grabs _ d _ => rw [e8] at d; exact absurd d (by decide)
      · exact e.sound.play.freeze
  · exact open_free h.toBare h.sound.play (Int.lt_trans h.jump.left (by decide)) t e8

/-- **Into an injury** he was not small, and is. -/
theorem calm_slim (h : Calm n q c) (hq : q < 1415) (t : Tick oneOne c 1 c') (eA : c'.p.ram 0x0E = 0xA) (S : Sick Raised B m (q + 1) c') : c.p.ram 0x756 ≠ 0 ∧ c'.p.ram 0x756 = 0 := by
  have b := h.bare
  have play := h.play
  have on := bare_plays b (by omega) (by unfold Leaves; rw [play.mode]; decide) t
  refine ⟨fun z => ?_, ?_⟩
  · have := (calm_small b (by omega) play z t on (.inr eA)).1
    rw [eA] at this; exact absurd this (by decide)
  · have sight : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
      rcases h with h | h
      · exact h.sights_hit t S.sore.1.lock
      · exact h.sights t
    have nr := S.near (by omega)
    have far := (sight_near b play sight).2
    exact struck_small b play (by omega) t eA

/-- `pace` gains 640 at most. -/
theorem calm_gains (h : Path n q c ∨ Leapt n q c) (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') :
    Stride.pace c'.p.ram ≤ Stride.pace c.p.ram + 640 := by
  rcases h with h | h
  · rcases e with e | e
    · exact Blocks.bare_gains h.toHim.bare h.play (h.sights t e)
    · obtain ⟨_, k⟩ := H h.play.mode e; exact h.gains t k.sore.1.lock
  · exact h.gains t

/-! ## While he is hurt -/

/-- **A tick while he is hurt.** -/
structure SickEnds (r r' : Ram) : Prop where
  /-- No second hit. -/
  count : r' 0x747 = 0xFF → r 0x747 = 0xFF
  small : r 0x756 = 0 → r' 0x756 = 0
  gains : Stride.pace r' ≤ Stride.pace r + 640

theorem sick_ends (V : Void.Bare c.p.ram) (hB : B < 801280) (hq : q < 1415) (h : Sick Raised B n q c) (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) : SickEnds c.p.ram c'.p.ram := by
  have dies (d : Dying c') : False := by have d := d.does; rcases e with e | e <;> rw [e] at d <;> exact absurd d (by decide)
  have small (z : c.p.ram 0x756 = 0) : c'.p.ram 0x756 = 0 := by
    obtain ⟨S, u⟩ := h.sore
    have near := h.near (by omega)
    exact sore_small S.toBare S.task u S.size (by omega) z t e
  rcases h with h | h | h
  · have lo : 241 ≤ (c.p.ram 0x747).toNat := (within_iff.1 h.count).1
    have f : Idle.Frozen c.p.ram := .inr (.inr ⟨h.task, UInt8.le_iff_toNat_le.2 lo⟩)
    have stood (T : Idle.Stood c.p.ram c'.p.ram) : SickEnds c.p.ram c'.p.ram := by
      refine ⟨fun k => ?_, small, by have := T.drift.pace; omega⟩
      rcases T.count with a | a
      · rw [← a]; exact k
      · rw [k] at a; exact absurd a (by revert lo; generalize c.p.ram 0x747 = u; intro lo a; have : u = 0 := by bv_decide
                                        rw [this] at lo; revert lo; decide)
    cases ((h.tick raised_heights (by omega)).2 1 c' t).2 with
    | on _ _ T => exact stood T
    | runs _ _ _ T => exact stood T
    | dying d => exact (dies d).elim
  · have no {l u : UInt8} (r : Play.within l u (c'.p.ram 0x747) = true) (hu : u < 0xFF) : c'.p.ram 0x747 = 0xFF → c.p.ram 0x747 = 0xFF := fun k => by
      rw [k] at r; have := (within_iff.1 r).2; have := UInt8.lt_iff_toNat_lt.1 hu; exact absurd this (Nat.not_lt.2 (within_iff.1 r).2)
    cases ((h.tick raised_heights (by omega) (by show _ < 806912 + 640; omega) V).2 1 c' t).2 with
    | on h' K => exact ⟨no h'.count (by decide), small, K.gain⟩
    | last h' K => exact ⟨fun k => (by rw [h'.count] at k; cases k), small, K.gain⟩
    | dying d => exact (dies d).elim
  · cases ((h.tick raised_heights (by omega)).2 1 c' t).2 with
    | free _ s _ _ K _ _ => exact ⟨fun k => (by rw [s.play.freeze] at k; cases k), small, K.gain⟩
    | grows _ d => rcases d with d | d <;> rcases e with e | e <;> rw [e] at d <;> exact absurd d (by decide)
    | paused h' K => exact ⟨fun k => (by rw [h'.count] at k; cases k), small, K.gain⟩
    | dying d => exact (dies d).elim

#print axioms calm_free
#print axioms sick_ends
end Smb.Level.Surface.Common
