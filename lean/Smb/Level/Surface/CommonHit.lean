import Smb.Level.Surface.HitDrift
import Smb.Level.Surface.SwiftSet

/-!
# The tick in which he is hit, for `Common.Remains.hit`

`Path.hit`: a tick from `Path` that ends with `$0E` = `$A` ends in `Struck`. It asks for `$1B` ≠ `$2E` (`Prize.NoUp`), the map (`Void.Bare`), and `Swift` and `Low` in front of the tick; and `B` ≥ 795263: he is hit left of
pixel 3007, and gets 97.5 pixels further at most.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Steer (Hitting Strides Blow)
open Smb.Level.Surface.Perched (Swift Low)

/-- The least `B`, in 256ths of a pixel: pixel 3007 and 2 pixels, and the 39 frames in which a hurt Mario moves. -/
abbrev hitReach : Nat := 795263

variable {n q B : Nat} {c c' : Plan.Core} {S : Smb.Level.Cls}

/-- `Bare.sights`, however the tick ends. -/
theorem Bare.seen (h : Bare n q c) (play : Falling.Playing c.p.ram) (hi : placeR c.p.ram < 807040) (t : Tick oneOne c 1 c') : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
  obtain ⟨e8r, z7, z⟩ := play
  have W := h.wide
  have hs := W.high
  have e := screen_left c.p.ram
  rcases h.laid.ride with ⟨g, a, b⟩ | g
  · exact Wide.walk_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) a b (by omega) t
  · exact Wide.near_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) g.low (by omega) t

/-- **The tick that hits him**, up to charge 1414. -/
theorem Path.hit (hB : hitReach ≤ B) (hq : q < 1415) (h : Path n q c) (V : Void.Bare c.p.ram) (np : Prize.NoUp c.p.ram) (sw : Swift c.p.ram) (lo : Low c.p.ram)
    (t : Tick oneOne c 1 c') (eA : c'.p.ram 0x0E = 0xA) : Sick Raised B (n + 1) (q + 1) c' := by
  have few : n ≤ 400 := h.few (by omega)
  have w := h.way
  have play := h.play
  have m := h.roamed.entry.ram.mem
  have hl := (charts pole_told h.laid V h.wide w.left play.mode).hills
  obtain ⟨left, s, c1, x, b⟩ := Steer.hurt_blow few h.roamed.entry h.sound h.fit h.roamed.herd h.laid.map (fun a ha => h.untouched.timer.toTimed.slots a ha) np hl (by have := w.left; omega) 1 c' t eA
  obtain ⟨u, k⟩ := b.past x h.fit m play.size play.mode left h.rove w.arc w.pulled sw lo
  obtain ⟨z, stomps⟩ := b.calm x
  have I := k.hit
  -- his heights
  have R : Raised (n + 1) c'.p.ram := .hit I k.aloft k.rove k.arc k.pulled k.swift k.low (b.edged x h.fit m play.size play.mode left) k.early I.count (b.drift x h.fit m play.size play.mode left w.arc.high w.pulled w.drift k)
  -- his place
  have early := b.early
  have near : placeR c'.p.ram < 3007 * 256 := by rw [Steer.px_place]; have := (c'.p.ram 0x400).toNat_lt; omega
  -- the enemies, the map, the screen, the timer
  have H : Roamed 1015 (n + 1) (q + 1) c' := by
    cases ((h.toFree.far (by omega) left).2 1 c' t).2 with
    | hurt H _ => exact H
    | free k => obtain ⟨_, _, k⟩ := k; exact absurd (k.play.mode.symm.trans eA) (by decide)
    | leaves d => rw [eA] at d; exact absurd d (by decide)
  have T := h.timed (by rw [play.mode]; decide) (by rw [play.mode]; decide) t H.entry.ram.mem.base.2.1
  have L : Laid c' := by
    obtain ⟨_, _, _, L⟩ := (h.laid.goes_whole h.fit h.wide (by decide) play (by omega)).2 1 c' t
    rcases L with (e | e) | e | L
    · rw [eA] at e; exact absurd e (by decide)
    · rw [eA] at e; exact absurd e (by decide)
    · rw [eA] at e; exact absurd e.1 (by decide)
    · exact L.1
  have bare : Bare (n + 1) (q + 1) c' := ⟨H, L, h.toFree.whole (by omega) t (by omega), T.1, T.2⟩
  have sights := h.toHim.bare.seen play (by omega) t
  refine .inl (.start bare eA I.count z R ?_ ?_ ?_ I.blink stomps)
  · have := bare.placed.2; show _ ≤ B; have : hitReach = 795263 := rfl; omega
  · exact sights.elim (fun s => w.shoved.drift s.still.drift) fun s => Steer.shoved_step (by decide) h.wide s play.size play.mode
  · rcases sights with s | s
    · exact s.lock.trans w.lock
    · exact s.lock.elim (·.trans w.lock) fun k => absurd (UInt8.le_trans k.2 R.page) (by decide)

/-- **`Remains.hit`**, if `S` has `Base` and `Nimble`. -/
theorem hit_of (hB : hitReach ≤ B) (K : ∀ {q c}, S q c → Base q c ∧ Nimble q c) :
    ∀ {n q c c'}, q < 1415 → S q c → Path n q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c' := fun hq s h t e => by
  obtain ⟨b, x⟩ := K s
  obtain ⟨sw, lo⟩ := x h.play.mode
  exact ⟨_, h.hit hB hq b.1.bare b.2.1 sw lo t e⟩

#print axioms Path.hit
end Smb.Level.Surface.Common
