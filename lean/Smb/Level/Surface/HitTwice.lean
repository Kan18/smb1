import Smb.Level.Surface.LagTicks
import Smb.Level.Surface.CommonBase

/-!
# The second hit, for `Common.Remains.struck`

Whoever is in `Leapt` has been hit, so he is small, and a small Mario in normal control is not hurt but killed. `Meek` is what has to be carried for it: he is small while he is hurt, and while a jump from the floor waits.
`meek_carried`: it is carried. `struck_of`: `Remains.struck` for any `S` that has it.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room

variable {n q B : Nat} {c c' : Plan.Core} {S : Smb.Level.Cls}

/-- **He is small** while he is hurt, and while a jump from the floor waits. -/
structure Meek (q : Nat) (c : Plan.Core) : Prop where
  hurt : c.p.ram 0x0E = 0xA → c.p.ram 0x756 = 0
  waits : Waits c.p.ram → c.p.ram 0x756 = 0

/-- No jump waits in `Path`: he would be in the air. -/
theorem no_wait (v : Steer.Rove c.p.ram) : ¬ Waits c.p.ram := fun w => by
  have g := (v.grounded w.one).air (by rw [w.primed.up]; decide)
  rw [w.primed.word] at g
  exact absurd g (by decide)

/-- The tick ends on the map. -/
theorem Bare.on (h : Bare n q c) (play : Falling.Playing c.p.ram) (t : Tick oneOne c 1 c') : c'.p.ram 0x772 = 3 :=
  (OnMap.next ⟨h.entry, h.untouched⟩ (by unfold Leaves; rw [play.mode]; decide) t).entry.ram.mem.base.2.1

/-- A tick from `Path` into normal control ends in `Rove`. -/
theorem Path.roves (h : Path n q c) (hq : q < 1415) (k : Charted c.p.ram) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) : Steer.Rove c'.p.ram := by
  have w := h.way
  have hn : n ≤ 401 := by have := h.roamed.clock; omega
  by_cases hi : placeR c.p.ram < 770432
  · cases ((h.toFree.far (by omega) hi).2 1 c' t).2 with
    | hurt _ o => exact absurd e8 o.ne
    | free k => obtain ⟨_, _, k⟩ := k; exact k.rove
    | leaves d => rw [e8] at d; exact absurd d (by decide)
  · have lo : 770432 ≤ placeR c.p.ram := by omega
    have K : Steer.Comer c.p.ram := w.pulled.imp (w.coming lo) fun f => ⟨f.1, fun z => (w.drift f).nears h.aloft.toAiry z (by omega)⟩
    have x := Arcs.edge_arcs hn h.roamed.entry h.sound (h.fitE k.ground) h.roamed.herd h.rove K w.shoved w.ahead k.cleared w.arc k.hills lo w.left (k.ways lo) k.whole
      fun near one => w.brisk hn h.rove h.aloft.toAiry one (by omega)
    obtain ⟨_, _, _, on⟩ := x.2 1 c' t
    exact (on e8).2.2.1

theorem meek_start (hq : 1015 ≤ q) (d : Unit.Departs q c.p.ram) (h : Risen c) : Meek q c := by
  refine ⟨fun e => ?_, fun w => ?_⟩
  · rw [show c.p.ram 0x0E = 8 from h.cells (by decide)] at e; exact absurd e (by decide)
  · exact absurd w (no_wait (h.free hq d.time).rove)

/-- **`Carried.next`.** -/
theorem meek_next (hq : q < 1415) (s : Meek q c) (h : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c) (K : Path n q c → Charted c.p.ram)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) : Meek (q + 1) c' := by
  have hit (h : Calm n q c) (eA : c'.p.ram 0x0E = 0xA) : c'.p.ram 0x756 = 0 := by
    have play := h.play
    obtain ⟨n', h'⟩ := H play.mode eA
    have near := h'.near (by omega)
    have s : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := h.elim (·.sights_hit t h'.sore.1.lock) (·.sights t)
    have := (sight_near h.bare play s).2
    exact struck_small h.bare play (by omega) t eA
  rcases h with h | h | h
  · refine ⟨hit (.inl h), fun w => ?_⟩
    exact e.elim (fun e8 => absurd w (no_wait (h.roves hq (K h) t e8))) (hit (.inl h))
  · obtain ⟨S, u⟩ := h.sore
    have := h.near (by omega)
    have z := sore_small S.toBare S.task u S.size (by omega) (s.hurt S.task) t e
    exact ⟨fun _ => z, fun _ => z⟩
  · have z := (calm_small h.toBare (by omega) h.sound.play (s.waits h.jump) t (h.toBare.on h.sound.play t) e).2
    exact ⟨fun _ => z, fun _ => z⟩

/-- **It is carried.** -/
theorem meek_carried : Carried B Meek := ⟨fun a d r => meek_start a d r, fun hq _ s x K H t o => meek_next hq s x K H t o⟩

/-- **A second hit does not hurt him**, it kills him. -/
theorem Leapt.unhurt (h : Leapt n q c) (hq : q < 1910) (s : Meek q c) (t : Tick oneOne c 1 c') : c'.p.ram 0x0E ≠ 0xA := fun e => by
  have k := (calm_small h.toBare hq h.sound.play (s.waits h.jump) t (h.toBare.on h.sound.play t) (.inr e)).1
  rw [e] at k; exact absurd k (by decide)

/-- **`Remains.struck`**, if `S` has `Meek`. -/
theorem struck_of (K : ∀ {q c}, S q c → Meek q c) : ∀ {n q c c'}, q < 1415 → S q c → Leapt n q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c' :=
  fun hq s h t e => absurd e (h.unhurt (by omega) (K s) t)

#print axioms meek_carried
#print axioms struck_of
end Smb.Level.Surface.Common
