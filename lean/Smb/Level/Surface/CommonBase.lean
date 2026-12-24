import Smb.Level.Surface.CommonHeal
import Smb.Level.Surface.CommonSet
import Smb.Level.Surface.LaidCharts
import Smb.Level.Surface.OpenClose
import Smb.Level.Surface.VoidSet
import Smb.Level.Surface.TendDone
import Smb.Level.Surface.StageAt
import Smb.Level.Surface.StairsAt

/-!
# What is carried and proved

`Busied` from every class (`Path`, `Sick`, `Leapt`); `Base`: the map (`Voided`), the sixth slot (`NoUp`) the pole's cells (`Tended`) and the stairs' (`Stoned`), carried from the exit pipe to the pole.
`Carried B S`: `S` is carried beside `Base` (a `Kept S` is).
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)

variable {n q B : Nat} {c c' : Plan.Core} {S : Smb.Level.Cls}

/-! ## In front of every tick -/

theorem Leapt.busied (h : Leapt n q c) : Busied n q c where
  toBare := h.toBare
  ready := by
    have play := h.sound.play
    have P : Soon.Perch 0 c.p.ram := ⟨fun _ => .inr (.inr h.jump.primed), by rw [h.jump.one]; decide, .inl h.jump.primed, h.jump.sane⟩
    exact P.ready h.sound.aloft h.laid.hale (by rw [play.mode]; decide) h.land
  mode := .inl ⟨h.sound.play.mode, h.sound.play⟩
  page := by rw [h.jump.one]; decide
  left := Int.lt_trans h.jump.left (by decide)

theorem Sick.busied (hB : B < 801280) (h : Sick Raised B n q c) : Busied n q c := by
  have go (h : Sore Raised B n q c) (lo : 0xC9 ≤ (c.p.ram 0x747).toNat) : Busied n q c :=
    ⟨h.toBare, h.hts.ready h.laid.hale h.task h.land, .inr ⟨h.task, lo, h.size⟩, h.hts.page, by have := h.placed.1; have := h.reach; omega⟩
  rcases h with h | h | h
  · exact go h.toSore (by have := (within_iff.1 h.count).1; exact Nat.le_trans (by decide) this)
  · exact go h.toSore (by have := (within_iff.1 h.count).1; exact Nat.le_trans (by decide) this)
  · exact go h.toSore (by rw [h.count]; decide)

/-! ## The sixth slot -/

theorem Busied.no_up (h : Busied n q c) (hq : q < 1910) (u : Prize.NoUp c.p.ram) (t : Tick oneOne c 1 c') :
    Prize.NoUp c'.p.ram ∧ (Hits.Out c'.p.ram → c'.p.ram 0x0E = 0xA ∨ c'.p.ram 0x0E = 0xB) := by
  have m : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA := h.mode.imp (·.1) (·.1)
  have x := opened_no_up last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred hq) (m.elim .inl fun e => .inr (.inr (.inl e))) h.laid.opened h.laid.opened.deep u 1 c' t
  exact ⟨x.1, x.2 m⟩

/-- **No power-up behind the exit pipe.** -/
theorem kept_no_up : Kept fun _ c => Prize.NoUp c.p.ram := ⟨fun _ _ r => r.no_up, fun hq u b t _ => (b.no_up (by omega) u t).1⟩

/-- What is carried and proved. -/
def Base : Smb.Level.Cls := fun _ c => Void.Voided c.p.ram ∧ Prize.NoUp c.p.ram ∧ Tend.Tended c.p.ram ∧ Stone.Stoned c.p.ram
theorem kept_base : Kept Base :=
  have K := Stone.kept_stoned.and (kept_no_up.and (Tend.tended_kept fun b => b.page))
  ⟨fun a d r => let ⟨⟨v, s⟩, u, t⟩ := K.start a d r; ⟨v, u, t, s⟩, fun hq ⟨v, u, t, s⟩ b k o => let ⟨⟨v, s⟩, u, t⟩ := K.next hq ⟨⟨v, s⟩, u, t⟩ b k o; ⟨v, u, t, s⟩⟩

/-- **`S` is carried beside `Base`.** Weaker to ask for than `Kept`: `next` may use the class he is in, the map by the pole, and that a hit leaves him in `Sick`. -/
structure Carried (B : Nat) (S : Smb.Level.Cls) : Prop where
  start : ∀ {q c}, 1015 ≤ q → Unit.Departs q c.p.ram → Risen c → S q c
  next : ∀ {n q c c'}, q < 1415 → Base q c → S q c → (Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c) → (Path n q c → Charted c.p.ram) →
    (c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') → Tick oneOne c 1 c' → (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) → S (q + 1) c'

theorem Carried.and {T : Smb.Level.Cls} (h : Carried B S) (h' : Carried B T) : Carried B fun q c => S q c ∧ T q c :=
  ⟨fun a d r => ⟨h.start a d r, h'.start a d r⟩, fun a b s x C H t o => ⟨h.next a b s.1 x C H t o, h'.next a b s.2 x C H t o⟩⟩
theorem Kept.carried (hB : B < 801280) (h : Kept S) : Carried B S :=
  ⟨h.start, fun a _ s x _ _ t o => h.next a s (x.elim Path.busied (·.elim (Sick.busied hB) Leapt.busied)) t o⟩
theorem Path.charted (h : Path n q c) (b : Base q c) : Charted c.p.ram := charts pole_told h.laid b.1.bare h.wide h.way.left h.play.mode

#print axioms kept_base
end Smb.Level.Surface.Common
