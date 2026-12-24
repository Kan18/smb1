import Smb.Level.Surface.CommonHurt
import Smb.Level.Surface.CommonPath

/-!
# What is carried beside the common class

`Kept S`: `S` holds behind the exit pipe, and a tick from normal control or from an injury into one of the two keeps it, up to charge 1415. In front of the tick it may use what everybody has
(`Bare`), where his height is behind his routine (`Readied`), and his mode (`Busied`). `Kept.and`: two of them are one. The `Set` of `Common.Missing` is made of such classes.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room

variable {S T : Smb.Level.Cls} {n q : Nat} {c c' : Plan.Core}

/-- He has taken the pole, or is in a pipe or a hole. -/
def Off (r : Ram) : Prop := r 0x0E = 3 ∨ r 0x0E = 4 ∨ r 0x0E = 5 ∨ r 0x0E = 6

/-- **In front of a tick**: in normal control or hurt, with what everybody has, in front of the pole. -/
structure Busied (n q : Nat) (c : Plan.Core) : Prop extends Bare n q c where
  /-- His height behind his routine (`Upright` gives it, but it is not true of who was hit on the floor). -/
  ready : Readied c.p.ram
  /-- Hurt: his count is on its way, and the change of size keeps up with it. -/
  mode : c.p.ram 0x0E = 8 ∧ Falling.Playing c.p.ram ∨ c.p.ram 0x0E = 0xA ∧ 0xC9 ≤ (c.p.ram 0x747).toNat ∧ Size 0xF0 c.p.ram
  /-- He is on the screen or above it. -/
  page : c.p.ram 0xB5 ≤ 1
  left : placeR c.p.ram < 809472

theorem Path.busied (h : Path n q c) : Busied n q c := ⟨h.toHim.bare, h.fit.upright.ready h.laid.hale (by rw [h.play.mode]; decide) h.toHim.bare.land, .inl ⟨h.play.mode, h.play⟩, h.fit.upright.page, h.way.left⟩

/-- **`S` is carried**, from what the clocks say at the exit pipe (`Departs`). -/
structure Kept (S : Smb.Level.Cls) : Prop where
  start : ∀ {q c}, 1015 ≤ q → Unit.Departs q c.p.ram → Risen c → S q c
  next : ∀ {n q c c'}, q < 1415 → S q c → Busied n q c → Tick oneOne c 1 c' → (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) → S (q + 1) c'

theorem Kept.and (h : Kept S) (h' : Kept T) : Kept fun q c => S q c ∧ T q c :=
  ⟨fun a d r => ⟨h.start a d r, h'.start a d r⟩, fun a s b t o => ⟨h.next a s.1 b t o, h'.next a s.2 b t o⟩⟩

end Smb.Level.Surface.Common
