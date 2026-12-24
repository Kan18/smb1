import Smb.Level.Play.EarlyWalk

/-!
# The opening of 1-1

`early_way` from where play begins: Mario at rest 40 pixels in, the level loader 384 pixels in. In the recorded run this is
the state after 195 frames (`tools/sum/gen/walk.c` checks it, and the envelope, on the emulator). That every way into 1-1
leads to such a state is not proved here.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (readX gain)

/-- Where he is, in pixels. -/
def place (r : Ram) : Nat := (hc r).P.toNat

/-- At rest, the envelope's clock is at 0. -/
theorem Way.rest {base : Nat} {r : Ram} (h : pace r ≤ base) (v : r 0x57 = 0) (abs : r 0x700 = 0) (rs : r 0x703 = 0) : Way base 0 0 0 r := by
  refine ⟨by decide, by simpa [gain, Smb.Bound.Opening33.front, Smb.Bound.Opening33.back] using h, ?_, ?_, ?_⟩
  · rw [rest_credit _ v]; decide
  · simp [Smb.Bound.Opening33.forward, readX, v]
  · simp [readX, Smb.Bound.Opening33.mag, v, abs, rs]

/-- Play begins: normal control, at rest, at most 40 pixels in, and the loader at most 384. -/
structure Begins (c : Plan.Core) : Prop where
  entry : Entry early.Between c
  engine : c.p.ram 0x0E = 8
  steer : Steer c.p.ram
  still : c.p.ram 0x57 = 0 ∧ c.p.ram 0x700 = 0 ∧ c.p.ram 0x703 = 0
  place : pace c.p.ram ≤ 40 * 256
  load : Behind early.listEnd 384 c.p.ram

theorem Begins.walking {c : Plan.Core} (h : Begins c) : Walking early (40 * 256) 0 0 384 0 c :=
  ⟨h.entry, h.engine, h.steer, ⟨0, Way.rest h.place h.still.1 h.still.2.1 h.still.2.2⟩, h.load⟩

/-- **895 frames from the start of play.** Whatever is pressed, no run of the handler goes wrong or leaves the level, and until
Mario leaves normal control, and at that moment, he is inside the envelope that starts at rest. -/
theorem opening : Leg early.spec 895 (fun q c => q = 0 ∧ Begins c)
    fun q c => Interrupted early (40 * 256) 0 0 384 q c ∨ Entry early.Off c :=
  (early_way (by omega) (by omega)).mono (fun q c ⟨h, b⟩ => h ▸ b.walking) fun _ _ _ h => h

theorem gain_364 : (List.range 364).all (fun i => (List.range 13).all fun m => decide (m ≤ min i 12 → gain i m < 876 * 256)) = true := by
  native_decide

/-- In the first 363 frames he does not get to pixel 916, where the recorded run goes down the pipe in frame 368. -/
theorem opening_place {i m : Nat} {r : Ram} (w : Way (40 * 256) 0 (0 + i) m r) (s : Steer r) (hi : i < 364) :
    place r = 65535 ∨ place r < 916 := by
  rw [Nat.zero_add] at w
  have g := List.all_eq_true.1 (List.all_eq_true.1 gain_364 i (List.mem_range.2 hi)) m
    (List.mem_range.2 (by have := w.count; omega))
  have g := of_decide_eq_true g w.count
  have p := w.position
  have world : (hc r).L < 0xFF00 := w.world (by omega)
  rcases shown_le (hc r) s.shown world with h | h
  · left; unfold place; rw [h]; rfl
  · right
    have h := UInt32.le_iff_toNat_le.1 h
    rw [UInt32.toNat_mul] at h
    have l := (hc r).P.toNat_lt
    simp at h
    unfold pace at p
    unfold place
    omega

#print axioms opening
#print axioms opening_place
end Smb.Level.Play
