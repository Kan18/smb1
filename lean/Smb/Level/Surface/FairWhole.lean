import Smb.Level.Surface.FairRun
import Smb.Level.Surface.ApproachStill

/-!
# A whole frame of normal control, and `Sound` from the exit pipe on

`sound_frame`: from a state between two frames that is `Sound`, with the slots as `Herd n n` says, one frame ends in the area with the slots as `Herd (n + 1) (n + 1)` says, and
he is `Sound` again or not in normal control any more. The second half, from the enemies on, is `Later`, and that of a frame in which he has gone elsewhere `LaterElse`; the slow
check of the first half is `runOk`. All three are hypotheses here. `sound_carried`: so `Sound` belongs to what is carried from the exit pipe to the pole.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Unit
open Smb.Level.Room (Risen)

/-- `Sound`, or he is not in normal control. -/
def SoundOr (r : Ram) : Prop := Sound r ∨ r 0x0E ≠ 8

/-- The second half of a frame of normal control. -/
def Later : Prop := ∀ {n0 n1 : Nat}, n0 ≤ 5000 → n1 ≤ 5000 → ∀ {c : Plan.Core}, Here 0xAEF6 0xF9 .top c → Has bodyC c.p.ram → Herd n0 n1 c.p.ram → Midway c.p.ram →
  Thru late.spec V c (late.Ran (fun _ r' => Herd (n0 + 1) (n1 + 1) r' ∧ SoundOr r') c.p.ram)
/-- That of a frame in which he has gone into a pipe, holds the pole or is lost. -/
def LaterElse : Prop := ∀ {n0 n1 : Nat}, n0 ≤ 5000 → n1 ≤ 5000 → ∀ {c : Plan.Core}, Here 0xAEF6 0xF9 .top c → Has bodyC c.p.ram → Herd n0 n1 c.p.ram → Elsewhere c.p.ram →
  Thru late.spec V c (late.Ran (fun _ r' => Herd (n0 + 1) (n1 + 1) r' ∧ r' 0x0E ≠ 8) c.p.ram)

/-- What a frame does. -/
def Kept (n : Nat) (_ r' : Ram) : Prop := Herd (n + 1) (n + 1) r' ∧ SoundOr r'

/-- **The body of the handler**, from `$808F` to `$8178`. -/
theorem sound_body (ok : runOk = true) (L : Later) (L' : LaterElse) {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : late.Mem c.p.ram) (S : Sound c.p.ram) (H : Herd n n c.p.ram) :
    Thru late.spec [] c (late.Ran (Kept n) c.p.ram) := by
  refine (first_half ok h hf h2 mm S H).bind fun d P => ?_
  rcases P with P | ⟨a, b, s, H', M, _⟩
  · exact Thru.here P.here.bad (P.mem.quiet late_limits)
      ⟨P.here, P.flags, P.mem, P.two, P.same, (H.same fun a ha => P.still.1 a (held_in (by simp) a (headKept_all ha))).mono (Nat.le_succ n), .inl (P.sound S)⟩
  · rcases M with M | M
    · exact (Thru.drop (L hn hn a b H' M)).mono fun e R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (s i hi), R.rel⟩
    · exact (Thru.drop (L' hn hn a b H' M)).mono fun e R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (s i hi), R.rel.1, .inr R.rel.2⟩

/-- **A frame.** -/
theorem sound_frame (ok : runOk = true) (L : Later) (L' : LaterElse) {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (he : Entry late.Between c) (S : Sound c.p.ram)
    (H : Herd n n c.p.ram) : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => late.Between r ∧ Kept n c.p.ram r) c' := by
  rw [← late_spec]
  have quiet : late.spec.out c.p.ram = false := he.ram.mem.quiet late_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := sound_body ok L L' hn (c := (Mach.run 5 t).core) head.here q5
    (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact he.ram.mem) (by rw [ram5]; exact S) (by rw [ram5]; exact H)
  rw [ram5] at body
  intro j hcl
  rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨m, hm, s, d⟩
  · exact Or.inl stop
  · refine Or.inr ⟨m, hm, s, d.here, ⟨⟨d.mem, d.two, by rw [d.same _ (by decide)]; exact he.ram.decimal⟩, d.rel⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [d.same _ (by decide)]; exact he.frame.saved.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.2
    · have := VS.sub_sound late_low (d.mem.glob 0x778)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨i, hi, e⟩ := this
      rw [← e, UInt8.lt_iff_toNat_lt]
      simp; omega

/-! ## From the exit pipe -/

open Smb.Bound.Sweep (eqByte) in
private theorem arrival_calm : ([(0x0E, 8), (0x747, 0), (0x70B, 0), (0x791, 0), (0x1D, 0), (0xCE, 0x90), (0x416, 0), (0x9F, 0), (0x433, 0), (0x709, 0), (0x70A, 0x28)] : List (UInt16 × UInt8)).all
    (fun d => eqByte Smb.Bound.Sweep.Rise.arrival.g d.1 d.2) = true := by native_decide

private theorem rest_fair : Fair ⟨cat 0x90 0, cat 0 0, 0, 0x28⟩ := .slow (by decide) (by decide) (.inr (by decide))

theorem risen_sound {c : Plan.Core} (h : Risen c) : Sound c.p.ram := by
  have w {a : UInt16} {v : UInt8} (m : (a, v) ∈ ([(0x0E, 8), (0x747, 0), (0x70B, 0), (0x791, 0), (0x1D, 0), (0xCE, 0x90), (0x416, 0), (0x9F, 0), (0x433, 0), (0x709, 0), (0x70A, 0x28)] :
      List (UInt16 × UInt8))) : c.p.ram a = v := h.fits.byte (List.all_eq_true.1 arrival_calm (a, v) m)
  have e : airOf c.p.ram = ⟨cat 0x90 0, cat 0 0, 0, 0x28⟩ := by
    unfold airOf
    rw [w (a := 0xCE) (v := 0x90) (by simp), w (a := 0x416) (v := 0) (by simp), w (a := 0x9F) (v := 0) (by simp), w (a := 0x433) (v := 0) (by simp),
      w (a := 0x709) (v := 0) (by simp), w (a := 0x70A) (v := 0x28) (by simp)]
  refine ⟨⟨⟨?_, e ▸ rest_fair, fun _ => by rw [e]; decide⟩, .inl (w (by simp))⟩, ⟨w (by simp), w (by simp), w (by simp)⟩, .inl (w (by simp))⟩
  rw [w (a := 0x9F) (v := 0) (by simp), w (a := 0x433) (v := 0) (by simp), w (a := 0x70A) (v := 0x28) (by simp)]; decide

/-- The enemies, and his height and speed as long as nothing has interrupted him; or it is late. -/
def Airborne (q : Nat) (c : Plan.Core) : Prop := Herded q c ∧ (SoundOr c.p.ram ∨ 1416 ≤ q)

/-- **`Sound` is carried from the exit pipe on.** -/
theorem sound_carried (ok : runOk = true) (L : Later) (L' : LaterElse) : Carried Airborne where
  start hq l h := ⟨herd_carried.start hq l h, .inl (.inl (risen_sound h))⟩
  next h e t := by
    refine ⟨herd_carried.next h.1 e t, ?_⟩
    rcases h.1 with ⟨n, hn, R⟩ | l
    · rcases h.2 with (S | S) | l
      · exact .inl (((sound_frame ok L L' (by omega) R.entry S R.herd).2 1 _ t).2.ram.2.2)
      · exact absurd e S
      · exact .inr (by omega)
    · exact .inr (by omega)

#print axioms sound_body
#print axioms sound_frame
#print axioms risen_sound
#print axioms sound_carried
end Smb.Level.Surface.Falling
