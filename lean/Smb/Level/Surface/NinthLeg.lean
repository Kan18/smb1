import Smb.Level.Surface.EightLeg
import Smb.Level.Surface.EightStill

/-!
# The ninth frame from pixel 3155's node, as a leg

`ninth_leg`: from `Fitted 8` behind the first eight, one more frame that is not paused. He may take the pole in it, at any height: `Onto` from what is known in front of that tick
(`Takes9`), and `GrippedBy 0`, as it is move 9; or he does not, and `Free` holds (`Goes9`). One tick is `Nearing.ends`, which asks for no map; a paused one keeps `Fitted 8` (`Fitted.still`) and, by `Maps9`, `Y`.

`nine_leg_short` puts the two legs together from small Mario's node. The grab is `Hold k` with `w + 125 ≤ k`, `GrippedBy w`: what `GrippedBy.took` in `NineStart` asks for `Took k N`.
In the first eight moves it is `Hold 133` and `w` = 8, in the ninth `Hold k` for any `k` from 125 on and `w` = 0.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit Stride
open Smb.Level.Surface.Steer (Fitted)

variable {X Y Z Onto Onto' Free : Smb.Level.Cls} {Hold : Nat → Smb.Level.Cls}

/-- `Maps8`, and a frame in which nothing moves keeps `Y` behind the eighth too. -/
structure Maps9 (X Y : Smb.Level.Cls) : Prop extends Maps8 X Y where
  still : ∀ {n q c c'}, 1254 ≤ q → q < 1416 → Nearing q c → X q c → Fitted 8 n c → Y q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 → c'.p.ram 0x09 = c.p.ram 0x09 → Y (q + 1) c'

/-- **What the ninth move says in which he takes the pole.** -/
def Takes9 (X Y Onto : Smb.Level.Cls) : Prop := ∀ {n q c c'}, n ≤ 401 → Fitted 8 n c → Nearing q c → X q c → Y q c → X (q + 1) c' → Tick oneOne c 1 c' → Clings (q + 1) c' → Onto (q + 1) c'

/-- **What the ninth move says that ends in normal control.** -/
def Goes9 (X Y Free : Smb.Level.Cls) : Prop := ∀ {n q c c'}, Fitted 8 n c → Nearing q c → X q c → Y q c → X (q + 1) c' → Tick oneOne c 1 c' → Nearing (q + 1) c' → Free (q + 1) c'

/-- **The ninth move.** -/
theorem ninth_leg (A : CarriedOn X) (Mp : Maps9 X Y) (Fr : GrabFree) (grab : Takes9 X Y Onto) (goes : Goes9 X Y Free) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => Loose N E M q c ∧ X q c ∧ Y q c ∧ ∃ n, 1015 + n ≤ q ∧ Fitted 8 n c)
      fun q c => (Loose (N + 1) E M q c ∧ X q c ∧ Free q c) ∨ (Onto q c ∧ GrippedBy 0 N E M q c.p.ram) ∨ Rest X q c := by
  let On : Smb.Level.Cls := fun q c => (Loose (N + 1) E M q c ∧ X q c ∧ Free q c) ∨ (Onto q c ∧ GrippedBy 0 N E M q c.p.ram) ∨ Rest X q c
  let I : Smb.Level.Cls := fun q c => q < 1416 ∧ ∃ n, Riding8 X Y N E M q 8 n c
  let B : Smb.Level.Cls := fun q c => (1416 ≤ q ∧ Nearing q c) ∨ (1246 ≤ q ∧ Timely q c ∧ Arrested c ∧ X q c)
  have tail : Leg oneOne 1910 B On := (late_rest.or (halted_rest A)).mono (fun _ _ h => h) fun _ _ _ h => .inr (.inr h)
  have main : Leg oneOne 1910 I On := by
    refine Leg.comp (B := B) (Leg.of_inv I (fun _ _ h => h) (fun q c hq ⟨_, n, h⟩ => ((⟨h.timely, h.fits.calm⟩ : Nearing q c).next hq).1)
      fun q c m c' hq ⟨hi, n, h⟩ t _ => ?_) tail
    have lo := h.late
    have rm := h.room
    have near : Nearing q c := ⟨h.timely, h.fits.calm⟩
    obtain ⟨rfl, T, sk⟩ := (near.next hq).2 m c' t
    have play := T.entry.ram.mem.base.2.1
    have x' : X (q + 1) c' := A.next h.along (by unfold Gone Leaves; rw [near.calm.engine]; decide) t
    have ph' := Area.tied last_fits near.entry near.untouched.timer near.idle near.untouched.task near.calm.timer (near.toTimely.hundred hq) h.moves t play
    obtain ⟨ra, w⟩ := h.fits.ranged (Nat.le_refl 8) near.entry.ram.mem
    cases ((near.ends ra (by decide) w).2 1 c' t).2 with
    | free calm _ =>
      rcases ph' with ph' | ⟨nine, ph'⟩
      · exact .inr (.inr (.inl ⟨⟨⟨T, calm⟩, by omega, by rw [show N + 1 + 8 = N + 8 + 1 by omega]; exact ph'⟩, x', goes h.fits near h.along h.map x' t ⟨T, calm⟩⟩))
      · by_cases l : q + 1 < 1416
        · exact .inl ⟨l, n, h.fits.still (by omega) t calm.engine nine, T, x', Mp.still (by omega) hi near h.along h.fits h.map t calm.engine nine, by omega, by omega, ph'⟩
        · exact .inr (.inl (.inl ⟨by omega, T, calm⟩))
    | grabs on =>
      exact .inr (.inr (.inr (.inl ⟨grab (by omega) h.fits near h.along h.map x' t ⟨T, on, Fr near hq t on⟩, gripped_from near hq h.moves (by omega) t play on⟩)))
    | leaves e =>
      rcases e with e | e
      · exact .inr (.inr (.inr (.inr (T.sunk (by omega) (sk e)))))
      · exact .inr (.inr (.inr (.inr (T.dead (by omega) e))))
    | halts a => exact .inr (.inl (.inr ⟨by omega, T, a, x'⟩))
  refine (main.or tail).mono (fun q c ⟨L, x, y, n, hn, f⟩ => ?_) fun _ _ _ h => h
  by_cases l : q < 1416
  · exact .inl ⟨l, n, f, L.toTimely, x, y, L.since, hn, L.moves⟩
  · exact .inr (.inl ⟨by omega, L.toNearing⟩)

/-- **The first nine frames.** -/
theorem nine_leg (A : CarriedOn X) (Mp : Maps9 X Y) (Fr : GrabFree) (grab : Takes8 X Y Onto) (grab' : Takes9 X Y Onto') (goes : Goes9 X Y Free) (N E M : Nat) :
    Leg oneOne 1910 (Starts8 X Y N E M) fun q c =>
      (Loose (N + 1) E M q c ∧ X q c ∧ Free q c) ∨ (Onto q c ∧ GrippedBy 8 N E M q c.p.ram) ∨ (Onto' q c ∧ GrippedBy 0 N E M q c.p.ram) ∨ Rest X q c :=
  Leg.comp (B := fun q c => Loose N E M q c ∧ X q c ∧ Y q c ∧ ∃ n, 1015 + n ≤ q ∧ Fitted 8 n c)
    ((eight_leg_fitted A Mp.toMaps8 Fr grab N E M).mono (fun _ _ h => h) fun _ _ _ h => h.imp id fun h => .inr (h.imp id .inr))
    ((ninth_leg A Mp Fr grab' goes N E M).mono (fun _ _ h => h) fun _ _ _ h => h.imp id .inr)

/-- **The first nine frames from small Mario's node**, with the frames `k` from the grab to the castle's door. -/
theorem nine_leg_short (A : CarriedOn X) (Mp : Maps9 X Y) (Fr : GrabFree) (grab : Takes8 X Y (Hold 133)) (grab' : Takes9 X Y fun q c => ∃ k, 125 ≤ k ∧ Hold k q c)
    (goes : Goes9 X Y Free) (start : ∀ {q c}, ShortWith X q c → Z q c → Y q c ∧ ∃ n, 1015 + n ≤ q ∧ Fitted 0 n c) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => (ShortWith X q c ∧ Z q c) ∧ Tied N E M q c.p.ram) fun q c =>
      (Loose (N + 1) E M q c ∧ X q c ∧ Free q c) ∨ (∃ k w, w + 125 ≤ k ∧ Hold k q c ∧ GrippedBy w N E M q c.p.ram) ∨ Rest X q c :=
  (nine_leg (Onto' := fun q c => ∃ k, 125 ≤ k ∧ Hold k q c) A Mp Fr grab grab' goes N E M).mono (fun q c ⟨⟨s, z⟩, ph⟩ => by
    obtain ⟨lo, h⟩ := short_nearing s
    obtain ⟨y, f⟩ := start s z
    exact ⟨f, h.toTimely, lo, ph, s.2.2, y⟩) fun q c _ h => by
    rcases h with h | ⟨o, g⟩ | ⟨⟨k, hk, o⟩, g⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨133, 8, by decide, o, g⟩)
    · exact .inr (.inl ⟨k, 0, by omega, o, g⟩)
    · exact .inr (.inr h)

#print axioms ninth_leg
#print axioms nine_leg
#print axioms nine_leg_short
end Smb.Level.Surface.Wide
