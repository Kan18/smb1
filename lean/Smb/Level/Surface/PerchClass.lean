import Smb.Level.Surface.PerchDrift
import Smb.Level.Surface.PerchHit
import Smb.Level.Surface.BriskLow
import Smb.Level.Surface.WakeSound

/-!
# A hurt Mario's heights as one class, from the hit to control

`Raised n r`: `Poise` with `K` = 0 (before charge 1416 no push takes him past pixel 3020 while his size changes: `Perched.Tight`), `Edged`, `Late` and `Short`, that he is not `Stuck` once his routine has run, and `Arcs.Drifting` for who has not jumped. It has what `Common.Heights` asks for (`raised_heights`, `CommonHeal.lean`):

* `Raised.same`: a frame that leaves him alone is `Resting`, a little more than `Stood`: a paused frame keeps `$747`, `$70B`, `$70D` and the frame counter, and behind a frame in which he lies `Late` holds (`Resting`; `Area.lies_late` proves it).
* `Raised.next` (`PerchWake.lean`) asks for `n` ≤ 401 (charge 1416) and `Void.Bare` (the two cells of the map that `Opened` leaves open).

`Raised.hit`: the tick that hits him. `Raised.wakes`: the last frame, for `Waking`.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Surface.Perched
open Smb.Level.Surface.Steer (Rove Pulled Jumped Coming)
open Smb.Level.Surface.Arcs (Arc)
open Smb.Level.Play.Hurt (Injured)
open Smb.Bound.Opening33 (readX)

variable {n : Nat} {r r' s : Ram}

/-! ## The numbers of 1-1, in 1/256 pixel -/

/-- Pixel 3020, as in `Lifted`. -/
local notation "stomped" => (773120 : Int)
/-- Pixel 3036 (`Short.wall`). -/
local notation "pushed" => (777216 : Int)
/-- Pixel 3150, as in `Rove.near`. -/
local notation "nearFrom" => (806400 : Int)

/-- **A hurt Mario's heights.** -/
structure Raised (n : Nat) (r : Ram) : Prop where
  poise : Poise 0 n r
  edged : Edged r
  late : Perched.Late r
  short : Perched.Short n r
  /-- `Stuck` is over once his routine has run. -/
  run : 0xF0 ≤ r 0x747 ∨ Unstuck r
  /-- Who has not jumped since the exit pipe. -/
  drift : Steer.Fresh r → Arcs.Drifting n r

/-- **A frame that leaves him alone**: it is paused, or he lies. -/
structure Resting (r r' : Ram) : Prop where
  stood : Idle.Stood r r'
  how : (∀ i ∈ ([0x747, 0x70B, 0x70D, 0x09] : List UInt16), r' i = r i) ∨ 0xF1 ≤ r 0x747 ∧ (r' 0x747 = r 0x747 ∨ r' 0x747 = r 0x747 - 1) ∧ Perched.Late r'

theorem resting_paused (h : Shrink.Paused r r') : Resting r r' :=
  ⟨⟨fun a ha => h a ((by decide : ∀ a ∈ Idle.standing, a ∈ Shrink.idleM.held) a ha), h _ (by decide), .inl (h _ (by decide)), fun _ => h _ (by decide), .inl (h _ (by decide))⟩, .inl fun i hi => h i (by revert i; decide)⟩

theorem unstuck_same (h : Unstuck r) (k : ∀ i ∈ poiseL, r' i = r i) : Unstuck r' := fun one => by
  have a : airOf r' = airOf r := airOf_congr fun i hi => k i (by revert i; decide)
  have s : r' 0x1D = r 0x1D := k _ (by decide)
  exact (h ((k _ (by decide)).symm.trans one)).imp (fun g => ⟨by rw [s, a]; exact g.air, by rw [s, a]; exact g.floor⟩) fun g => g.same fun i hi => k i (by revert i; decide)

theorem Raised.airy (h : Raised n r) : Falling.Airy r := h.poise.aloft.toAiry
theorem Raised.page (h : Raised n r) : r 0xB5 ≤ 1 := h.poise.perch.page
theorem Raised.ready (h : Raised n r) (g : Hale r) (e : r 0x0E = 0xA) (land : r 0x74E ≠ 0) : Readied r := h.poise.ready g (by rw [e]; decide) land

private theorem step_down {u v : UInt8} (h : 0xF1 ≤ u) (e : v = u ∨ v = u - 1) : 0xF0 ≤ v ∧ 240 ≤ v.toNat ∧ 240 ≤ u.toNat := by
  have a : 0xF0 ≤ v := by bv_decide
  have b := UInt8.le_iff_toNat_le.1 a; have d := UInt8.le_iff_toNat_le.1 h
  simp only [show (0xF0 : UInt8).toNat = 240 from rfl, show (0xF1 : UInt8).toNat = 241 from rfl] at b d
  exact ⟨a, by omega, by omega⟩

/-- `Heights.same`: the goombas have moved. -/
theorem Raised.same (S : Resting r r') (h : Raised n r) : Raised (n + 1) r' := by
  have k : ∀ i ∈ poiseL, r' i = r i := fun i hi => S.stood.cells i ((by decide : ∀ i ∈ poiseL, i ∈ Idle.standing) i hi)
  obtain ⟨a, _, b⟩ := Wide.dist_same (r := r) (r' := r') fun i hi => S.stood.cells i (by revert i; decide)
  refine ⟨(h.poise.same k).wait, ?_, ?_, ?_, ?_, fun f => ((h.drift (by unfold Steer.Fresh at f ⊢; rwa [k 0x709 (by decide), k 0x70A (by decide)] at f)).same fun i hi => k i (by revert i; decide)).wait⟩
  · unfold Edged; rw [a, b, Arcs.drop_same fun i hi => k i (by revert i; decide)]; exact h.edged
  · rcases S.how with e | ⟨_, _, l⟩
    · unfold Perched.Late; rw [e 0x747 (by decide), e 0x70B (by decide), e 0x70D (by decide), e 0x09 (by decide)]; exact h.late
    · exact l
  · have h := h.short
    have ed : Perched.edge r' = Perched.edge r := by unfold Perched.edge; rw [a, b]
    unfold Perched.Short at h ⊢
    rw [ed]
    rcases S.how with e | ⟨l, e, _⟩
    · rw [e 0x747 (by decide), e 0x70B (by decide)]
      generalize (if r 0x70B = 0 then (640 * (204 - (r 0x747).toNat : Nat) : Int) else 0) = x at h ⊢
      omega
    · obtain ⟨_, s2, s3⟩ := step_down l e
      have down : (r' 0x747).toNat = (r 0x747).toNat ∨ (r' 0x747).toNat + 1 = (r 0x747).toNat := by
        rcases e with e | e
        · exact .inl (by rw [e])
        · right; rw [e, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show 1 ≤ _; omega)), show (1 : UInt8).toNat = 1 from rfl]; omega
      have := (r 0x747).toNat_lt
      split at h <;> split <;> omega
  · rcases S.how with e | ⟨l, e, _⟩
    · rw [e 0x747 (by decide)]; exact h.run.imp id fun u => unstuck_same u k
    · exact .inl (step_down l e).1

/-- **The tick that hits him**, with a goomba in reach (`Smote.early`). `s`: in normal control at the enemies. -/
theorem Raised.hit (h : Injured s r') (a : Falling.Aloft s) (v : Rove s) (A : Arc n s) (p : Pulled s) (S : Swift s) (w : Low s) (E : Edged r') (early : 2 * Push.px s < 5612 + n) (count : r' 0x747 = 0xFF)
    (D : Steer.Fresh s → Arcs.Drifting n s) : Raised n r' := by
  have Q := Poise.hit h a v A p S w
  refine ⟨Q, E, .inl (by rw [count]; decide), ?_, .inl (by rw [count]; decide), fun f => ?_⟩
  rotate_left
  · -- `$1D` is 1 now, and all else as it was
    have k (i : UInt16) (hi : i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x6D, 0x86, 0x400] : List UInt16)) : r' i = s i := h.same i (by revert i; decide)
    have D := D (by unfold Steer.Fresh at f ⊢; rwa [k 0x709 (by decide), k 0x70A (by decide)] at f)
    have t : Arcs.drop r' = Arcs.drop s := Arcs.drop_same fun i hi => k i (by revert i; decide)
    have w : Arcs.fast r' = Arcs.fast s := Arcs.fast_same (k _ (by decide)) (k _ (by decide))
    have pl : placeR r' = placeR s := by unfold placeR; rw [k 0x6D (by decide), k 0x86 (by decide), k 0x400 (by decide)]
    obtain ⟨pg, pd⟩ := Arcs.fresh_pull f Q.arc.high
    refine ⟨by rw [w]; exact D.slow, fun u => (D.quick (by rw [← w]; exact u)).imp fun m h => Arcs.above_same rfl rfl h t w pg pd, fun far => .inr ⟨by rw [h.state]; decide, ?_⟩⟩
    rcases D.rest (by rw [← pl]; exact far) with ⟨z, b⟩ | ⟨_, k, m, h, l⟩
    · have z : Arcs.fast s = 0 := by
        have w : cat (s 0x9F) (s 0x433) = 0 := (a.row z).2
        unfold Arcs.fast; rw [w]; rfl
      refine ⟨.shoved, 0, ⟨by show (0x3000 : Int) ≤ _; rcases b with b | b <;> omega, by show (-720 : Int) ≤ _; omega, fun u => by have := pg u; show (0x28 : Int) ≤ _; omega, by show (0x28 : Int) ≤ _; omega⟩, ?_⟩
      simp only [Arcs.Origin.reach]
      rw [pl, Steer.px_place]; have := (s 0x400).toNat_lt; omega
    · exact ⟨k, m, Arcs.above_same (by cases k <;> rfl) (by cases k <;> rfl) h t w pg pd, by rw [pl]; exact l⟩
  unfold Perched.Short Perched.edge
  have e : placeR r' = placeR s := by unfold placeR; rw [h.same 0x6D (by decide), h.same 0x86 (by decide), h.same 0x400 (by decide)]
  rw [e, Steer.px_place, count, show (0xFF : UInt8).toNat = 255 from rfl]
  have := (s 0x400).toNat_lt
  split <;> split <;> omega

/-! ## Control again -/

/-- **He is awake left of pixel 3036**, wherever he was hit. -/
theorem Raised.near (h : Raised n r) (hn : n ≤ 401) (c : 0xC9 ≤ r 0x747) : placeR r < pushed := h.short.wall hn c

/-- `$57` may have been stopped. -/
private theorem sane_drift (D : Drift r r') (h : Round.Sane (readX r)) : Round.Sane (readX r') := Steer.sane_kept h D.speed fun i hi => D.own i (by revert i; decide)

/-- **Behind the last frame.** `low`: if he stomps an enemy in it, `$CE` is at `$A6` or more, on the screen, and he is where a goomba can be. -/
theorem Raised.wakes (h : Raised n r) (hn : n ≤ 401) (count : r 0x747 = 0xC9) (D : Drift r r') (T : Steer.Tossed r r') (S : Falling.Sound r') (same : ∀ i ∈ ([0x706, 0x708] : List UInt16), r' i = r i)
    (low : r' 0x9F = 0xFC → r 0x9F < 0x80 → 0xA6 ≤ r' 0xCE ∧ r' 0xB5 = 1 ∧ 2 * Push.px r' < 5613 + n) :
    placeR r' < pushed ∧ ((Rove r' ∧ Arc (n + 1) r' ∧ Pulled r' ∧ (Jumped r' → Coming r')) ∨ Primed r' ∧ r' 0xB5 = 1 ∧ Round.Sane (readX r')) := by
  have P := h.poise
  have pl : placeR r' = placeR r := Steer.place_drift D
  have left : placeR r' < pushed := by rw [pl]; exact h.near hn (by rw [count]; decide)
  refine ⟨left, ?_⟩
  have sn := sane_drift D P.perch.sane
  have un : Unstuck r := h.run.resolve_left fun k => by rw [count] at k; exact absurd k (by decide)
  have b : r' 0xB5 = r 0xB5 := T.elim (fun w => w _ (by decide)) fun w => w.1 _ (by decide) (by decide)
  have st : r' 0x1D = r 0x1D := T.elim (fun w => w _ (by decide)) fun w => w.1 _ (by decide) (by decide)
  have p : (airOf r').p = (airOf r).p := by
    show cat (r' 0xCE) (r' 0x416) = cat (r 0xCE) (r 0x416)
    rcases T with w | w
    · rw [w _ (by decide), w _ (by decide)]
    · rw [w.1 _ (by decide) (by decide), w.1 0x416 (by decide) (by decide)]
  have g : r' 0x709 = r 0x709 := T.elim (fun w => w _ (by decide)) fun w => w.1 _ (by decide) (by decide)
  have d : r' 0x70A = r 0x70A := T.elim (fun w => w _ (by decide)) fun w => w.1 _ (by decide) (by decide)
  have pg : r' 0xB5 ≤ 1 := by rw [b]; exact P.perch.page
  have pul : Pulled r' := P.pulled.same g d
  -- with his footing it is `Rove`
  have done (G : r' 0xB5 = 1 → Grounded r') (L : Lifted r') (A : Arc (n + 1) r') :
      Rove r' ∧ Arc (n + 1) r' ∧ Pulled r' ∧ (Jumped r' → Coming r') := by
    have V : Rove r' := ⟨G, pg, L, sn, fun _ far => absurd far (by omega)⟩
    exact ⟨V, A, pul, fun j => Steer.coming_low S.aloft.toAiry V j (by omega)⟩
  rcases T with w | ⟨w, up, d1, d2⟩
  · -- nothing has moved him
    have a : airOf r' = airOf r := airOf_congr fun i hi => w i (by revert i; decide)
    have A : Arc (n + 1) r' := by
      refine Arc.wait ⟨P.arc.high.congr fun i hi => w i (by revert i; decide), by rw [d]; exact P.arc.pull, fun far => ?_⟩
      rw [pl] at far
      obtain ⟨S1, B⟩ := P.arc.rest far
      have t : Arcs.drop r' = Arcs.drop r := Arcs.drop_same fun i hi => w i (by revert i; decide)
      have f : Arcs.fast r' = Arcs.fast r := Arcs.fast_same (w _ (by decide)) (w _ (by decide))
      refine ⟨fun z => by rw [t, pl]; exact S1 (st.symm.trans z), ?_⟩
      rcases B with B | ⟨k, m, B, l⟩
      · exact .inl (B.congr t f)
      · exact .inr ⟨k, m, B.congr t (Int.le_of_eq f.symm) g d, by rw [pl]; exact l⟩
    by_cases pr : r' 0xB5 = 1 ∧ Primed r'
    · exact .inr ⟨pr.2, pr.1, sn⟩
    refine .inl (done (fun one => ?_) (fun one up => ?_) A)
    · rcases un (b.symm.trans one) with q | q
      · exact ⟨by rw [st, a]; exact q.air, by rw [st, a]; exact q.floor⟩
      · exact absurd ⟨one, q.same fun i hi => by
          by_cases j : i ∈ ([0x706, 0x708] : List UInt16)
          · exact same i j
          · exact w i (by revert i; decide)⟩ pr
    · have L : LiftedBy (256 * 0) r := P.perch.lifted.resolve_left fun q => by
        refine pr ⟨one, q.same fun i hi => ?_⟩
        by_cases j : i ∈ ([0x706, 0x708] : List UInt16)
        · exact same i j
        · exact w i (by revert i; decide)
      rw [a, pl]; exact L.lifted (.inl rfl) (b.symm.trans one) (by unfold Rising at up ⊢; rwa [a, st] at up)
  · -- he has stomped an enemy, and is in the air
    left
    have ne : r 0x1D ≠ 0 := fun z => by
      have k : cat (r 0x9F) (r 0x433) = 0 := (P.aloft.row z).2
      unfold cat at k; generalize r 0x9F = u at *; generalize r 0x433 = v at *; bv_decide
    obtain ⟨c6, one, early⟩ := low up d2
    have dn : (airOf r).w < 0x8000 := by show cat _ _ < _; rw [Skies.cat_80]; exact d2
    have gr : Grounded r := (un (b.symm.trans one)).resolve_right fun q => q.rises dn
    have G : Grounded r' := ⟨fun _ => by rw [p]; exact gr.air ne, fun z => absurd (st.symm.trans z) ne⟩
    have dr : 0xA600 ≤ Arcs.drop r' := by
      rw [Arcs.drop_ce one]; have := UInt8.le_iff_toNat_le.1 c6; rw [show (0xA6 : UInt8).toNat = 166 from rfl] at this; omega
    have f := Arcs.fast_up (q := r') (a := 0xFC) (.inl (by rw [up]; exact UInt8.le_refl _)) (by decide)
    rw [show (0xFC : UInt8).toNat = 252 from rfl] at f
    have K1 : Skies.High r' := by
      refine Skies.Slow.high ⟨⟨by rw [d]; exact P.arc.high.pull.1, ?_⟩, .inl (by rw [up]; decide)⟩ (by rw [one]; decide) (tall_shown (by rw [one]; decide) pg)
      have := P.arc.high.pull.2
      rw [g]; exact this.elim .inl fun k => absurd k (by
        unfold cat; generalize r 0x9F = u at *; generalize r 0x433 = v at *; intro k; bv_decide)
    refine done (fun _ => G) (fun _ rise => .inr ⟨0, ?_, .start ?_ (G.air (by rw [st]; exact ne)) ?_⟩) ⟨K1, by rw [d]; exact P.arc.pull, fun _ => ⟨fun z => absurd (st.symm.trans z) ne, .inl (Arcs.Calm.of 1024 (by omega) (by omega) (by omega))⟩⟩
    · have := Steer.px_place r'; have := (r' 0x400).toNat_lt; omega
    · show 0xFC00 ≤ cat (r' 0x9F) (r' 0x433) ∧ cat (r' 0x9F) (r' 0x433) ≤ 0xFCFF
      rw [up]; generalize r' 0x433 = v; unfold cat; constructor <;> bv_decide
    · show r' 0x709 ≤ r' 0x70A
      rcases pul with j | ⟨j, j' | j'⟩
      · exact (by decide : ∀ p ∈ FrontOf.pulls, p.1 ≤ p.2) _ j
      · rw [j', j]; decide
      · rw [j', j]; decide

/-- **`Drifting` behind the last frame**: his arc goes on, or he has stomped a goomba. -/
theorem Raised.drifts (h : Raised n r) (D : Drift r r') (T : Steer.Tossed r r') (low : r' 0x9F = 0xFC → r 0x9F < 0x80 → 0xA6 ≤ r' 0xCE ∧ r' 0xB5 = 1 ∧ 2 * Push.px r' < 5613 + n)
    (A : Arc (n + 1) r') (f : Steer.Fresh r') : Arcs.Drifting (n + 1) r' := by
  rcases T with w | ⟨w, up, d1, d2⟩
  · refine ((h.drift (by unfold Steer.Fresh at f ⊢; rwa [w 0x709 (by decide), w 0x70A (by decide)] at f)).same fun i hi => ?_).wait
    by_cases j : i ∈ Steer.heightC
    · exact w i j
    · exact D.own i (by revert i; decide)
  obtain ⟨c6, one, early⟩ := low up d2
  obtain ⟨pg, pd⟩ := Arcs.fresh_pull f A.high
  have t : 0xA600 ≤ Arcs.drop r' := by
    rw [Arcs.drop_ce one]; have := UInt8.le_iff_toNat_le.1 c6; rw [show (0xA6 : UInt8).toNat = 166 from rfl] at this; omega
  have v := Arcs.fast_up (q := r') (a := 0xFC) (.inl (by rw [up]; exact UInt8.le_refl _)) (by decide)
  rw [show (0xFC : UInt8).toNat = 252 from rfl] at v
  have B : Arcs.Above Arcs.Origin.stomp.start 0 r' := ⟨by show (0x6800 : Int) ≤ _; omega, by show (-1024 : Int) ≤ _; omega, fun u => by have := pg u; show (0x28 : Int) ≤ _; omega, by show (0x28 : Int) ≤ _; omega⟩
  have ne : r 0x1D ≠ 0 := fun z => by
    have k : cat (r 0x9F) (r 0x433) = 0 := (h.poise.aloft.row z).2
    unfold cat at k; generalize r 0x9F = u at *; generalize r 0x433 = v at *; bv_decide
  refine ⟨by omega, fun _ => ⟨0, B⟩, fun _ => .inr ⟨by rw [w 0x1D (by decide) (by decide)]; exact ne, .stomp, 0, B, ?_⟩⟩
  simp only [Arcs.Origin.reach]
  rw [Steer.px_place]; have := (r' 0x400).toNat_lt; push_cast; omega

#print axioms Raised.drifts
#print axioms Raised.same
#print axioms Raised.hit
#print axioms Raised.wakes
end Smb.Level.Surface.Common
