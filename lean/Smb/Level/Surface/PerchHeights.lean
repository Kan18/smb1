import Smb.Level.Surface.PerchState
import Smb.Level.Surface.EdgeArc
import Smb.Level.Surface.PulledTick
import Smb.Level.Surface.AcheWhole

/-!
# A hurt Mario's heights over one frame, from what his routine and the collision do

`Poise K n r`: `Aloft`, `Perch` with `K` pixels, `Arc n` (with `High` in it), `Pulled`, `Swift` (only the jump with a run-up is faster upwards than 4 pixels a frame) and `Low` (who has not jumped and rises fast is low).

* `Poise.moves`: a frame that moves him (`$70B` = 0) keeps it, with `n` + 1, and he is `Grounded` behind it.
* `Poise.sizes`: a frame that does not (`$70B` = 1) keeps it too, left of pixel 3037. A wall can push him by a pixel while the jump stands still, but then he is not above the last stair, and goes on as from a jump off it (`Way.anew`).

`q` is his state in front of the collision, `e` the end of the frame.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Soon Smb.Level.Surface.Steer Smb.Level.Surface.Arcs
open Smb.Level.Surface.Skies (High Slow)
open Smb.Level.Surface.Falling (Airy Aloft)
open Smb.Level.Surface.Round (Sane)
open Smb.Bound.Opening33 (X readX source)
open Smb.Bound.SpeedLink (hc)

variable {K n : Nat} {r q e : Ram}

/-! ## The collision -/

/-- What only a push changes, and what tells his speed on. -/
structure Aside (q e : Ram) : Prop where
  shift : Shrink.Shift q e
  sub : e 0x400 = q 0x400
  five : ∀ i ∈ Steer.five, e i = q i

theorem Aside.speed (h : Aside q e) : e 0x57 = q 0x57 ∨ e 0x57 = 0 := h.shift.imp (·.1) (·.1)
theorem Aside.near (h : Aside q e) (lo : 256 ≤ placeR q) (hi : placeR q < 16776960) : By1 q e ∧ Pushes q e := by
  have b : Push.px e = Push.px q ∨ Push.px e + 1 = Push.px q ∨ Push.px e = Push.px q + 1 ∧ (q 0x57 = 0 ∨ 0x80 ≤ q 0x57) := by
    have p : 1 ≤ Push.px q ∧ Push.px q < 65535 := by
      have := (q 0x400).toNat_lt
      rw [px_place] at lo hi; omega
    rcases h.shift with ⟨_, a, b⟩ | ⟨_, ⟨_, k⟩ | ⟨v, k⟩⟩
    · exact .inl (by unfold Push.px; rw [a, b])
    · exact .inr (.inl (by omega))
    · refine .inr (.inr ⟨by omega, ?_⟩)
      generalize q 0x57 = u at v; bv_decide
  refine ⟨⟨h.sub, b.imp id (·.imp id (·.1))⟩, ?_⟩
  unfold Pushes
  rw [px_place, px_place, h.sub]
  rcases b with b | b | ⟨b, v⟩
  · left; omega
  · left; omega
  · exact .inr ⟨v, by omega⟩

theorem touch_aloft (T : Touch q e) (h : Aloft q) : Aloft e := by
  have g : e 0x416 = q 0x416 := T.kept _ (by decide)
  have g1 : e 0x709 = q 0x709 := T.kept _ (by decide)
  have g2 : e 0x70A = q 0x70A := T.kept _ (by decide)
  rcases T.air with u | l
  · have st : e 0x1D = 0 ∨ e 0x1D = 1 ∨ e 0x1D = 2 := by
      rcases u.st with k | k
      · rw [k]; exact h.state
      · exact .inr k
    have s : e 0x1D = q 0x1D ∨ e 0x1D ≠ 0 := u.st.imp id fun k => by rcases k with k | k <;> rw [k] <;> decide
    refine ⟨?_, st⟩
    rcases u.v with v | ⟨hi, v⟩
    · refine h.toAiry.keeps (fun i hi => ?_) s
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact u.y
      · exact g
      · exact v
      · exact u.f
      · exact g1
      · exact g2
    · -- first the head, then `$1D`
      let m : Ram := fun i => if i = 0x1D then q 0x1D else e i
      have m1 {i : UInt16} (k : i ≠ 0x1D) : m i = e i := ite_eq_right k
      have mD : m 0x1D = q 0x1D := ite_eq_left rfl
      have a : Airy m := h.toAiry.hits hi (by rw [m1 (by decide)]; exact v.elim (fun a => .inr (.inl a)) fun v => v.elim .inl fun v => .inr (.inr v)) fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (m1 (by decide)).trans u.y
        · exact (m1 (by decide)).trans g
        · exact (m1 (by decide)).trans u.f
        · exact (m1 (by decide)).trans g1
        · exact (m1 (by decide)).trans g2
        · exact mD
      exact a.keeps (fun i hi => (m1 (by revert i; decide)).symm) (by rw [mD]; exact s)
  · exact ⟨h.toAiry.lands l.y l.v l.f fun i hi => T.kept i (by revert i; decide), .inl l.st⟩

theorem touch_slow (T : Touch q e) (h : Slow q) : Slow e := by
  obtain ⟨⟨p1, p2⟩, s⟩ := h
  have g1 : e 0x709 = q 0x709 := T.kept _ (by decide)
  have g2 : e 0x70A = q 0x70A := T.kept _ (by decide)
  rcases T.air with u | l
  · rcases u.v with v | ⟨hi, v⟩
    · exact ⟨⟨by rw [g2]; exact p1, by rw [g1, v, u.f]; exact p2⟩, by rw [v]; exact s⟩
    · refine ⟨⟨by rw [g2]; exact p1, .inl (by rw [g1]; exact p2.resolve_right (Skies.cat_up hi))⟩, ?_⟩
      rcases v with v | v | v <;> rw [v] <;> decide
  · exact ⟨⟨by rw [g2]; exact p1, .inr (by rw [l.v, l.f]; decide)⟩, .inr (by rw [l.v]; decide)⟩

/-- In the air as he was: what is known where there is nothing to land on. -/
def Hangs (q e : Ram) : Prop := e 0x1D ≠ 0 ∧ ∀ i ∈ ([0xCE, 0x9F, 0x433] : List UInt16), e i = q i

private theorem on_page {b : UInt8} (z : b ≠ 0) (p : b ≤ 1) (c m : UInt8) : 0x810000 ≤ high24 b c m := by unfold high24; bv_decide

theorem tall_shown (z : r 0xB5 ≠ 0) (p : r 0xB5 ≤ 1) : 0x810000 ≤ (tall r).toNat := UInt32.le_iff_toNat_le.1 (on_page z p (r 0xCE) (r 0x416))

theorem touch_high (T : Touch q e) (h : High q) (page : q 0xB5 ≤ 1) (sky : q 0xB5 = 0 → Hangs q e) : High e := by
  have b : e 0xB5 = q 0xB5 := T.kept _ (by decide)
  by_cases z : q 0xB5 = 0
  · obtain ⟨air, k⟩ := sky z
    have kc : e 0xCE = q 0xCE := k _ (by decide)
    have k9 : e 0x9F = q 0x9F := k _ (by decide)
    have kf : e 0x433 = q 0x433 := k _ (by decide)
    have t : tall e = tall q := tall_congr fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact b
      · exact kc
      · exact T.kept _ (by decide)
    exact ⟨by rw [T.kept 0x70A (by decide), T.kept 0x709 (by decide), k9, kf]; exact h.pull, by rw [k9]; exact h.speed, fun o => absurd o air, by rw [t, k9, kf]; exact h.climb⟩
  · exact (touch_slow T h.slow).high (by rw [b]; exact z) (tall_shown (by rw [b]; exact z) (by rw [b]; exact page))

theorem touch_bends (T : Touch q e) : Bends q e := by
  refine ⟨⟨T.kept _ (by decide), T.kept _ (by decide), T.kept _ (by decide), T.kept _ (by decide)⟩, ?_⟩
  rcases T.air with u | l
  · rcases u.v with v | ⟨_, v⟩
    · exact .inl ⟨u.y, v, u.f⟩
    · refine .inr ⟨.inl u.y, ?_⟩
      rcases v with v | v | v <;> rw [v] <;> decide
  · exact .inr ⟨.inr l.y, .inr (by rw [l.v]; decide)⟩

/-- Pixel 3136: up to here there is the map for `Bald`. -/
local notation "stairsEnd" => (802816 : Int)

theorem free_skips (page : q 0xB5 ≤ 1) (hi : placeR q < stairsEnd) (T : Touch q e) (skip : q 0xB5 = 0 ∨ q 0xB5 = 1 ∧ Bald q → Hangs q e) : Free q → Skips q e := by
  have go (k : q 0xB5 = 0 ∨ q 0xB5 = 1 ∧ Bald q) : Skips q e := by
    obtain ⟨a, s⟩ := skip k
    refine ⟨a, fun i hi => ?_, .inl (Int.le_of_eq ?_)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact T.kept _ (by decide)
      · exact s _ (by decide)
      · exact T.kept _ (by decide)
    · exact (fast_same (s _ (by decide)) (s _ (by decide))).symm
  rintro (z | b | ⟨p, _⟩)
  · exact go (.inl z)
  · rcases byte_two page with k | k
    · exact go (.inl k)
    · exact go (.inr ⟨k, b⟩)
  · have := p.1.1; omega

/-! ## Speeds above 4 pixels a frame -/

/-- **Only the jump with a run-up goes faster upwards than 4 pixels a frame**, and it has its own gravities. Nothing else in play gives such a speed: a stomp gives 4, a brick 2. -/
def Swift (r : Ram) : Prop := 0x80 ≤ r 0x9F → r 0x9F < 0xFC → 0x28 ≤ r 0x709 ∧ 0x90 ≤ r 0x70A

theorem Swift.same (h : Swift r) (k : ∀ i ∈ ([0x9F, 0x709, 0x70A] : List UInt16), q i = r i) : Swift q := by
  unfold Swift; rw [k 0x9F (by decide), k 0x709 (by decide), k 0x70A (by decide)]; exact h

private theorem leap_swift {q : Ram} {p : UInt16} {xa : UInt8} (a : airOf q = leap p xa ∨ airOf q = airMove (leap p xa) false) : Swift q := by
  intro u v
  have w : cat (q 0x9F) (q 0x433) = (airOf q).w := rfl
  show 0x28 ≤ (airOf q).g ∧ 0x90 ≤ (airOf q).d
  have b : (airOf q).w < 0xFC00 := by rw [← w]; unfold cat; generalize q 0x9F = a at *; generalize q 0x433 = b at *; bv_decide
  rcases a with a | a <;> rw [a] at b ⊢ <;> simp only [airMove, leap, cat, tbl7, jumpClass, Smb.Routine.gravityVel, Bool.false_eq_true, ite_false] at b ⊢ <;> bv_decide

private theorem way_swift {a b : AirS} (h : b ∈ airWays a) (v : a.w < 0x600 ∨ 0xFB00 ≤ a.w) (u : 0x8000 ≤ b.w) (l : b.w < 0xFC00) : 0x8000 ≤ a.w ∧ a.w < 0xFC00 ∧ b.d = a.d ∧ (b.g = a.g ∨ b.g = a.d) := by
  unfold airWays at h
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 h
  cases f <;> simp only [airMove, Smb.Routine.gravityVel, Bool.false_eq_true, ite_false, ite_true] at u l ⊢
  · refine ⟨?_, ?_, trivial, .inl trivial⟩ <;> bv_decide
  · refine ⟨?_, ?_, trivial, .inr trivial⟩ <;> bv_decide

/-- **His routine keeps it.** -/
theorem Swift.moves (h : Swift r) (d : Fall.Dry r) (n : r 0x0E ≠ 0x0B) (f : Fall.Falls r) (K : High r) (a : airOf q = airOf (moveRam r)) : Swift q := by
  have back (k : Swift (moveRam r)) : Swift q := k.same fun i hi => by
    have e9 : cat (q 0x9F) (q 0x433) = cat (moveRam r 0x9F) (moveRam r 0x433) := congrArg AirS.w a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · unfold cat at e9; generalize q 0x9F = a at *; generalize q 0x433 = b at *; generalize moveRam r 0x9F = c at *; generalize moveRam r 0x433 = d at *; bv_decide
    · exact congrArg AirS.g a
    · exact congrArg AirS.d a
  refine back ?_
  rcases Falling.air_goes d n f.state with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
  · have w : cat (moveRam r 0x9F) (moveRam r 0x433) = cat (r 0x9F) (r 0x433) := congrArg AirS.w e
    refine h.same fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · unfold cat at w; generalize moveRam r 0x9F = a at *; generalize moveRam r 0x433 = b at *; generalize r 0x9F = c at *; generalize r 0x433 = d at *; bv_decide
    · exact congrArg AirS.g e
    · exact congrArg AirS.d e
  · exact leap_swift (.inr e)
  · intro u v
    have hw : (airOf r).w < 0x600 ∨ 0xFB00 ≤ (airOf r).w := by
      show cat _ _ < _ ∨ _ ≤ cat _ _
      rcases K.speed with k | k
      · right; rw [Skies.cat_fb]; exact k
      · left; exact Skies.cat_6 _ _ ((vok_byte f.speed).resolve_left (by revert k; generalize r 0x9F = x; intro k; bv_decide))
    have w : (airOf (moveRam r)).w = cat (moveRam r 0x9F) (moveRam r 0x433) := rfl
    obtain ⟨a1, a2, a3, a4⟩ := way_swift e hw (by rw [w]; unfold cat; generalize moveRam r 0x9F = a at *; generalize moveRam r 0x433 = b; bv_decide)
      (by rw [w]; unfold cat; generalize moveRam r 0x9F = a at *; generalize moveRam r 0x433 = b; bv_decide)
    have w' : (airOf r).w = cat (r 0x9F) (r 0x433) := rfl
    rw [w'] at a1 a2
    obtain ⟨g, dd⟩ := h (by unfold cat at a1; generalize r 0x9F = a at *; generalize r 0x433 = b at *; bv_decide) (by unfold cat at a2; generalize r 0x9F = a at *; generalize r 0x433 = b at *; bv_decide)
    show 0x28 ≤ (airOf (moveRam r)).g ∧ 0x90 ≤ (airOf (moveRam r)).d
    rw [a3]
    refine ⟨?_, dd⟩
    rcases a4 with k | k <;> rw [k]
    · exact g
    · exact UInt8.le_trans (by decide) dd

theorem Swift.sizes (h : Swift r) (S : Sizes r q) : Swift q := by
  rcases S.how with ⟨_, a, _⟩ | ⟨_, _, a, _⟩
  · have w : cat (q 0x9F) (q 0x433) = cat (r 0x9F) (r 0x433) := congrArg AirS.w a
    refine h.same fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · unfold cat at w; generalize q 0x9F = a at *; generalize q 0x433 = b at *; generalize r 0x9F = c at *; generalize r 0x433 = d at *; bv_decide
    · exact congrArg AirS.g a
    · exact congrArg AirS.d a
  · exact leap_swift (.inl a)

theorem Swift.touch (h : Swift q) (T : Touch q e) : Swift e := by
  intro u v
  rw [T.kept 0x709 (by decide), T.kept 0x70A (by decide)]
  rcases T.air with a | l
  · rcases a.v with k | ⟨_, k | k | k⟩
    · rw [k] at u v; exact h u v
    · rw [k] at u; exact absurd u (by decide)
    · rw [k] at u; exact absurd u (by decide)
    · rw [k] at v; exact absurd v (by decide)
  · rw [l.v] at u; exact absurd u (by decide)

/-! ## Who has not jumped -/

/-- **Who has not jumped, and rises faster than 2.9 pixels a frame**, does not get above `$CE` = 8: a goomba has just sent him up, and those are low. -/
def Low (r : Ram) : Prop := Steer.Fresh r → Arcs.fast r < -753 → Arcs.Calm r

theorem Low.same (h : Low r) (t : drop q = drop r) (w : Arcs.fast q = Arcs.fast r) (g : q 0x709 = r 0x709) (d : q 0x70A = r 0x70A) : Low q := by
  intro f u
  exact (h (by unfold Steer.Fresh at f ⊢; rwa [g, d] at f) (by omega)).congr t w

theorem Low.moves (h : Low r) (pl : Pulled r) (H : High r) (p : 0x28 ≤ (r 0x70A).toNat) (R : Rise r q) : Low q := by
  intro f u
  cases R with
  | stand _ _ w _ => exact absurd u (by omega)
  | jump _ d _ => have := f.1; rw [this] at d; exact absurd d (by decide)
  | fly _ g =>
    have w := g.w
    have fr : Steer.Fresh r := pl.resolve_left fun j => by
      have a : r 0x70A = 0x28 := g.d.symm.trans f.1
      unfold Jumped at j
      rw [a] at j
      exact absurd rfl ((by decide : ∀ p ∈ FrontOf.pulls, p.2 ≠ 0x28) _ j)
    exact (h fr (by omega)).flight g (pull_of H) (by omega)

theorem Low.touch (h : Low q) (T : Touch q e) : Low e := by
  have fall {v : UInt8} (k : e 0x9F = v) (a : 0xFE ≤ v ∨ v < 0x80) (u : Arcs.fast e < -753) : False := by
    have := fast_up (q := e) (a := 0xFE) (by rw [k]; exact a) (by decide)
    rw [show (0xFE : UInt8).toNat = 254 from rfl] at this; omega
  intro f u
  rcases T.air with a | l
  · rcases a.v with k | ⟨_, k | k | k⟩
    · exact h.same (drop_same fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · exact T.kept _ (by decide)
        · exact a.y
        · exact T.kept _ (by decide)) (fast_same k a.f) (T.kept _ (by decide)) (T.kept _ (by decide)) f u
    · exact (fall k (by decide) u).elim
    · exact (fall k (by decide) u).elim
    · exact (fall k (by decide) u).elim
  · exact (fall l.v (by decide) u).elim

/-! ## Together -/

/-- **His heights while he is hurt.** -/
structure Poise (K n : Nat) (r : Ram) : Prop where
  aloft : Aloft r
  /-- `K` pixels: what walls and the screen's edge have added to his place while a jump stood still. -/
  perch : Perch (256 * K) r
  arc : Arc n r
  pulled : Pulled r
  swift : Swift r
  low : Low r

def poiseL : List UInt16 := [0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x706, 0x708, 0x6D, 0x86, 0x400, 0x57, 0x705, 0x33, 0x45, 0x700, 0x703]

theorem perch_same (h : Perch K r) (k : ∀ i ∈ poiseL, q i = r i) : Perch K q := by
  have a : airOf q = airOf r := airOf_congr fun i hi => k i (by revert i; decide)
  have p : placeR q = placeR r := by unfold placeR; rw [k 0x6D (by decide), k 0x86 (by decide), k 0x400 (by decide)]
  have s : q 0x1D = r 0x1D := k _ (by decide)
  have b : q 0xB5 = r 0xB5 := k _ (by decide)
  have pr (h : Primed r) : Primed q := ⟨s.trans h.up, by rw [a]; exact h.air, by rw [k 0x708 (by decide), k 0xCE (by decide)]; exact h.origin, (k _ (by decide)).trans h.gap⟩
  refine ⟨fun one => ?_, by rw [b]; exact h.page, h.lifted.imp pr fun L one up => ?_, ?_⟩
  · rcases h.foot (b.symm.trans one) with g | g | g
    · exact .inl ⟨by rw [s, a]; exact g.air, by rw [s, a]; exact g.floor⟩
    · exact .inr (.inl ⟨by rw [s]; exact g.up, by rw [a]; exact g.low, by rw [a]; exact g.high, by rw [a]; exact g.still⟩)
    · exact .inr (.inr (pr g))
  · rw [a, p]
    exact L (b.symm.trans one) (by unfold Rising at up ⊢; rwa [a, s] at up)
  · have x : readX q = readX r := by
      unfold readX; rw [k 0x57 (by decide), k 0x705 (by decide), k 0x33 (by decide), k 0x45 (by decide), k 0x700 (by decide), k 0x703 (by decide)]
    rw [x]; exact h.sane

/-- **It hangs on his cells only.** -/
theorem Poise.same (h : Poise K n r) (k : ∀ i ∈ poiseL, q i = r i) : Poise K n q :=
  ⟨h.aloft.kept (fun i hi => k i (by revert i; decide)) (.inl (k _ (by decide))), perch_same h.perch k, h.arc.same fun i hi => k i (by revert i; decide), h.pulled.same (k _ (by decide)) (k _ (by decide)), h.swift.same fun i hi => k i (by revert i; decide),
    h.low.same (drop_same fun i hi => k i (by revert i; decide)) (fast_same (k _ (by decide)) (k _ (by decide))) (k _ (by decide)) (k _ (by decide))⟩
/-- **`K` is 0** while he is left of pixel 3020. -/
theorem Poise.near (h : Poise K n r) (p : placeR r < 773120) : Poise 0 n r := ⟨h.aloft, ⟨h.perch.foot, h.perch.page, h.perch.lifted.imp id fun L => (L.lifted (.inr p)).by0, h.perch.sane⟩, h.arc, h.pulled, h.swift, h.low⟩
/-- A later time asks for less. -/
theorem Poise.wait (h : Poise K n r) : Poise K (n + 1) r := ⟨h.aloft, h.perch, h.arc.wait, h.pulled, h.swift, h.low⟩

/-- What the collision and the rest of the frame are known to do. -/
structure Lets (q e : Ram) : Prop where
  touch : Touch q e
  aside : Aside q e
  skip : q 0xB5 = 0 ∨ q 0xB5 = 1 ∧ Bald q → Hangs q e
  /-- Above the screen, and high up over the stairs, no wall pushes him. -/
  stay : q 0xB5 = 0 ∨ q 0xB5 = 1 ∧ Bald q ∧ q 0xCE < 0x30 → placeR e = placeR q

/-! ## `$70B` = 0 -/

private theorem page_moves {h h' c c' m m' : UInt8} (k : h ≤ 1) (t : h = 0 → 0x808D00 ≤ high24 h c m) (u : h = 1 → cat c m < 0xB100) (n : Near24 (high24 h c m) (high24 h' c' m')) : h' ≤ 1 := by
  unfold Near24 high24 at n
  unfold high24 at t
  unfold cat at u
  bv_decide

theorem perch_low (P : Perch K r) (one : r 0xB5 = 1) : (airOf r).p < 0xB100 := by
  rcases P.foot one with g | g | g
  · by_cases z : r 0x1D = 0
    · exact g.floor z
    · exact UInt16.lt_trans (g.air z) (by decide)
  · exact g.high
  · rw [g.word]; decide

/-- His routine as numbers. -/
theorem Poise.rises (P : Poise K n r) (e8 : r 0x0E = 8) (z : r 0x70B = 0) (st : Play.Stepped r q) : Rise r q := by
  have d := st.dry
  have f : Fall.Falls r := ⟨P.aloft.speed, P.aloft.state⟩
  have ag : AgreeM q (moveRam r) := st.agree ⟨f.state, Fall.walks d f z⟩
  have H : High r := P.arc.high
  have R : Rise r (moveRam r) := rise d e8 f H P.perch.page (fun s => (P.aloft.row s).2) fun s =>
    perch_low P.perch ((byte_two P.perch.page).resolve_left (H.stands s))
  exact R.congr fun i hi => ⟨rfl, ag i (by revert i; decide)⟩
/-- Who has the gravity of one who has not jumped has not jumped. -/
theorem Poise.fresh (P : Poise K n r) (g : r 0x70A = 0x28) : Steer.Fresh r := P.pulled.resolve_left fun j => by
  unfold Jumped at j; rw [g] at j
  exact absurd rfl ((by decide : ∀ p ∈ FrontOf.pulls, p.2 ≠ 0x28) _ j)

/-- **A frame that moves him**, as in normal control (`$0E` = 8: `freed`). `gain` is what `FitW.gain` says anywhere on the screen. -/
theorem Poise.moves (P : Poise K n r) (G : Hale r) (e8 : r 0x0E = 8) (z : r 0x70B = 0) (land : r 0x74E ≠ 0) (st : Play.Stepped r q) (L : Lets q e)
    (lo : 1024 ≤ placeR q) (hi : placeR q < stairsEnd) (hr : placeR r < 16000000) (gain : placeR e ≤ placeR r + 640 ∨ Rimmed r e) : Poise K (n + 1) e ∧ (e 0xB5 = 1 → Grounded e) := by
  have T := L.touch
  have ne : r 0x0E ≠ 0x0B := by rw [e8]; decide
  have d := st.dry
  have f : Fall.Falls r := ⟨P.aloft.speed, P.aloft.state⟩
  have ag : AgreeM q (moveRam r) := st.agree ⟨f.state, Fall.walks d f z⟩
  have H : High r := P.arc.high
  have page' : q 0xB5 ≤ 1 := by
    have b := page_tall (c := r 0xCE) (m := r 0x416) P.perch.page
    have near := tall_move d e8 f.state (vok_byte f.speed) (UInt32.le_trans (by decide) b.1) (UInt32.le_trans b.2 (by decide))
    rw [← show tall q = tall (moveRam r) from tall_congr fun i hi => ag i (by revert i; decide)] at near
    exact page_moves P.perch.page (fun _ => UInt32.le_iff_toNat_le.2 H.climb.1) (fun one => perch_low P.perch one) near
  have S : Sink r q := ⟨d, e8, f.state, vok_byte f.speed, ag, P.perch.page, page'⟩
  have mv (one : r 0xB5 = 1) : Strolls r := ⟨d, e8, one, land, f, fun s => (P.aloft.row s).1, G.firm.speed⟩
  have Hq : High q := (H.move d e8 f P.perch.page).congr fun i hi => ag i (by revert i; decide)
  have He : High e := touch_high T Hq page' fun k => L.skip (.inl k)
  obtain ⟨b1, pu⟩ := L.aside.near (by omega) (by omega)
  -- the arc
  have R : Rise r q := (rise d e8 f H P.perch.page (fun s => (P.aloft.row s).2) fun s =>
    perch_low P.perch ((byte_two P.perch.page).resolve_left (H.stands s))).congr fun i hi => ⟨rfl, ag i (by revert i; decide)⟩
  obtain ⟨W, pq, _⟩ := way_wide P.arc R Hq gain hr
  have A := (settle W He pq page' ⟨touch_bends T, b1, pu, .same fun _ _ => rfl, .refl e⟩ (free_skips page' hi T L.skip) (by omega)).1
  -- his footing
  obtain ⟨g1, g2, g3⟩ := P.perch.walks S mv P.aloft.toAiry T (d := 0) fun j p => by
    rcases gain with g | g
    · omega
    · have g := g.2
      rw [px_place] at p ⊢
      have := (e 0x400).toNat_lt; omega
  have sn : Sane (readX e) := sane_kept (sane_wide e8 land d.spring G.firm.speed ag P.perch.sane) L.aside.speed L.aside.five
  have pl : Pulled e := ((go_pulls P.aloft ne z d st).pulled P.pulled).same (T.kept _ (by decide)) (T.kept _ (by decide))
  exact ⟨⟨touch_aloft T (P.aloft.go ne z d st), ⟨fun one => .inl (g1 one), g2, .inr g3, sn⟩, A, pl,
    (P.swift.moves d ne f H (airOf_congr fun i hi => ag i (by revert i; decide))).touch T,
    (P.low.moves P.pulled H P.arc.pull R).touch T⟩, g1⟩

/-! ## `$70B` = 1 -/

private theorem size_pre (r : Ram) (i : UInt16) (hi : i ∈ ([0x705, 0x33, 0x700, 0x703, 0x45, 0x57] : List UInt16)) : xPhysApply (source r) i = r i := by
  rw [phys_frame _ i (by revert i; decide)]
  show jumpApply (crouchApply (ctrlInApply r)) i = r i
  rw [jump_frame _ i (by revert i; decide)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [crouchApply, ctrlInApply]
private theorem size_late (r : Ram) (i : UInt16) (hi : i ∈ ([0x705, 0x33, 0x700, 0x703, 0x45] : List UInt16)) : sizeRam r i = ctrl2Apply (xPhysApply (source r)) i := by
  rw [sizeRam_eq]
  unfold scrollApply
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame] <;> rfl

theorem size_speed (r : Ram) : sizeRam r 0x57 = r 0x57 ∨ sizeRam r 0x57 = 0 := by
  obtain ⟨lock, lr, h⟩ := hc_size r
  have k := Shrink.speed_c (hc r) lock lr
  rw [← h] at k; exact k

/-- His speed cells behind it: `$57` stays or is 0, and `$45` follows it. -/
theorem size_read (r : Ram) : readX (sizeRam r) = Smb.Bound.Opening33.stopped (readX r) (sizeRam r 0x57) := by
  have four (i : UInt16) (hi : i ∈ ([0x705, 0x33, 0x700, 0x703] : List UInt16)) : sizeRam r i = r i := by
    rw [size_late r i (by revert i; decide), ← size_pre r i (by revert i; decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  have md : sizeRam r 0x45 = bif r 0x57 != 0 then (bif r 0x57 &&& 0x80 == 0 then 1 else 2) else r 0x45 := by
    rw [size_late r _ (by decide), ← size_pre r 0x57 (by decide), ← size_pre r 0x45 (by decide)]
    unfold ctrl2Apply
    cases (xPhysApply (source r) 0x57 != 0) <;> rfl
  unfold readX Smb.Bound.Opening33.stopped
  rw [four 0x705 (by decide), four 0x33 (by decide), four 0x700 (by decide), four 0x703 (by decide), md]

private theorem leap_cells (p : UInt16) (xa : UInt8) : (p < 0xFF00 → (leap p xa).p ≤ p) ∧ p ≤ (leap p xa).p + 255 ∧
    ((leap p xa).w = 0xFB00 ∧ (leap p xa).g = 0x28 ∧ (leap p xa).d = 0x90 ∨ (leap p xa).w = 0xFC00 ∧ 0x1E ≤ (leap p xa).g ∧ 0x60 ≤ (leap p xa).d) := by
  simp only [leap, cat, jumpClass, tbl7]
  refine ⟨fun _ => ?_, ?_, ?_⟩ <;> bv_decide

/-- Pixel 3037, where the stairs' last wall ends. -/
local notation "lastWall" => (777472 : Int)

/-- **From the stairs on he goes as from a jump off the last stair**, whatever he has done before: for a Mario at `$CE` = `$30` or lower, left of pixel 3038. -/
theorem Way.anew {x : Int} (H : High q) (W : Swift q) (pl : Pulled q) (L : Low q) (t : 0x3000 ≤ drop q) (hx : x < 777728) : Way n q x := by
  have v := fast_up (q := q) H.speed (by decide)
  rw [show (0xFB : UInt8).toNat = 251 from rfl] at v
  by_cases u : Arcs.fast q < 0
  rotate_left
  · exact .inl ⟨by omega, fun k => absurd k u⟩
  have up : 0x80 ≤ q 0x9F := by
    refine UInt8.not_lt.1 fun k => ?_
    have := cat_nat (q 0x9F) (q 0x433)
    have w : cat (q 0x9F) (q 0x433) < 0x8000 := by rw [Skies.cat_80]; exact k
    unfold Arcs.fast at u; rw [signed_dn w] at u; omega
  -- not faster than 4 pixels, or the jump with a run-up
  have four : q 0x9F < 0xFC ∨ -1024 ≤ Arcs.fast q := by
    rcases u8_split (q 0x9F) 0xFC with k | k
    · exact .inl k
    · have := fast_up (q := q) (.inl k) (by decide)
      rw [show (0xFC : UInt8).toNat = 252 from rfl] at this
      exact .inr (by omega)
  rcases four with k | k
  · obtain ⟨g, d⟩ := W up k
    exact .inr ⟨.quick, 0, ⟨t, by show (-1280 : Int) ≤ _; omega, fun _ => up' g, up' d⟩, by simp only [Kind.reach]; omega⟩
  rcases pl with j | f
  · have p : (0x1E : UInt8) ≤ q 0x709 ∧ (0x60 : UInt8) ≤ q 0x70A := by
      unfold Jumped at j
      exact (by decide : ∀ p ∈ FrontOf.pulls, (0x1E : UInt8) ≤ p.1 ∧ (0x60 : UInt8) ≤ p.2) _ j
    exact .inr ⟨.slow, 0, ⟨t, by show (-1024 : Int) ≤ _; omega, fun _ => up' p.1, up' p.2⟩, by simp only [Kind.reach]; omega⟩
  · by_cases s : Arcs.fast q < -753
    · exact .inl (L f s)
    · exact .inl (Arcs.Calm.of 753 (by omega) (by omega) (by omega))
where
  up' {a b : UInt8} (h : a ≤ b) : (a.toNat : Int) ≤ b.toNat := Int.ofNat_le.2 (UInt8.le_iff_toNat_le.1 h)

/-- **A frame that does not move him.** `on`: neither does the screen's edge, or it pulls him in by a pixel, and then he is not above the last stair. A wall may push him: then he is not above it either, and starts anew
(`Way.anew`). `d` pixels are what all that adds to his place. -/
theorem Poise.sizes {d : Nat} (P : Poise K n r) (st : Play.Sizing r q) (L : Lets q e) (lo : 1024 ≤ placeR q) (hi : placeR q < lastWall)
    (on : placeR q ≤ placeR r ∨ placeR q ≤ placeR r + 256 ∧ (734720 ≤ placeR r → 0x3000 ≤ drop r))
    (gain : placeR e ≤ placeR r + 256 * d) : Poise (K + d) (n + 1) e ∧ Unstuck e := by
  have T := L.touch
  have ag := st.agree P.aloft.state
  have S : Sizes r q := .of st.dry P.aloft.state fun i hi => ag i (by revert i; decide)
  have H : High r := P.arc.high
  have page' : q 0xB5 ≤ 1 := by rw [S.page]; exact P.perch.page
  obtain ⟨b1, pu⟩ := L.aside.near (by omega) (by omega)
  have pushed : placeR e ≤ placeR q + 256 := pu.most
  have pl : Pulled q := by
    rcases S.how with ⟨_, a, _⟩ | ⟨_, _, a, _⟩
    · exact P.pulled.same (congrArg AirS.g a) (congrArg AirS.d a)
    · refine .inl ?_
      have k := FrontOf.leap_pull (airOf r).p (r 0x700)
      unfold Jumped
      rw [show q 0x709 = (airOf q).g from rfl, show q 0x70A = (airOf q).d from rfl, a]; exact k
  -- as before, or a jump starts
  have cells (a : airOf q = airOf r) : drop q = drop r ∧ Arcs.fast q = Arcs.fast r ∧ q 0x709 = r 0x709 ∧ q 0x70A = r 0x70A := by
    have p : cat (q 0xCE) (q 0x416) = cat (r 0xCE) (r 0x416) := congrArg AirS.p a
    have w : cat (q 0x9F) (q 0x433) = cat (r 0x9F) (r 0x433) := congrArg AirS.w a
    refine ⟨?_, by unfold Arcs.fast; rw [w], congrArg AirS.g a, congrArg AirS.d a⟩
    have c : q 0xCE = r 0xCE ∧ q 0x416 = r 0x416 := by
      unfold cat at p; generalize q 0xCE = a at *; generalize q 0x416 = b at *; generalize r 0xCE = c at *; generalize r 0x416 = d at *; constructor <;> bv_decide
    exact drop_same fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact S.page
      · exact c.1
      · exact c.2
  have both : High q ∧ 0x28 ≤ (q 0x70A).toNat ∧ (placeR e ≤ placeR r → Way n q (placeR e)) ∧ Low q ∧ (0x3000 ≤ drop r → 0x3000 ≤ drop q) := by
    rcases S.how with ⟨s, a, _⟩ | ⟨s, s1, a, _⟩
    · obtain ⟨t, w, g, d⟩ := cells a
      have c : tall q = tall r := by unfold drop at t; exact UInt32.toNat_inj.1 (by omega)
      have w' : cat (q 0x9F) (q 0x433) = cat (r 0x9F) (r 0x433) := congrArg AirS.w a
      have n9 : q 0x9F = r 0x9F := by unfold cat at w'; generalize q 0x9F = a at *; generalize r 0x9F = b at *; generalize q 0x433 = c at *; generalize r 0x433 = d at *; bv_decide
      have Hq : High q := ⟨by rw [d, g, w']; exact H.pull, by rw [n9]; exact H.speed, fun z => by rw [S.page]; exact H.stands (s.symm.trans z), by rw [c, w']; exact H.climb⟩
      have pq : 0x28 ≤ (q 0x70A).toNat := by rw [d]; exact P.arc.pull
      refine ⟨Hq, pq, fun gain => ?_, P.low.same t w g d, fun k => by omega⟩
      by_cases far : 734720 ≤ placeR r
      · rcases (P.arc.rest far).2 with B | ⟨k, m, B, l⟩
        · exact .inl (B.congr t w)
        · exact .inr ⟨k, m, B.congr t (Int.le_of_eq w.symm) g d, by cases k <;> simp only [Kind.reach] at l ⊢ <;> omega⟩
      · exact .inr ⟨.any, 0, High.start Hq pq, by simp only [Kind.reach]; omega⟩
    · have one : r 0xB5 = 1 := (byte_two P.perch.page).resolve_left (H.stands s)
      have oneq : q 0xB5 = 1 := S.page.trans one
      have low := perch_low P.perch one
      obtain ⟨l1, l2, l3⟩ := leap_cells (airOf r).p (r 0x700)
      rw [← a] at l1 l2 l3
      have hq : drop q = ((airOf q).p.toNat : Int) := drop_one oneq
      have hr : drop r = ((airOf r).p.toNat : Int) := drop_one one
      have pn : (airOf r).p.toNat ≤ (airOf q).p.toNat + 255 := by
        have a1 := UInt16.le_iff_toNat_le.1 l2
        have a2 := UInt16.le_iff_toNat_le.1 (l1 (UInt16.lt_trans low (by decide)))
        have a3 := UInt16.lt_iff_toNat_lt.1 low
        rw [show (0xB100 : UInt16).toNat = 0xB100 from rfl] at a3
        rw [UInt16.toNat_add, show (255 : UInt16).toNat = 255 from rfl, Nat.mod_eq_of_lt (by omega)] at a1
        exact a1
      have row : (airOf r).p &&& 0xF00 = 0 := (P.aloft.row s).1
      have row' : 0x3000 ≤ (airOf r).p.toNat → 0x3000 ≤ (airOf q).p.toNat := fun k => by
        have k : 0x3000 ≤ (airOf r).p := UInt16.le_iff_toNat_le.2 k
        have : 0x3000 ≤ (airOf q).p := by rw [a]; show 0x3000 ≤ (airOf r).p &&& 0xFF00; generalize (airOf r).p = p at *; bv_decide
        exact UInt16.le_iff_toNat_le.1 this
      have w9 : cat (q 0x9F) (q 0x433) = (airOf q).w := rfl
      have g9 : q 0x709 = (airOf q).g := rfl
      have dA : q 0x70A = (airOf q).d := rfl
      have sl : Slow q := by
        refine ⟨⟨?_, .inl ?_⟩, .inl ?_⟩
        · rw [dA]; rcases l3 with ⟨_, _, d⟩ | ⟨_, _, d⟩
          · rw [d]; decide
          · exact UInt8.le_trans (by decide) d
        · rw [g9]; rcases l3 with ⟨_, g, _⟩ | ⟨_, g, _⟩
          · rw [g]; decide
          · exact g
        · have : (airOf q).w = 0xFB00 ∨ (airOf q).w = 0xFC00 := l3.imp (·.1) (·.1)
          rw [← w9] at this
          unfold cat at this; generalize q 0x9F = a at *; generalize q 0x433 = b at *; bv_decide
      have Hq : High q := sl.high (by rw [oneq]; decide) (tall_shown (by rw [oneq]; decide) page')
      have pq : 0x28 ≤ (q 0x70A).toNat := by
        rw [dA]; rcases l3 with ⟨_, _, d⟩ | ⟨_, _, d⟩
        · rw [d]; decide
        · have := UInt8.le_iff_toNat_le.1 d; simp only [show (0x60 : UInt8).toNat = 96 from rfl] at this; omega
      refine ⟨Hq, pq, fun gain => ?_, fun f => ?_, fun k => by have := row' (by omega); omega⟩
      rotate_left
      · have := f.1
        rw [dA] at this
        rcases l3 with ⟨_, _, d⟩ | ⟨_, _, d⟩
        · rw [d] at this; exact absurd this (by decide)
        · rw [this] at d; exact absurd d (by decide)
      by_cases far : 734720 ≤ placeR r
      rotate_left
      · exact .inr ⟨.any, 0, High.start Hq pq, by simp only [Kind.reach]; omega⟩
      obtain ⟨s1, s2⟩ := (P.arc.rest far).1 s
      have fq : Arcs.fast q = -1280 ∨ Arcs.fast q = -1024 := by
        unfold Arcs.fast; rw [w9]
        rcases l3 with ⟨w, _⟩ | ⟨w, _⟩ <;> rw [w]
        · exact .inl (by decide)
        · exact .inr (by decide)
      by_cases late : 777728 ≤ placeR r
      · have := s2 late
        exact .inl (Arcs.Calm.of 1280 (by omega) (by omega) (by omega))
      · have h3 := row' (by omega)
        rcases l3 with ⟨w, g, d⟩ | ⟨w, g, d⟩
        · refine .inr ⟨.quick, 0, ⟨by show (0x3000 : Int) ≤ _; omega, by show (-1280 : Int) ≤ _; omega, fun _ => ?_, ?_⟩, by simp only [Kind.reach]; omega⟩
          · rw [g9, g]; decide
          · rw [dA, d]; decide
        · refine .inr ⟨.slow, 0, ⟨by show (0x3000 : Int) ≤ _; omega, ?_, fun _ => ?_, ?_⟩, by simp only [Kind.reach]; omega⟩
          · show (-1024 : Int) ≤ Arcs.fast q
            unfold Arcs.fast; rw [w9, w]; decide
          · rw [g9]; have := UInt8.le_iff_toNat_le.1 g; simp only [show (0x1E : UInt8).toNat = 30 from rfl] at this
            show (0x1E : Int) ≤ _; omega
          · rw [dA]; have := UInt8.le_iff_toNat_le.1 d; simp only [show (0x60 : UInt8).toNat = 96 from rfl] at this
            show (0x60 : Int) ≤ _; omega
  obtain ⟨Hq, pq, W, Lq, dq⟩ := both
  have W : Way n q (placeR e) := by
    by_cases g : placeR e ≤ placeR r
    · exact W g
    by_cases near : placeR e < 735360
    · exact .inr ⟨.any, 0, High.start Hq pq, by simp only [Kind.reach]; omega⟩
    refine Way.anew Hq (P.swift.sizes S) pl Lq ?_ (by omega)
    rcases on with on | ⟨on, D⟩
    rotate_left
    · exact dq (D (by omega))
    -- pushed over the stairs: he is not above the last one
    have one : q 0xB5 = 1 := (byte_two page').resolve_left fun z => by have := L.stay (.inl z); omega
    have c : 0x30 ≤ q 0xCE := UInt8.not_lt.1 fun k => by
      have := L.stay (.inr ⟨one, ⟨by omega, .inl ⟨k, by omega⟩⟩, k⟩); omega
    have := UInt8.le_iff_toNat_le.1 c
    rw [drop_ce one]; rw [show (0x30 : UInt8).toNat = 48 from rfl] at this; omega
  have He : High e := touch_high T Hq page' fun k => L.skip (.inl k)
  have A := (settle W He pq page' ⟨touch_bends T, b1, pu, .same fun _ _ => rfl, .refl e⟩ (free_skips page' (by omega) T L.skip) (by omega)).1
  have sq : Sane (readX q) := by
    have e : readX q = readX (sizeRam r) := by
      unfold readX; rw [ag 0x57 (by decide), ag 0x705 (by decide), ag 0x33 (by decide), ag 0x45 (by decide), ag 0x700 (by decide), ag 0x703 (by decide)]
    rw [e, size_read]
    exact Round.stopped_sane P.perch.sane.speed P.perch.sane.face P.perch.sane.md (size_speed r)
  have k := P.perch.sizes (d := 256 * d) S P.aloft.toAiry T (by omega) (sane_kept sq L.aside.speed L.aside.five)
  have al : Aloft e := touch_aloft T (P.aloft.sized st.dry st)
  have pe : Pulled e := pl.same (T.kept _ (by decide)) (T.kept _ (by decide))
  have sw : Swift e := (P.swift.sizes S).touch T
  have kk : Perch (256 * (K + d)) e := by rw [Nat.mul_add]; exact k.1
  exact ⟨⟨al, kk, A, pe, sw, Lq.touch T⟩, k.2⟩

#print axioms Poise.moves
#print axioms Poise.sizes
end Smb.Level.Surface.Perched
