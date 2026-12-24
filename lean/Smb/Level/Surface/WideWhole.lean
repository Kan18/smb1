import Smb.Level.Surface.WideSight
import Smb.Level.Play.Stand

/-!
# On the screen: everybody, from the exit pipe to the pole, at any size

`dist r` is his distance from the screen's left edge in pixels, with its sign. `KeepOnscr` holds him between 0 and 239, and a push of one pixel comes behind it, so `-1 ≤ dist ≤ 240` always
(`Whole.dist`). Nothing better holds for everybody: whoever is late can run to the right, come back and stand at the edge.

`Whole p r` lasts for everybody: `Hale`; the screen's edge is between pixel 2560 and `p` - 76; and `$755` is his distance but for 4 pixels, unless a push has just taken place (`Seen`), when nothing
scrolls. `whole_step`: a frame of normal control (`SightMove`) keeps it, if he is left of pixel `p` behind it, and takes him at most 640 to the right. `whole_still`, `whole_stood`: a paused or an
interrupted one. Neither time nor a place on the screen is asked for.

* `Whole.gap_left`: by the pole (`p` = 3162) he is 4 pixels from the edge from pixel 3090 on, and 16 from pixel 3102 on.
* `Whole.inside`: `Inside`, with the screen's edge at 2925 or further, which lasts, as the edge never goes back.

The right side: while he is 112 pixels or more from the edge the screen goes along with him, but does not catch up. `Right G`: at most `G` + 15 pixels. `right_step`: every frame without a push keeps
it, and a push where he is not further from the edge than `G` too; any other makes `G` larger by 16 at most. So whoever is pushed again and again in new places gets further and further to the right as
far as this file knows; there is no bound here from the places of the walls.
`held_step`, `Held.screen`: the bound by time for everybody: up to frame 1284 the screen's edge is at `$B80` or further when he is at the pole (pixel 3157 or more).
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Model.Play
open Smb.Level.Room (lower)
open Smb.Bound.Opening33 (X readX stepX source)

/-! ## The routine and the scroll handler, wherever he is on the screen -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem whole_place (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true)
    (s : a.t785 = 0 → a.p755.toUInt16 ≤ a.D + 4 ∧ a.D + 1 ≤ a.p755.toUInt16 + 5) :
    let b := scC (mvC a v) lock lr
    at32 b ≤ at32 a + 640 ∧ at32 a ≤ at32 b + 640 ∧ b.D ≤ 239 ∧ a.D + 1 ≤ b.D + 4 ∧ (b.spd = 0 ∨ 128 ≤ b.spd → (b.D = 0 ∨ at32 b ≤ at32 a + 384) ∧ (b.D ≤ 3 ∨ 239 ≤ b.D ∨ at32 b ≤ at32 a)) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem whole_screen (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true)
    (s : a.t785 = 0 → a.p755.toUInt16 ≤ a.D + 4 ∧ a.D + 1 ≤ a.p755.toUInt16 + 5) :
    let b := scC (mvC a v) lock lr
    a.L ≤ b.L ∧ b.L ≤ a.L + 3 ∧ (b.L = a.L ∨ 76 ≤ a.D ∧ a.D ≤ 240 ∧ 76 ≤ b.D) ∧ (lock = 0 → a.t785 = 0 → b.D ≤ a.D ∨ b.D ≤ 116) ∧ b.D + 1 ≤ a.D + 4 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, pos16]
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- While `$785` keeps the screen he gains what his speed gives him, away from both edges. -/
theorem whole_kept (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true) (t : a.t785 ≠ 0) :
    let b := scC (mvC a v) lock lr
    b.L = a.L ∧ (b.D ≤ 3 ∨ 239 ≤ b.D ∨ (128 ≤ b.spd ∧ at32 b ≤ at32 a) ∨ (b.spd < 128 ∧ at32 b ≤ at32 a + b.spd.toUInt32 * 16)) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- With any `$785`: away from both edges he goes as far as his speed takes him. -/
theorem whole_adv (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true) :
    let b := scC (mvC a v) lock lr
    b.D ≤ 3 ∨ 239 ≤ b.D ∨ (128 ≤ b.spd ∧ at32 b ≤ at32 a) ∨ (b.spd < 128 ∧ at32 b ≤ at32 a + b.spd.toUInt32 * 16) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

/-- His speed to the right with its fraction `$705`, in 1/256. -/
def lift (v f : UInt8) : Nat := (if v < 128 then 256 * v.toNat else 0) + f.toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem lift_c (x : X) (st lr ab timer sb coll area : UInt8) (ok : speedOk x.v = true) :
    let y := stepX x st lr area ab timer 8 sb coll
    (if y.v < 128 then y.v.toUInt16 * 256 else 0) + y.f.toUInt16 ≤ (if x.v < 128 then x.v.toUInt16 * 256 else 0) + x.f.toUInt16 + 456 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, speedOk, bne] at *
  bv_decide

private theorem lift_16 (v f : UInt8) : ((if v < 128 then v.toUInt16 * 256 else 0) + f.toUInt16).toNat = lift v f := by
  have h1 := v.toNat_lt; have h2 := f.toNat_lt
  unfold lift
  split
  · rename_i h
    have h : v.toNat < 128 := UInt8.lt_iff_toNat_lt.1 h
    rw [UInt16.toNat_add, UInt16.toNat_mul]
    simp only [UInt8.toNat_toUInt16, show (256 : UInt16).toNat = 256 from rfl]; omega
  · rw [UInt16.toNat_add]; simp only [UInt8.toNat_toUInt16, show (0 : UInt16).toNat = 0 from rfl]; omega

/-- **His routine raises it by at most 456**, that is 1.78 a frame: twice `$E4`, as in the air he can face to the left while he goes to the right. -/
theorem lift_step {c d : Ram} (st : Play.Stepped c d) (S : Steer c) (e8 : c 0x0E = 8) : lift (d 0x57) (d 0x705) ≤ lift (c 0x57) (c 0x705) + 456 := by
  have ag := st.agree (steady st.dry S)
  obtain ⟨lock, lr, hm⟩ := hc_move st.dry.spring
  have sp := Smb.Bound.Opening33.read_raw (source c)
  rw [Stride.source_x] at sp
  obtain ⟨_, _, c0E, _⟩ := source_cells c e8
  rw [c0E, e8] at sp
  have k := lift_c (readX c) (source c 0x1D) (source c 0x0C) (source c 0x0A) (source c 0x783) (source c 0x6FC) (source c 0x490) (source c 0x74E) S.speed
  simp only at k
  rw [← sp] at k
  have k := UInt16.le_iff_toNat_le.1 k
  have e2 := lift_16 (c 0x57) (c 0x705)
  have b2 : lift (c 0x57) (c 0x705) < 40000 := by
    have h1 := (c 0x57).toNat_lt
    have h2 := (c 0x705).toNat_lt
    unfold lift
    split
    · rename_i h
      have h : (c 0x57).toNat < 128 := UInt8.lt_iff_toNat_lt.1 h
      omega
    · omega
  rw [lift_16, UInt16.toNat_add, show ((if (readX c).v < 128 then (readX c).v.toUInt16 * 256 else 0) + (readX c).f.toUInt16).toNat = lift (c 0x57) (c 0x705) from e2] at k
  simp only [show (456 : UInt16).toNat = 456 from rfl] at k
  have f : d 0x705 = (readX (Smb.Bound.Opening33.raw (source c))).f := by
    rw [ag 0x705 (by decide)]
    exact congrArg X.f (Stride.x_move c)
  have e1 : moveRam c 0x57 = speed c ∨ moveRam c 0x57 = 0 := by
    have e : moveRam c 0x57 = (hc (moveRam c)).spd := rfl
    rw [e, hm]; exact scC_spd (mvC (hc c) (speed c)) lock lr
  rw [f, ag 0x57 (by decide)]
  have v : speed c = (readX (Smb.Bound.Opening33.raw (source c))).v := rfl
  rcases e1 with e1 | e1 <;> rw [e1]
  · rw [v]; omega
  · have : lift 0 (readX (Smb.Bound.Opening33.raw (source c))).f ≤ lift (readX (Smb.Bound.Opening33.raw (source c))).v (readX (Smb.Bound.Opening33.raw (source c))).f := by
      unfold lift; rw [ite_eq_left (by decide : (0 : UInt8) < 128)]; simp only [show (0 : UInt8).toNat = 0 from rfl]; omega
    omega

/-! ## The distance with its sign -/

/-- His distance from the screen's left edge, in pixels. -/
def dist (r : Ram) : Int := (Push.px r : Int) - (hc r).L.toNat

variable {r r' c d y z : Ram} {p : Nat} {G : Int}

theorem place_px (r : Ram) : placeR r = 256 * (dist r + (hc r).L.toNat) + (r 0x400).toNat ∧ (r 0x400).toNat < 256 := by
  have := (r 0x400).toNat_lt
  unfold dist placeR Push.px; omega

private theorem dist_c (p l : UInt16) (h : p - l + 1 ≤ 0xF1) (w : l < 0xFF03) (low : 16 ≤ l) : l ≤ p + 1 ∧ p ≤ l + 240 ∧ p < 0xFFF4 ∧ (l ≤ p ∨ p - l = 0xFFFF) := by bv_decide

theorem dist_shown (s : shown (hc r) = true) (w : (hc r).L < 0xFF03) (low : 16 ≤ (hc r).L.toNat) :
    -1 ≤ dist r ∧ dist r ≤ 240 ∧ (0 ≤ dist r → (gap r : Int) = dist r) ∧ (dist r < 0 → (hc r).D = 0xFFFF) := by
  have s : (hc r).P - (hc r).L + 1 ≤ 0xF1 := of_decide_eq_true s
  obtain ⟨h1, h2, h3, h4⟩ := dist_c _ _ s w (UInt16.le_iff_toNat_le.2 low)
  have w := UInt16.lt_iff_toNat_lt.1 w
  have h1 := UInt16.le_iff_toNat_le.1 h1
  have h2 := UInt16.le_iff_toNat_le.1 h2
  have h3 := UInt16.lt_iff_toNat_lt.1 h3
  have lp := (hc r).P.toNat_lt
  have ll := (hc r).L.toNat_lt
  have g : gap r = ((hc r).P - (hc r).L).toNat := rfl
  rw [UInt16.toNat_sub] at g
  simp only [UInt16.toNat_add, show (1 : UInt16).toNat = 1 from rfl, show (240 : UInt16).toNat = 240 from rfl, show (0xFF03 : UInt16).toNat = 65283 from rfl,
    show (0xFFF4 : UInt16).toNat = 65524 from rfl] at h1 h2 h3 w
  have px := px_pos r
  unfold dist
  rw [px]
  refine ⟨by omega, by omega, fun h => by omega, fun h => ?_⟩
  rcases h4 with h4 | h4
  · have := UInt16.le_iff_toNat_le.1 h4; omega
  · exact h4

theorem dist_same (e : ∀ a ∈ ([0x6D, 0x86, 0x400, 0x71A, 0x71C] : List UInt16), r' a = r a) : dist r' = dist r ∧ (hc r').L = (hc r).L ∧ placeR r' = placeR r := by
  have eL : (hc r').L = (hc r).L := by simp only [hc, HC.L, e 0x71A (by decide), e 0x71C (by decide)]
  refine ⟨?_, eL, (same_gap e).2⟩
  unfold dist Push.px; rw [eL, e 0x6D (by decide), e 0x86 (by decide)]
theorem dist_drift (h : Drift r r') : dist r' = dist r ∧ (hc r').L = (hc r).L ∧ placeR r' = placeR r := dist_same fun a ha => h.own a (by revert a; decide)

/-- `$755` is at most 4 pixels off, or a push has just taken place. -/
def Read (r : Ram) : Prop := 15 ≤ (r 0x785).toNat ∨ ((r 0x755).toNat : Int) ≤ dist r + 4 ∧ dist r ≤ (r 0x755).toNat + 4
/-- **What lasts of `$755`**: `Close`, wherever he is on the screen. -/
def Seen (r : Ram) : Prop := (0 ≤ dist r ∨ (r 0x785).toNat = 16) ∧ (r 0x755 = r 0x86 - r 0x71C ∨ r 9 &&& 1 = 1 ∧ Read r)

theorem Seen.read (h : Seen r) (s : shown (hc r) = true) (w : (hc r).L < 0xFF03) (low : 16 ≤ (hc r).L.toNat) : Read r := by
  obtain ⟨k, h⟩ := h
  rcases h with h | h
  · obtain ⟨_, b, g, _⟩ := dist_shown s w low
    rcases k with k | k
    · have g := g k
      have := gap_low (r := r) (by omega)
      rw [← h] at this
      exact .inr (by omega)
    · exact .inl (by omega)
  · exact h.2

/-- **From `Close`**, between the edges. -/
theorem Close.start (h : Close r) (s : shown (hc r) = true) (w : (hc r).L < 0xFF03) (low : 16 ≤ (hc r).L.toNat) (g : 0 ≤ dist r) : Seen r := by
  obtain ⟨_, b, e, _⟩ := dist_shown s w low
  have e := e g
  refine ⟨.inl g, h.imp id fun h => ⟨h.1, .inr ?_⟩⟩
  have := h.2; unfold Off4 at this; omega

/-- What one run of his routine does. -/
structure Ran (c d : Ram) : Prop where
  right : placeR d ≤ placeR c + 640
  left : placeR c ≤ placeR d + 640
  slow : d 0x57 = 0 ∨ 128 ≤ d 0x57 → dist d = 0 ∨ placeR d ≤ placeR c + 384
  still : d 0x57 = 0 ∨ 128 ≤ d 0x57 → dist d ≤ 3 ∨ 239 ≤ dist d ∨ placeR d ≤ placeR c
  shown : 0 ≤ dist d ∧ dist d ≤ 239
  near : dist c ≤ dist d + 3 ∧ dist d ≤ dist c + 3
  edge : (hc c).L.toNat ≤ (hc d).L.toNat ∧ (hc d).L.toNat ≤ (hc c).L.toNat + 3
  moves : (hc d).L.toNat = (hc c).L.toNat ∨ 76 ≤ dist d
  follow : c 0x723 = 0 → c 0x785 = 0 → dist d ≤ dist c ∨ dist d ≤ 116
  kept : c 0x785 ≠ 0 → (hc d).L.toNat = (hc c).L.toNat ∧ (dist d ≤ 3 ∨ 239 ≤ dist d ∨ (128 ≤ d 0x57 ∧ placeR d ≤ placeR c) ∨ (d 0x57 < 128 ∧ placeR d ≤ placeR c + 16 * (d 0x57).toNat))

/-- Away from both edges he goes as far as his speed takes him, and that is at most 40. -/
structure Goes (c d : Ram) : Prop where
  far : dist d ≤ 3 ∨ 239 ≤ dist d ∨ (128 ≤ d 0x57 ∧ placeR d ≤ placeR c) ∨ (d 0x57 < 128 ∧ placeR d ≤ placeR c + 16 * (d 0x57).toNat)
  top : 128 ≤ d 0x57 ∨ (d 0x57).toNat ≤ 40
  lift : lift (d 0x57) (d 0x705) ≤ lift (c 0x57) (c 0x705) + 456

theorem routine_goes (st : Play.Stepped c d) (S : Steer c) (e8 : c 0x0E = 8) (world : (hc c).L < 0xFF00) (low : 16 ≤ (hc c).L.toNat) (R : 0 ≤ dist d ∧ (hc d).L.toNat ≤ (hc c).L.toNat + 3 ∧ (hc c).L.toNat ≤ (hc d).L.toNat ∧ dist d ≤ 239) : Goes c d := by
  obtain ⟨lr, hm⟩ := hc_moved st.dry.spring
  have hd : hc d = scC (mvC (hc c) (speed c)) (c 0x723) lr := (agree_hc (st.agree (steady st.dry S))).trans hm
  have ok := speed_ok S.speed
  have k := whole_adv (hc c) (speed c) (c 0x723) lr ok S.edge world (UInt16.le_iff_toNat_le.2 low) S.shown
  simp only at k
  rw [← hd] at k
  have esp : (hc d).spd = d 0x57 := rfl
  have e1 : d 0x57 = speed c ∨ d 0x57 = 0 := by rw [← esp, hd]; exact scC_spd (mvC (hc c) (speed c)) _ lr
  have g : ((hc d).D.toNat : Int) = dist d := by
    have px := px_pos d
    have l := UInt16.lt_iff_toNat_lt.1 world
    simp only [show (0xFF00 : UInt16).toNat = 65280 from rfl] at l
    have h1 := (hc d).P.toNat_lt
    have g : (hc d).D.toNat = ((hc d).P - (hc d).L).toNat := rfl
    rw [UInt16.toNat_sub] at g
    unfold dist at R ⊢
    omega
  have a1 := at32_place c
  have a2 := at32_place d
  have b1 : placeR c < 65536 * 256 := by
    have h1 := (c 0x6D).toNat_lt; have h2 := (c 0x86).toNat_lt; have h3 := (c 0x400).toNat_lt
    unfold placeR; omega
  refine ⟨?_, ?_, lift_step st S e8⟩
  · rcases k with h | h | ⟨g', h⟩ | ⟨g', h⟩
    · have h := UInt16.le_iff_toNat_le.1 h
      simp only [show (3 : UInt16).toNat = 3 from rfl] at h; exact .inl (by omega)
    · have h := UInt16.le_iff_toNat_le.1 h
      simp only [show (239 : UInt16).toNat = 239 from rfl] at h; exact .inr (.inl (by omega))
    · have h := UInt32.le_iff_toNat_le.1 h
      exact .inr (.inr (.inl ⟨g', by omega⟩))
    · have h := UInt32.le_iff_toNat_le.1 h
      have g'' : (d 0x57).toNat < 128 := UInt8.lt_iff_toNat_lt.1 g'
      rw [esp, UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32] at h
      simp only [show (16 : UInt32).toNat = 16 from rfl] at h
      exact .inr (.inr (.inr ⟨g', by omega⟩))
  · have key : ∀ v : UInt8, speedOk v = true → 128 ≤ v ∨ v ≤ 40 := by intro v; simp only [speedOk]; bv_decide
    rcases e1 with e | e <;> rw [e]
    · exact (key _ ok).imp id UInt8.le_iff_toNat_le.1
    · exact .inr (by decide)

theorem routine_whole (st : Play.Stepped c d) (S : Steer c) (world : (hc c).L < 0xFF00) (low : 16 ≤ (hc c).L.toNat)
    (s : c 0x785 = 0 → ((c 0x755).toNat : Int) ≤ dist c + 4 ∧ dist c ≤ (c 0x755).toNat + 4) : Ran c d := by
  obtain ⟨lr, hm⟩ := hc_moved st.dry.spring
  have hd : hc d = scC (mvC (hc c) (speed c)) (c 0x723) lr := (agree_hc (st.agree (steady st.dry S))).trans hm
  have ok := speed_ok S.speed
  have wc : (hc c).L < 0xFF03 := UInt16.lt_trans world (by decide)
  obtain ⟨c1, c2, c3, c4⟩ := dist_shown S.shown wc low
  have e5 : (hc c).p755 = c 0x755 := rfl
  have e7 : (hc c).t785 = c 0x785 := rfl
  have esp : (hc d).spd = d 0x57 := rfl
  have b7 := (c 0x755).toNat_lt
  have s : (hc c).t785 = 0 → (hc c).p755.toUInt16 ≤ (hc c).D + 4 ∧ (hc c).D + 1 ≤ (hc c).p755.toUInt16 + 5 := by
    intro t
    have s := s t
    rw [e5]
    by_cases g : 0 ≤ dist c
    · have g := c3 g
      unfold gap at g
      constructor <;> simp only [UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt8.toNat_toUInt16, show (4 : UInt16).toNat = 4 from rfl, show (5 : UInt16).toNat = 5 from rfl, show (1 : UInt16).toNat = 1 from rfl] <;> omega
    · rw [c4 (by omega)]
      have : c 0x755 ≤ 3 := UInt8.le_iff_toNat_le.2 (by show _ ≤ 3; omega)
      revert this; generalize c 0x755 = u; intro this
      bv_decide
  have low' : 16 ≤ (hc c).L := UInt16.le_iff_toNat_le.2 low
  obtain ⟨k1, k2, k3, k4, k5⟩ := whole_place (hc c) (speed c) (c 0x723) lr ok S.edge world low' S.shown s
  obtain ⟨n1, n2, n3, n4, n5⟩ := whole_screen (hc c) (speed c) (c 0x723) lr ok S.edge world low' S.shown s
  have n6 := fun t => whole_kept (hc c) (speed c) (c 0x723) lr ok S.edge world low' S.shown t
  rw [← hd] at k1 k2 k3 k4 k5 n1 n2 n3 n4 n5 n6
  have ld := UInt16.lt_of_le_of_lt n2 (show (hc c).L + 3 < 0xFF03 by revert world; generalize (hc c).L = u; intro w; bv_decide)
  have low1 := UInt16.le_iff_toNat_le.1 n1
  have sd : shown (hc d) = true := decide_eq_true (by revert k3; generalize (hc d).D = u; intro w; bv_decide)
  obtain ⟨d1, d2, d3, d4⟩ := dist_shown sd ld (by omega)
  have k3 := UInt16.le_iff_toNat_le.1 k3
  have d0 : 0 ≤ dist d := by
    rcases Int.lt_or_le (dist d) 0 with h | h
    · rw [d4 h] at k3; exact absurd k3 (by decide)
    · exact h
  have d3 : ((hc d).D.toNat : Int) = dist d := d3 d0
  have c3 : 0 ≤ dist c → ((hc c).D.toNat : Int) = dist c := c3
  have cD : ((hc c).D + 1).toNat = dist c + 1 := by
    rw [UInt16.toNat_add]
    rcases Int.lt_or_le (dist c) 0 with h | h
    · rw [c4 h]; show (0 : Int) = _; omega
    · have := c3 h; simp only [show (1 : UInt16).toNat = 1 from rfl]; omega
  have dD : ((hc d).D + 1).toNat = dist d + 1 := by rw [UInt16.toNat_add]; simp only [show (1 : UInt16).toNat = 1 from rfl]; omega
  have k4 := UInt16.le_iff_toNat_le.1 k4
  have n5 := UInt16.le_iff_toNat_le.1 n5
  have n2 := UInt16.le_iff_toNat_le.1 n2
  have lw := UInt16.lt_iff_toNat_lt.1 world
  have a1 := at32_place c
  have a2 := at32_place d
  have b1 : placeR c < 65536 * 256 := by
    have h1 := (c 0x6D).toNat_lt; have h2 := (c 0x86).toNat_lt; have h3 := (c 0x400).toNat_lt
    unfold placeR; omega
  have b2 : placeR d < 65536 * 256 := by
    have h1 := (d 0x6D).toNat_lt; have h2 := (d 0x86).toNat_lt; have h3 := (d 0x400).toNat_lt
    unfold placeR; omega
  have k1 := UInt32.le_iff_toNat_le.1 k1
  have k2 := UInt32.le_iff_toNat_le.1 k2
  rw [UInt32.toNat_add] at k1 k2
  have e4 : ((hc c).D + 4).toNat = dist c + 4 := by
    rw [UInt16.toNat_add]
    rcases Int.lt_or_le (dist c) 0 with h | h
    · rw [c4 h]; have : dist c = -1 := by omega
      rw [this]; rfl
    · have := c3 h; simp only [show (4 : UInt16).toNat = 4 from rfl]; omega
  have f4 : ((hc d).D + 4).toNat = dist d + 4 := by rw [UInt16.toNat_add]; simp only [show (4 : UInt16).toNat = 4 from rfl]; omega
  rw [UInt16.toNat_add] at n2
  simp only [show (640 : UInt32).toNat = 640 from rfl, show (239 : UInt16).toNat = 239 from rfl, show (3 : UInt16).toNat = 3 from rfl, show (0xFF00 : UInt16).toNat = 65280 from rfl] at k1 k2 k3 n2 lw
  refine ⟨by omega, by omega, fun h => ?_, fun h => ?_, by omega, by omega, by omega, ?_, fun t u => ?_, fun t => ?_⟩
  · rcases (k5 h).1 with h | h
    · rw [h] at d3; exact .inl (by rw [← d3]; rfl)
    · have h := UInt32.le_iff_toNat_le.1 h
      rw [UInt32.toNat_add] at h
      simp only [show (384 : UInt32).toNat = 384 from rfl] at h
      exact .inr (by omega)
  · rcases (k5 h).2 with h | h | h
    · have h := UInt16.le_iff_toNat_le.1 h
      simp only [show (3 : UInt16).toNat = 3 from rfl] at h; exact .inl (by omega)
    · have h := UInt16.le_iff_toNat_le.1 h
      simp only [show (239 : UInt16).toNat = 239 from rfl] at h; exact .inr (.inl (by omega))
    · have h := UInt32.le_iff_toNat_le.1 h
      exact .inr (.inr (by omega))
  · refine n3.imp (congrArg _) fun h => ?_
    have h := UInt16.le_iff_toNat_le.1 h.2.2
    simp only [show (76 : UInt16).toNat = 76 from rfl] at h; omega
  · rcases n4 t u with h | h
    · have h := UInt16.le_iff_toNat_le.1 h
      rcases Int.lt_or_le (dist c) 0 with g | g
      · exact .inr (by omega)
      · exact .inl (by have := c3 g; omega)
    · have h := UInt16.le_iff_toNat_le.1 h
      simp only [show (116 : UInt16).toNat = 116 from rfl] at h; exact .inr (by omega)
  · obtain ⟨m1, m2⟩ := n6 t
    refine ⟨congrArg _ m1, ?_⟩
    rcases m2 with h | h | ⟨g, h⟩ | ⟨g, h⟩
    · have h := UInt16.le_iff_toNat_le.1 h
      simp only [show (3 : UInt16).toNat = 3 from rfl] at h; exact .inl (by omega)
    · have h := UInt16.le_iff_toNat_le.1 h
      simp only [show (239 : UInt16).toNat = 239 from rfl] at h; exact .inr (.inl (by omega))
    · have h := UInt32.le_iff_toNat_le.1 h
      exact .inr (.inr (.inl ⟨g, by omega⟩))
    · have h := UInt32.le_iff_toNat_le.1 h
      have g' : (d 0x57).toNat < 128 := UInt8.lt_iff_toNat_lt.1 g
      rw [esp, UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32] at h
      simp only [show (16 : UInt32).toNat = 16 from rfl] at h
      exact .inr (.inr (.inr ⟨g, by omega⟩))

/-- **The push**, wherever he is. -/
theorem shoved_whole (p : z = y ∨ Push.Shoved y z) (h : Drift z r') (e : r' 0x785 = z 0x785) (g : 0 ≤ dist y ∧ dist y ≤ 239) (w : (hc y).L < 0xFF03) (low : 16 ≤ (hc y).L.toNat) :
    (hc r').L = (hc y).L ∧ ((r' 0x785 = y 0x785 ∧ (r' 0x57 = y 0x57 ∨ r' 0x57 = 0) ∧ dist r' = dist y ∧ placeR r' = placeR y) ∨
      r' 0x785 = 16 ∧ r' 0x57 = 0 ∧ ((y 0x57 < 128 ∧ dist r' + 1 = dist y ∧ placeR r' + 256 = placeR y) ∨
        ((y 0x57 = 0 ∨ 128 ≤ y 0x57) ∧ dist r' = dist y + 1 ∧ placeR r' = placeR y + 256))) := by
  obtain ⟨g1, L1, g2⟩ := dist_drift h
  rw [e, g1, g2, L1]
  rcases p with rfl | ⟨same, rfl | ⟨p1, p2, w'⟩⟩
  · exact ⟨rfl, .inl ⟨rfl, h.speed, rfl, rfl⟩⟩
  · exact ⟨rfl, .inl ⟨rfl, h.speed, rfl, rfl⟩⟩
  · have L2 : (hc z).L = (hc y).L := by simp only [hc, HC.L, same 0x71A (by decide), same 0x71C (by decide)]
    have s0 : r' 0x57 = 0 := h.speed.elim (·.trans p1) id
    have q1 := place_px z
    have q2 := place_px y
    rw [same 0x400 (by decide), L2] at q1
    have w := UInt16.lt_iff_toNat_lt.1 w
    simp only [show (0xFF03 : UInt16).toNat = 65283 from rfl] at w
    refine ⟨L2, .inr ⟨p2, s0, ?_⟩⟩
    have dz : dist z = Push.px z - (hc y).L.toNat := by unfold dist; rw [L2]
    have dy : dist y = Push.px y - (hc y).L.toNat := rfl
    rcases w' with ⟨v, w'⟩ | ⟨v, w'⟩
    · exact .inl ⟨by revert v; generalize y 0x57 = u; intro v; bv_decide, by omega, by omega⟩
    · exact .inr ⟨by revert v; generalize y 0x57 = u; intro v; bv_decide, by omega, by omega⟩

/-- **A frame of normal control in the large**: his routine from `c` to `d`, which reads what the frame has found; then perhaps a push. -/
theorem frame_whole (h : SeeCore r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (low : 16 ≤ (hc r).L.toNat) (s : Read r) :
    Hale r' ∧ ∃ c d : Ram, Ran c d ∧ (dist c = dist r ∧ (hc c).L = (hc r).L ∧ placeR c = placeR r) ∧ c 0x723 = r 0x723 ∧ c 0x785 = lower (r 0x785) ∧
      (d 0x57 ≥ 0x80 ∨ d 0x57 ≤ 2 ∨ r 0x57 < 0x80 ∧ d 0x57 ≤ r 0x57 + 2) ∧ (Goes c d ∧ c 0x57 = r 0x57 ∧ c 0x705 = r 0x705 ∧ r' 0x705 = d 0x705) ∧ (hc r').L = (hc d).L ∧
      ((r' 0x785 = c 0x785 ∧ (r' 0x57 = d 0x57 ∨ r' 0x57 = 0) ∧ dist r' = dist d ∧ placeR r' = placeR d) ∨
        r' 0x785 = 16 ∧ r' 0x57 = 0 ∧ ((d 0x57 < 128 ∧ dist r' + 1 = dist d ∧ placeR r' + 256 = placeR d) ∨
          ((d 0x57 = 0 ∨ 128 ≤ d 0x57) ∧ dist r' = dist d + 1 ∧ placeR r' = placeR d + 256))) := by
  obtain ⟨c, d, y, z, h1, hl, ht, hs, h2, h3, h4, h5, h6, h7⟩ := h.run
  obtain ⟨a1, a2, a3⟩ := dist_drift h1.drift
  have gc := h1.drift.hale g
  have S : Steer c := ⟨(h1.keep _ (by decide)).trans z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have c8 := (h1.keep 0x0E (by decide)).trans e8
  have wc : (hc c).L < 0xFF00 := by rw [a2]; exact world
  have rc : c 0x785 = 0 → ((c 0x755).toNat : Int) ≤ dist c + 4 ∧ dist c ≤ (c 0x755).toNat + 4 := by
    intro t
    rw [hs, a1]
    refine s.resolve_left fun k => ?_
    rw [ht] at t
    have ne : r 0x785 ≠ 0 := fun e => by rw [e] at k; exact absurd k (by decide)
    have := lower_nat ne
    rw [t] at this
    simp only [show (0 : UInt8).toNat = 0 from rfl] at this
    omega
  have R := routine_whole h2 S wc (by rw [a2]; exact low) rc
  have near {a : UInt16} (ha : a ∈ colliding.held) := h3.col.1 a ha
  obtain ⟨b1, b2, b3⟩ := dist_same (r := d) (r' := y) fun a ha => near (by revert a; decide)
  have y57 : y 0x57 = d 0x57 := near (by decide)
  have ld := R.edge.2
  have w := UInt16.lt_iff_toNat_lt.1 wc
  simp only [show (0xFF00 : UInt16).toNat = 65280 from rfl] at w
  obtain ⟨q1, q2⟩ := shoved_whole h4 h5 h7 (by rw [b1]; exact R.shown) (by rw [b2]; exact UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega))
    (by rw [b2]; have := R.edge.1; rw [a2] at this; omega)
  rw [h6, y57, b1, b3] at q2
  have H := (body_moved (by rw [c8]; decide) S wc h2 h3.col (h3.same _ (by simp)) (h4.imp id Push.Shoved.pushed)).1
  have sp := h2.speed S c8
  rw [h1.keep 0x57 (by decide)] at sp
  have G := routine_goes h2 S c8 wc (by rw [a2]; exact low) ⟨R.shown.1, R.edge.2, R.edge.1, R.shown.2⟩
  have f5 : r' 0x705 = d 0x705 := by
    rw [h5.own 0x705 (by decide), ← near (a := 0x705) (by decide)]
    rcases h4 with rfl | p
    · rfl
    · exact p.1 _ (by decide)
  exact ⟨h5.hale H, c, d, R, ⟨a1, a2, a3⟩, hl, ht, sp, ⟨G, h1.keep _ (by decide), h1.drift.own _ (by decide), f5⟩, q1.trans b2, q2⟩

/-! ## What lasts for everybody -/

/-- **What everybody keeps** left of pixel `p`, at any size, on time or late. -/
structure Whole (p : Nat) (r : Ram) : Prop where
  hale : Hale r
  /-- The exit pipe's screen, or further. -/
  low : 2560 ≤ (hc r).L.toNat
  /-- The screen moves only when he is 76 pixels from its edge. -/
  high : (hc r).L.toNat + 76 ≤ p
  seen : Seen r

/-- He is on the screen, or one pixel to the left of it. -/
theorem Whole.dist (h : Whole p r) (hp : p ≤ 65000) : -1 ≤ dist r ∧ dist r ≤ 240 ∧ (0 ≤ dist r → (gap r : Int) = dist r) := by
  have l := h.low; have u := h.high
  obtain ⟨a, b, c, _⟩ := dist_shown h.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)
  exact ⟨a, b, c⟩

/-- **A frame of normal control keeps it.** Then he is at most 640 further to the right (but at the screen's left edge, where that holds him) or to the left, and the edge has not gone back. -/
theorem whole_step (hp : p ≤ 65000) (W : Whole p r) (h : SightMove r r') (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (left : placeR r' < p * 256) :
    Whole p r' ∧ (placeR r' ≤ placeR r + 640 ∨ dist r' ≤ 1) ∧ placeR r ≤ placeR r' + 896 ∧ (hc r).L.toNat ≤ (hc r').L.toNat ∧ dist r ≤ dist r' + 4 ∧ dist r' ≤ dist r + 4 := by
  have l := W.low; have u := W.high
  have w3 : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  have s := W.hale.firm.shown
  obtain ⟨H, c, d, R, ⟨a1, a2, a3⟩, _, ht, _, _, eL, q⟩ := frame_whole h.toSeeCore W.hale z0 e8 (UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)) (by omega) (W.seen.read s w3 (by omega))
  have R1 := R.right; have R2 := R.left; have R3 := R.shown; have R4 := R.near; have R5 := R.edge; have R6 := R.moves; have R7 := R.slow
  rw [a1] at R4; rw [a2] at R5 R6; rw [a3] at R1 R2 R7
  have pl := place_px r'
  have eL := congrArg UInt16.toNat eL
  have ds : Wide.dist r ≤ Wide.dist r' + 4 ∧ Wide.dist r' ≤ Wide.dist r + 4 := by rcases q with q | ⟨_, _, q | q⟩ <;> omega
  refine ⟨⟨H, by omega, ?_, ?_⟩, ?_, ?_, by omega, ds.1, ds.2⟩
  · rcases R6 with e | e
    · omega
    · rcases q with q | ⟨_, _, q | q⟩ <;> omega
  · -- `$755`
    have low1 : 0 ≤ Wide.dist r' ∨ (r' 0x785).toNat = 16 := by
      rcases q with q | ⟨t, _, _⟩
      · omega
      · exact .inr (by rw [t]; rfl)
    refine ⟨low1, ?_⟩
    rcases h.seen with k | ⟨k, odd, _⟩
    · exact .inl k
    -- the frame before was even, so `$755` was his distance then
    have even : ¬ r 9 &&& 1 = 1 := by
      rw [h.count] at odd
      revert odd; generalize r 9 = v; intro odd; bv_decide
    have t := W.seen.1
    have e5 := W.seen.2.resolve_right fun k => even k.1
    refine .inr ⟨odd, ?_⟩
    rcases t with t | t
    · obtain ⟨_, b, g, _⟩ := dist_shown s w3 (by omega)
      have g := g t
      have := gap_low (r := r) (by omega)
      rw [← e5, ← k] at this
      exact .inr (by omega)
    · refine .inl ?_
      rcases q with ⟨q, _⟩ | ⟨q, _⟩
      · rw [q, ht]
        have := lower_nat (t := r 0x785) fun e => by rw [e] at t; exact absurd t (by decide)
        omega
      · rw [q]; decide
  · rcases q with q | ⟨_, _, q | q⟩
    · omega
    · omega
    · have := R7 q.1; omega
  · rcases q with q | ⟨_, _, q | q⟩ <;> omega

/-- A paused frame. -/
theorem whole_still (W : Whole p r) (h : SightStill r r') : Whole p r' := by
  obtain ⟨a, b, _⟩ := dist_drift h.still.drift
  have own {a : UInt16} (ha : a ∈ mine) := h.still.drift.own a ha
  refine ⟨h.still.drift.hale W.hale, by rw [b]; exact W.low, by rw [b]; exact W.high, ?_⟩
  unfold Seen Read
  rw [h.seen, own (a := 0x86) (by decide), own (a := 0x71C) (by decide), h.still.count, h.side, a]
  exact W.seen

theorem _root_.Smb.Level.Play.Idle.Stood.drift (h : Idle.Stood r r') : Drift r r' := by
  have a : ∀ i ∈ mine, i ∈ Idle.standing := by decide
  have b : ∀ i ∈ airs, i.1 ∈ Idle.standing := by decide
  exact ⟨fun i hi => h.cells i (a i hi), .inl (h.cells _ (by decide)), fun i hi => .inl (h.cells _ (b i hi))⟩

/-- **A frame in which he is interrupted and stands** (`Area.frozen`). `Stood` does not say what becomes of `$755`: `see` is what the drawing does (his distance, or in an odd frame nothing). -/
theorem whole_stood (W : Whole p r) (h : Idle.Stood r r') (see : r' 0x755 = r' 0x86 - r' 0x71C ∨ r' 0x755 = r 0x755 ∧ (r' 9 &&& 1 = 1 ∨ r' 9 = r 9)) (hp : p ≤ 65000) : Whole p r' := by
  have D := h.drift
  obtain ⟨a, b, _⟩ := dist_drift D
  have l := W.low; have u := W.high
  have rd := W.seen.read W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)
  have t : r' 0x785 = r 0x785 := h.cells _ (by decide)
  have e1 : r' 0x86 = r 0x86 := h.cells _ (by decide)
  have e2 : r' 0x71C = r 0x71C := h.cells _ (by decide)
  refine ⟨D.hale W.hale, by rw [b]; exact l, by rw [b]; exact u, by rw [a, t]; exact W.seen.1, ?_⟩
  have rd' : r' 0x755 = r 0x755 → Read r' := fun e => by unfold Read; rw [t, e, a]; exact rd
  rcases see with e | ⟨e, odd | same⟩
  · exact .inl e
  · exact .inr ⟨odd, rd' e⟩
  · rw [same, e, e1, e2]; exact W.seen.2.imp id fun k => ⟨k.1, rd' e⟩

/-! ## By the pole -/

/-- **From the screen's left edge**: 76 - `k` pixels short of pixel `p` he is `k` pixels from it. -/
theorem Whole.gap_left (W : Whole p r) (hp : p ≤ 65000) {k : Nat} (far : (p - 76 + k : Int) * 256 ≤ placeR r) : k ≤ gap r := by
  obtain ⟨a, b, c⟩ := W.dist hp
  have pl := place_px r
  have := W.high
  have := c (by omega)
  omega

/-- **`Inside` by the pole**, once the screen's edge is at 2926. -/
theorem Whole.inside (W : Whole 3162 r) (lo : 3090 * 256 ≤ placeR r) (hi : placeR r < 3162 * 256) (far : 2925 ≤ (hc r).L.toNat) : Inside r := by
  obtain ⟨a, b, c⟩ := W.dist (by decide)
  have pl := place_px r
  have h := W.high
  have := c (by omega)
  exact ⟨UInt16.le_iff_toNat_le.2 (by show 4 ≤ gap r; omega), UInt16.le_iff_toNat_le.2 (by show gap r ≤ 236; omega)⟩

/-! ## The right side -/

/-- **At most `G` + 15 pixels from the left edge**: `G` was his distance when he was pushed last, and while `$785` counts down he is slow. -/
def Right (G : Int) (r : Ram) : Prop :=
  (r 0x785 = 0 ∧ dist r ≤ G + 15) ∨ ∃ n : Nat, n < 16 ∧ (r 0x785).toNat + n = 16 ∧ placeR r - 256 * ((hc r).L.toNat : Int) ≤ 256 * G + 255 + 16 * (n * (n + 1) : Nat) ∧ (128 ≤ r 0x57 ∨ (r 0x57).toNat ≤ 2 * n)

private theorem square : ∀ n < 16, 16 * ((n + 1) * (n + 1 + 1)) = 16 * (n * (n + 1)) + 32 * (n + 1) ∧ 16 * (n * (n + 1)) ≤ 3840 := by decide

theorem Right.le (h : Right G r) : dist r ≤ G + 15 := by
  rcases h with h | ⟨n, hn, _, h, _⟩
  · exact h.2
  · have := (square n hn).2; have := place_px r; omega
/-- A push where he is not further from the edge than at the last one changes nothing. -/
theorem Right.push (t : r 0x785 = 16) (s : r 0x57 = 0) (h : dist r ≤ G) : Right G r :=
  .inr ⟨0, by decide, by rw [t]; rfl, by have := place_px r; omega, .inr (by rw [s]; decide)⟩

/-- **A frame keeps `Right`, or he has been pushed**, and then he is at most 16 pixels further from the edge than `G`. -/
theorem right_step (hp : p ≤ 65000) (W : Whole p r) (h : SightMove r r') (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (lk : r 0x723 = 0) (lo : 101 ≤ G) (hi : G ≤ 220) (F : Right G r) :
    Right G r' ∨ r' 0x785 = 16 ∧ r' 0x57 = 0 ∧ G < dist r' ∧ dist r' ≤ G + 16 ∧ Right (dist r') r' := by
  have l := W.low; have u := W.high
  have w3 : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  obtain ⟨_, c, d, R, ⟨a1, a2, a3⟩, hl, ht, sp, _, eL, q⟩ := frame_whole h.toSeeCore W.hale z0 e8 (UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)) (by omega)
    (W.seen.read W.hale.firm.shown w3 (by omega))
  have eL := congrArg UInt16.toNat eL
  have R4 := R.near; have R8 := R.follow (hl.trans lk); have R9 := R.kept
  rw [a1] at R4 R8; rw [a2, a3] at R9; rw [ht] at R8 R9
  have fl := F.le
  have pr := place_px r
  have pd := place_px d
  -- behind his routine
  have key : (lower (r 0x785) = 0 ∧ dist d ≤ G + 15) ∨ ∃ n : Nat, n < 16 ∧ (lower (r 0x785)).toNat + n = 16 ∧ placeR d - 256 * ((hc d).L.toNat : Int) ≤ 256 * G + 255 + 16 * (n * (n + 1) : Nat) ∧
      (128 ≤ d 0x57 ∨ (d 0x57).toNat ≤ 2 * n) := by
    by_cases t0 : lower (r 0x785) = 0
    · exact .inl ⟨t0, by have := R8 t0; omega⟩
    · rcases F with F | ⟨n, hn, e, F, slow⟩
      · exact absurd (by rw [F.1]; rfl) t0
      · have ne : r 0x785 ≠ 0 := fun e' => t0 (by rw [e']; rfl)
        have l1 := lower_nat ne
        have l2 : (lower (r 0x785)).toNat ≠ 0 := fun e' => t0 (UInt8.toNat_inj.1 e')
        obtain ⟨g1, g2⟩ := square n hn
        have s1 : 128 ≤ d 0x57 ∨ (d 0x57).toNat ≤ 2 * (n + 1) := by
          rcases sp with s | s | ⟨s1, s2⟩
          · exact .inl s
          · have := UInt8.le_iff_toNat_le.1 s
            simp only [show (2 : UInt8).toNat = 2 from rfl] at this
            exact .inr (by omega)
          · have s3 := UInt8.lt_iff_toNat_lt.1 s1
            have s2 := UInt8.le_iff_toNat_le.1 s2
            rw [UInt8.toNat_add] at s2
            simp only [show (2 : UInt8).toNat = 2 from rfl, show (0x80 : UInt8).toNat = 128 from rfl] at s3 s2
            rcases slow with s | s
            · exact absurd s (UInt8.not_le.2 s1)
            · exact .inr (by omega)
        obtain ⟨m1, m2⟩ := R9 t0
        refine .inr ⟨n + 1, by omega, by omega, ?_, s1⟩
        rcases m2 with m | m | m | ⟨m0, m⟩
        · omega
        · omega
        · omega
        · have : (d 0x57).toNat ≤ 2 * (n + 1) := s1.resolve_left (UInt8.not_le.2 m0)
          omega
  rcases q with ⟨t, v, e1, e2⟩ | ⟨t, s, q⟩
  · refine .inl (key.imp (fun k => ⟨by rw [t, ht]; exact k.1, by omega⟩) fun ⟨n, k1, k2, k3, k4⟩ => ⟨n, k1, by rw [t, ht]; exact k2, by omega, ?_⟩)
    rcases v with v | v <;> rw [v]
    · exact k4
    · exact .inr (Nat.zero_le _)
  · by_cases far : dist r' ≤ G
    · exact .inl (.push t s far)
    refine .inr ⟨t, s, by omega, ?_, .push t s (Int.le_refl _)⟩
    have : dist d ≤ G + 15 := by
      rcases key with k | ⟨n, k1, _, k3, _⟩
      · exact k.2
      · have := (square n k1).2; omega
    omega

/-! ## The right side by time

The bound of `WideRight`, without `Inside`: he is as far from 118 pixels as he has lost against 640 a frame. -/

/-- `Far (a + 1536)`, with the signed distance. -/
def Held (a : Int) (k : Nat) (r : Ram) : Prop :=
  (r 0x785 = 0 ∧ 256 * dist r ≤ 30208 + (640 * k + a - placeR r)) ∨
    ∃ n : Nat, n < 16 ∧ (r 0x785).toNat + n = 16 ∧ placeR r - 256 * ((hc r).L.toNat : Int) ≤ 30591 + (640 * k + a - placeR r) + gain n ∧ (128 ≤ r 0x57 ∨ (r 0x57).toNat ≤ 2 * n)

theorem Held.le {a : Int} {k : Nat} (h : Held a k r) : 256 * dist r ≤ 30591 + (640 * k + a - placeR r) := by
  rcases h with h | ⟨n, hn, _, h, _⟩
  · omega
  · have := (gain_step n hn).2.1; have := place_px r; omega

/-- **A frame keeps it**, as long as he has lost at most 109 pixels; `fast` and `fast'`: he is never further than 640 a frame. -/
theorem held_step {a : Int} {k : Nat} (hp : p ≤ 65000) (W : Whole p r) (h : SightMove r r') (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (lk : r 0x723 = 0) (F : Held a k r)
    (fast : placeR r ≤ a + 640 * k) (fast' : placeR r' ≤ a + 640 * (k + 1 : Nat)) (late : a + 640 * k - placeR r ≤ 27904) : Held a (k + 1) r' := by
  have l := W.low; have u := W.high
  have w3 : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  obtain ⟨_, c, d, R, ⟨a1, a2, a3⟩, hl, ht, sp, _, eL, q⟩ := frame_whole h.toSeeCore W.hale z0 e8 (UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)) (by omega)
    (W.seen.read W.hale.firm.shown w3 (by omega))
  have eL := congrArg UInt16.toNat eL
  have R1 := R.right; have R4 := R.near; have R7 := R.still; have R8 := R.follow (hl.trans lk); have R9 := R.kept
  rw [a1] at R4 R8; rw [a2, a3] at R9; rw [a3] at R1 R7; rw [ht] at R8 R9
  have fl := F.le
  have pr := place_px r
  have pd := place_px d
  have pq := place_px r'
  -- behind his routine
  have key : (lower (r 0x785) = 0 ∧ 256 * dist d ≤ 30208 + (640 * k + a - placeR r)) ∨ ∃ n : Nat, (1 ≤ n ∧ n < 16) ∧ (lower (r 0x785)).toNat + n = 16 ∧
      (placeR d - 256 * ((hc d).L.toNat : Int) ≤ 30591 + (640 * (k + 1 : Nat) + a - placeR d) + gain n ∨ dist d ≤ 3) ∧ (128 ≤ d 0x57 ∨ (d 0x57).toNat ≤ 2 * n) := by
    by_cases t0 : lower (r 0x785) = 0
    · refine .inl ⟨t0, ?_⟩
      have F' : 256 * dist r ≤ 30208 + (640 * k + a - placeR r) := by
        rcases F with F | ⟨n, hn, e, F, _⟩
        · exact F.2
        · have ne : r 0x785 ≠ 0 := fun e' => by rw [e'] at e; simp only [show (0 : UInt8).toNat = 0 from rfl] at e; omega
          have := lower_nat ne
          rw [t0] at this
          simp only [show (0 : UInt8).toNat = 0 from rfl] at this
          have : n = 15 := by omega
          rw [this, gain_last] at F
          omega
      have := R8 t0; omega
    · rcases F with F | ⟨n, hn, e, F, slow⟩
      · exact absurd (by rw [F.1]; rfl) t0
      · have ne : r 0x785 ≠ 0 := fun e' => t0 (by rw [e']; rfl)
        have l1 := lower_nat ne
        have l2 : (lower (r 0x785)).toNat ≠ 0 := fun e' => t0 (UInt8.toNat_inj.1 e')
        obtain ⟨g1, g2, g3⟩ := gain_step n hn
        have s1 : 128 ≤ d 0x57 ∨ (d 0x57).toNat ≤ 2 * (n + 1) := by
          rcases sp with s | s | ⟨s1, s2⟩
          · exact .inl s
          · have := UInt8.le_iff_toNat_le.1 s
            simp only [show (2 : UInt8).toNat = 2 from rfl] at this
            exact .inr (by omega)
          · have s3 := UInt8.lt_iff_toNat_lt.1 s1
            have s2 := UInt8.le_iff_toNat_le.1 s2
            rw [UInt8.toNat_add] at s2
            simp only [show (2 : UInt8).toNat = 2 from rfl, show (0x80 : UInt8).toNat = 128 from rfl] at s3 s2
            rcases slow with s | s
            · exact absurd s (UInt8.not_le.2 s1)
            · exact .inr (by omega)
        obtain ⟨m1, m2⟩ := R9 t0
        refine .inr ⟨n + 1, ⟨by omega, by omega⟩, by omega, ?_, s1⟩
        rcases m2 with m | m | m | ⟨m0, m⟩
        · exact .inr m
        · omega
        · exact .inl (by omega)
        · have : (d 0x57).toNat ≤ 2 * (n + 1) := s1.resolve_left (UInt8.not_le.2 m0)
          exact .inl (by omega)
  have g0 : gain 0 = 0 := rfl
  have gl : ∀ n < 16, -2888 ≤ gain n ∧ (1 ≤ n → gain n ≤ -576) := by decide
  rcases q with ⟨t, v, e1, e2⟩ | ⟨t, s, q⟩
  · refine key.imp (fun k => ⟨by rw [t, ht]; exact k.1, by omega⟩) fun ⟨n, k1, k2, k3, k4⟩ => ⟨n, k1.2, by rw [t, ht]; exact k2, ?_, ?_⟩
    · have := gl n k1.2; omega
    · rcases v with v | v <;> rw [v]
      · exact k4
      · exact .inr (Nat.zero_le _)
  · refine .inr ⟨0, by decide, by rw [t]; rfl, ?_, .inr (by rw [s]; decide)⟩
    rw [g0]
    have m : placeR d - 256 * ((hc d).L.toNat : Int) ≤ 30591 + (640 * (k + 1 : Nat) + a - placeR d) - 576 ∨ dist d ≤ 3 ∨ 256 * dist d ≤ 30208 + (640 * k + a - placeR r) := by
      rcases key with k | ⟨n, k1, _, k3, _⟩
      · exact .inr (.inr k.2)
      · have := (gl n k1.2).2 k1.1; omega
    rcases q with q | q
    · omega
    · have := R7 q.1; omega

/-- **At the pole he is at most 217 pixels from the screen's left edge up to frame 1286**, pushed or not, hurt or not (`a` = 10240: at most `640 * k` from pixel 40). -/
theorem Held.pole {k : Nat} (h : Held 10240 k r) (hk : k ≤ 1286) (at_pole : 3157 * 256 ≤ placeR r) : dist r ≤ 217 := by
  have := h.le; omega
/-- **The screen's left edge is at `$B80` or further there**, up to frame 1284. -/
theorem Held.screen {k : Nat} (h : Held 10240 k r) (hk : k ≤ 1284) (at_pole : 3157 * 256 ≤ placeR r) : 0xB80 ≤ (hc r).L.toNat := by
  have := place_px r
  rcases h with h | ⟨n, hn, _, h, _⟩
  · omega
  · have := (gain_step n hn).2.1; omega
/-- From `Right`: whoever has not been pushed when he was more than 198 pixels from the edge. -/
theorem Right.screen (h : Right 198 r) (at_pole : 3157 * 256 ≤ placeR r) : 0xB80 ≤ (hc r).L.toNat := by
  have := h.le; have := place_px r; omega

/-- A frame that leaves him where he is, paused or interrupted, keeps both, and lost time does not matter. -/
theorem Held.drift {a : Int} {k j : Nat} (h : Held a k r) (d : Drift r r') (t : r' 0x785 = r 0x785) (kj : k ≤ j) : Held a j r' := by
  obtain ⟨e1, e2, e3⟩ := dist_drift d
  unfold Held at *
  rw [t, e1, e2, e3]
  refine h.imp (fun h => ⟨h.1, by omega⟩) fun ⟨n, h1, h2, h3, h4⟩ => ⟨n, h1, h2, by omega, ?_⟩
  rcases d.speed with s | s <;> rw [s]
  · exact h4
  · exact .inr (Nat.zero_le _)
theorem Right.drift (h : Right G r) (d : Drift r r') (t : r' 0x785 = r 0x785) : Right G r' := by
  obtain ⟨e1, e2, e3⟩ := dist_drift d
  unfold Right at *
  rw [t, e1, e2, e3]
  refine h.imp id fun ⟨n, h1, h2, h3, h4⟩ => ⟨n, h1, h2, h3, ?_⟩
  rcases d.speed with s | s <;> rw [s]
  · exact h4
  · exact .inr (Nat.zero_le _)
/-- The start, as at the exit pipe. -/
theorem Held.start {a : Int} {k : Nat} (t : r 0x785 = 0) (g : dist r ≤ 118) (fast : placeR r ≤ a + 640 * k) : Held a k r := .inl ⟨t, by omega⟩

#print axioms whole_step
#print axioms whole_still
#print axioms whole_stood
#print axioms Whole.gap_left
#print axioms Whole.inside
#print axioms right_step
#print axioms held_step
#print axioms Held.screen
end Smb.Level.Surface.Wide
