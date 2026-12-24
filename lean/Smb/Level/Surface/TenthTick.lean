import Smb.Level.Surface.NinthTick
import Smb.Level.Surface.TenthLow
import Smb.Level.Surface.RoverStep

/-!
# The ticks of the ninth and the tenth frame

`Fitted10 k n c` is `Fitted` for the first ten frames from pixel 3155's node: from below pixel 3153 (`Fitted`: 3152.7), and with `Brisk` for the states of the path (`Trail10`).
`Fitted10.start`, `Fitted10.next`: it starts there, and a tick that ends in normal control keeps it. `Fitted10.low`: a tick from it for `k` ≤ 9 behind which he holds the pole: he holds it
above `$A2`, or his cells are those of `FairHold`.

* `From` at the start is asked for from pixel 3133 on (802048), where ten frames can take him to the pole; `Fit.begins` gives it, as `Fit.at_pole` does from pixel 3135.5 on.
* `Brisk` is asked for from pixel 3148 on (805888) and on the screen; `FrontOf.Comes.brisk_far` gives it from pixel 3143.5 on.
* Behind the first frame `Rove` is asked for: left of pixel 3136 the frame is no step of the paths, and `From` starts anew (`Rove.from`).

`At8.low`, `body_low` are `At8.ninth`, `body9` for any path that ends in `FairHold`.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Level.Surface.Falling (Airy)
open Smb.Bound.Opening33 (readX)

/-- **`on_screen` for up to 25 runs**: in each he comes down by at most 6 pixels. -/
theorem on_screen_long {w p : Nat → Ram} {n : Nat} (small : n ≤ 25) (sink : ∀ i, i ≤ n → Sink (w i) (p i)) (keep : ∀ i, i < n → tall (w (i + 1)) ≤ tall (p i))
    (one : p n 0xB5 = 1) (low : 0xA000 ≤ cat (p n 0xCE) (p n 0x416)) : ∀ i, i ≤ n → w i 0xB5 = 1 ∧ p i 0xB5 = 1 := by
  have top := nat_lt (tall_low (c := p n 0xCE) (m := p n 0x416) one low)
  have up (i : Nat) (hi : i ≤ n) : (tall (p i)).toNat ≤ (tall (w i)).toNat + 0x600 :=
    nat_add (sink i hi).step (nat_top (page_tall (c := w i 0xCE) (m := w i 0x416) (sink i hi).page).2)
  have back : ∀ k, k ≤ n → 0x81A000 ≤ (tall (p (n - k))).toNat + 0x600 * k := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.sub_zero, Nat.mul_zero, Nat.add_zero]; exact top
    | succ k ih =>
      intro hk
      have a := ih (by omega)
      have b := up (n - k) (by omega)
      have c := UInt32.le_iff_toNat_le.1 (keep (n - (k + 1)) (by omega))
      rw [show n - (k + 1) + 1 = n - k by omega] at c
      omega
  intro i hi
  have a := back (n - i) (by omega)
  rw [show n - (n - i) = i by omega] at a
  have b := up i hi
  exact ⟨tall_page (sink i hi).page (nat_page (a := tall (w i)) (by omega)), tall_page (sink i hi).page' (nat_page (a := tall (p i)) (by omega))⟩

/-- **`Fit.at_pole` with pixel 3133 for 3135.5.** Who is not `Sane` there is left of pixel 3050. -/
theorem Fit.begins {c : Plan.Core} (h : Fit c.p.ram) (one : c.p.ram 0xB5 = 1) (p : Unit.AtPole c) (a : Airy c.p.ram) (i : Inside c.p.ram)
    (world : (Smb.Bound.SpeedLink.hc c.p.ram).L < 0xFF00) : placeR c.p.ram < 802048 ∨ From (footOf c.p.ram) := by
  have e := pace_place i world
  have := p.place
  rcases p.sane with s | s
  · exact .inr (h.from one a s (by omega))
  · exact .inl (by omega)
end Smb.Level.Surface.Soon

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Surface.FrontOf (Brisk)
open Smb.Level.Surface.Eighth (lane3 lane_tail)

variable {k n : Nat} {r r' s q : Ram}

/-- **`From` left of pixel 3150**, on the screen. -/
theorem Rove.from (V : Rove r) (one : r 0xB5 = 1) (a : Falling.Airy r) (lo : 3040 * 256 ≤ placeR r) (hi : placeR r < 3150 * 256) : From (footOf r) :=
  (⟨V.footed lo, fun _ k => by omega⟩ : Soon.Fit r).from one a V.sane (by omega)

/-! ## The path -/

/-- **The states of a path**: `w i` at his routine in the frame `i + 1`, `p i` at its collision. -/
structure Path10 (w p : Nat → Ram) (k : Nat) : Prop where
  place : placeR (w 0) < 807168
  start : w 0 0xB5 = 1 → placeR (w 0) < 802048 ∨ From (footOf (w 0))
  /-- Behind the first frame, if that ends left of pixel 3138. -/
  first : 0 < k → w 1 0xB5 = 1 → placeR (w 1) < 803328 → placeR (w 1) < 802688 ∨ From (footOf (w 1))
  real : ∀ i, i < k → Real (w i) (p i) (w (i + 1))
  brisk : ∀ i, i < k → w i 0xB5 = 1 → 805888 ≤ placeR (w i) → Brisk (footOf (w i))

theorem Alike.sees (e : Alike r s) : s 0xB5 = r 0xB5 ∧ placeR s = placeR r ∧ footOf s = footOf r :=
  ⟨e.1, place_same e.2, congrArg Spot.foot (spot_congr e.2)⟩

/-- Its last state may be exchanged for one that is alike. -/
theorem Path10.last {w p : Nat → Ram} (b : Path10 w p k) (e : Alike (w k) s) : Path10 (fun i => if i = k then s else w i) p k := by
  obtain ⟨e1, e2, e3⟩ := e.sees
  refine ⟨?_, ?_, fun h => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases z : 0 = k
    · subst z; simp only [ite_true, e2]; exact b.place
    · simp only [z, ite_false]; exact b.place
  · by_cases z : 0 = k
    · subst z; simp only [ite_true, e1, e2, e3]; exact b.start
    · simp only [z, ite_false]; exact b.start
  · by_cases z : 1 = k
    · subst z; simp only [ite_true, e1, e2, e3]; exact b.first h
    · simp only [z, ite_false]; exact b.first h
  · have z : i ≠ k := by omega
    simp only [z, ite_false]
    by_cases l : i + 1 = k
    · simp only [l, ite_true]
      have g := b.real i hi
      rw [l] at g
      exact g.then e
    · simp only [l, ite_false]; exact b.real i hi
  · have z : i ≠ k := by omega
    simp only [z, ite_false]; exact b.brisk i hi

/-- **A low grab in the frame behind up to nine others.** -/
theorem Path10.fair {w p : Nat → Ram} (hn : n ≤ 9) (b : Path10 w p n) (g : Grabs (w n) q) (low : 0xA2 ≤ sideInput q 0xCE) : FairHold q := by
  have t := g.site
  have ce : 0xA0 ≤ q 0xCE := by
    rcases u8_split (q 0xCE) 0xA0 with k | k
    · have b : Smb.Level.Surface.Above q := ⟨t.high, t.page, t.x1, t.x3, k, t.spring, t.size, t.crouch, t.dry, t.screen, t.live, t.engine⟩
      exact (u8_absurd (by have := b.beside.y; bv_decide : sideInput q 0xCE < 0xA2) low).elim
    · exact k
  have pk (i : Nat) (hi : i < n) : (if i = n then q else p i) = p i := ite_eq_right (by omega)
  have S := on_screen_long (w := w) (p := fun i => if i = n then q else p i) (n := n) (by omega) (fun i hi => by
      by_cases z : i = n
      · subst z; simp only [ite_true]; exact g.sink
      · simp only [z, ite_false]; exact (b.real i (by omega)).sink)
    (fun i hi => by simp only [pk i hi]; exact (b.real i hi).keep) (by simp only [ite_true]; exact t.screen) (by simp only [ite_true]; exact cat_a0 _ _ ce)
  have on (i : Nat) (hi : i ≤ n) : w i 0xB5 = 1 := (S i hi).1
  have path (i : Nat) (hi : i < n) : Soon.Frame (w i) (p i) (w (i + 1)) := (b.real i hi).frame (on i (by omega)) (by have := (S i (by omega)).2; rwa [pk i hi] at this)
  have M := g.moves (on n (Nat.le_refl n))
  have a := g.sink.move
  have soft := Soon.soft_of M a t.screen g.air g.ground
  have run : ∀ k, k ≤ n → placeR (w k) ≤ placeR (w 0) + 640 * k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih => intro hk; have := ih (by omega); have := (path k (by omega)).gain; push_cast; omega
  have e3 := run n (Nat.le_refl n)
  have e4 := place_step M a
  have e5 := hold_px t soft g.holds low
  have pl := b.place
  rcases b.start (on 0 (Nat.zero_le n)) with f | f
  · omega
  have n0 : 0 < n := by omega
  refine ram_fair_ten hn f pl (fun left => ?_) (fun i hi => b.brisk i hi (on i (by omega))) path M a t soft g.holds low
  have := (path 0 n0).push
  exact b.first n0 (on 1 n0) (by show placeR (w (0 + 1)) < _; omega)

/-- **`k` frames that are not paused ago he was where the count starts**, below pixel 3153, and he was `Brisk` before each of them. -/
def Trail10 (k : Nat) (r : Ram) : Prop := ∃ w p : Nat → Ram, Path10 w p k ∧ Alike (w k) r

theorem Trail10.start (place : placeR r < 807168) (h : r 0xB5 = 1 → placeR r < 802048 ∨ From (footOf r)) : Trail10 0 r :=
  ⟨fun _ => r, fun _ => r, ⟨place, h, fun h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩, Alike.refl r⟩

theorem Trail10.paused (h : Trail10 k r) (e : Alike r r') : Trail10 k r' := by
  obtain ⟨w, p, b, a⟩ := h
  exact ⟨w, p, b, a.trans e⟩

/-- **One more frame.** -/
theorem Trail10.next (h : Trail10 k r) (brisk : r 0xB5 = 1 → 805888 ≤ placeR r → Brisk (footOf r)) (e : Alike r s) (f : Real s q r')
    (first : k = 0 → r' 0xB5 = 1 → placeR r' < 803328 → placeR r' < 802688 ∨ From (footOf r')) : Trail10 (k + 1) r' := by
  obtain ⟨w, p, b, a⟩ := h
  have b := b.last (a.trans e)
  obtain ⟨e1, e2, e3⟩ := e.sees
  refine ⟨fun i => if i = k + 1 then r' else if i = k then s else w i, fun i => if i = k then q else p i, ⟨?_, ?_, fun _ => ?_, fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
  · simp only [show ¬ 0 = k + 1 by omega, ite_false]; exact b.place
  · simp only [show ¬ 0 = k + 1 by omega, ite_false]; exact b.start
  · by_cases z : k = 0
    · subst z; simp only [ite_true]; exact first rfl
    · simp only [show ¬ 1 = k + 1 by omega, ite_false]; exact b.first (by omega)
  · by_cases z : i = k
    · subst z; simp only [show ¬ i = i + 1 by omega, ite_true, ite_false]; exact f
    · have g := b.real i (by omega)
      simp only [show ¬ i = k + 1 by omega, show ¬ i + 1 = k + 1 by omega, z, ite_false] at g ⊢; exact g
  · by_cases z : i = k
    · subst z; simp only [show ¬ i = i + 1 by omega, ite_true, ite_false, e1, e2, e3]; exact brisk
    · have g := b.brisk i (by omega)
      simp only [show ¬ i = k + 1 by omega, z, ite_false] at g ⊢; exact g
  · simp only [ite_true]; exact Alike.refl r'

/-- **The low grabs of the first ten frames.** -/
theorem Trail10.fair (hk : k ≤ 9) (h : Trail10 k r) (e : Alike r s) (g : Grabs s q) (low : 0xA2 ≤ sideInput q 0xCE) : FairHold q := by
  obtain ⟨w, p, b, a⟩ := h
  exact (b.last (a.trans e)).fair hk (by simp only [ite_true]; exact g) low

/-! ## A frame with a grab -/

/-- What a path says of a low grab in the frame that starts in `r`. -/
def Fairs (r : Ram) : Prop := ∀ s q, Alike r s → Grabs s q → 0xA2 ≤ sideInput q 0xCE → FairHold q

/-- **From the enemies to the end of the frame**: `At8.ninth` for any path. -/
theorem At8.low (hn : n ≤ 401) {c : Plan.Core} (L : Fairs r) (x : At8 n r c) : Thru late.spec V c (late.Ran (fun _ r' => Grab9 r') r) := by
  cases x.how with
  | goes s q same real size free small armed right held low high =>
    obtain ⟨m, g⟩ := right
    refine (goes_half (fun hn h b H g => Hits.half_path hn hn h b H g) hn x.here x.body x.herd g size free small armed real).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨_, w | w⟩ := R.rel
    · exact .hurt w
    · exact .of_ne (by rw [w.does]; decide)
  | grabs s q same does height at_ kept =>
    refine (Thru.both (else_half (by omega) (.inr (.inl rfl)) x.here x.body x.herd does) (lane_tail x.here x.body does) (List.mem_singleton.2 rfl)
      (fun _ R => R.here.pc) (fun _ x => x.1)).mono fun c2 ⟨R, _, own⟩ =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨_, w | ⟨_, ce⟩⟩ := R.rel
    · exact .hurt w
    intro _
    rcases u8_split (sideInput q 0xCE) 0xA2 with a | a
    · exact .inl (by rw [ce, height]; exact a)
    · have g := at_.resolve_right fun k => (u8_absurd k a).elim
      exact .inr ((L s q same.alike g a).same fun i hi => (own i hi).trans (kept i hi))
  | leaves does =>
    have he : c.p.ram 0x0E = 3 ∨ c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 6 := does.imp id .inr
    refine (else_half (by omega) he x.here x.body x.herd rfl).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨_, w | ⟨w | ⟨w, _⟩, _⟩⟩ := R.rel
    · exact .hurt w
    · exact .of_ne (by rw [w]; rcases does with e | e <;> rw [e] <;> decide)
    · rw [w] at does; exact absurd does (by decide)

/-- **The body of the frame**: `body9` for any path. -/
theorem body_low (hn : n ≤ 401) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit8 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0) (w : Rested c.p.ram)
    (H : Herd n n c.p.ram) (L : Fairs c.p.ram) (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) :
    Thru late.spec [] c (late.Ran (fun _ r' => Grab9 r') c.p.ram) := by
  refine (cross8 h hf h2 m f e8 z z7 z6).bind fun c1 k => ?_
  rcases k with k | ⟨s, x⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .of_ne (by rw [k.1.same _ (all_cell (by decide)), e8]; decide)⟩
  have wh := f.moved m x.steered.same x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.post8 f m e8 w H lo (by omega) p).bind fun c2 ⟨M, _⟩ => Thru.drop (M.low hn L)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.sky8 f m e8 w H lo (by omega) zero).bind fun c2 ⟨M, _⟩ => M.low hn L)
  have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
  have l : placeR c1.p.ram < 802816 := by
    rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  exact Thru.drop (x.short9 hn w H ⟨by omega, l⟩)

/-! ## A frame without one -/

/-- `body8` further to the left: from pixel 3075 on, for 3104.5. -/
theorem body_goes (hn : n ≤ 401) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit8 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0) (w : Rested c.p.ram)
    (H : Herd n n c.p.ram) (mp : Mapping c.p.ram) (lo : 787200 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) : Thru late.spec [] c (late.Ran (Turn8 n) c.p.ram) := by
  have half {n : Nat} {m : UInt16} {c : Plan.Core} (hn : n ≤ 401) (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (H : Herd n n c.p.ram) (g : Right m c.p.ram) :=
    Hits.half_path hn hn h b H g
  refine (cross_low h hf h2 m f.toFit7 e8 z z7 z6).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, kl⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .paused k.1.same k.2⟩
  have wh := f.moved m x.steered.same x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.post_on f m e8 w H (by omega) (by omega) p).bind fun c2 ⟨M, g⟩ => Thru.drop (M.ends half hn fun e => (g e).1)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.sky_on f m e8 w H (by omega) (by omega) zero).bind fun c2 ⟨M, g⟩ => M.ends half hn fun _ => g.1)
  have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
  have l : placeR c1.p.ram < 802816 := by
    rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  exact Thru.drop (x.short8 half Falling.run_checked hn f m e8 w H mp kl (by omega) (by omega) ⟨by omega, l⟩ zero)

/-! ## `Fitted10` -/

/-- **`Fitted` for ten frames**, `k` of them behind him. -/
structure Fitted10 (k n : Nat) (c : Plan.Core) : Prop where
  eight : Eight k n c
  fit : Fit8 c.p.ram
  lane : Trail10 k c.p.ram

/-- **At the node.** `start` is `Fit.begins`. -/
theorem Fitted10.start {c : Plan.Core} (E : Eight 0 n c) (f : Fit8 c.p.ram) (place : placeR c.p.ram < 807168)
    (start : c.p.ram 0xB5 = 1 → placeR c.p.ram < 802048 ∨ From (footOf c.p.ram)) : Fitted10 0 n c := ⟨E, f, .start place start⟩

/-- **A tick that ends in normal control**, paused or not, for `k` ≤ 9. `Fit8` behind it is asked for, and `Brisk` in front of it. -/
theorem Fitted10.next {c c' : Plan.Core} {m : Nat} (hk : k ≤ 9) (hn : n ≤ 401) (h : Fitted10 k n c) (mp : Mapping c.p.ram)
    (brisk : c.p.ram 0xB5 = 1 → 805888 ≤ placeR c.p.ram → Brisk (footOf c.p.ram)) (t : Tick oneOne c m c') (e8 : c'.p.ram 0x0E = 8) (f' : Fit8 c'.p.ram)
    (rove : k = 0 → Rove c'.p.ram) :
    (Fitted10 k n c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ (Fitted10 (k + 1) (n + 1) c' ∧ c'.p.ram 0x09 = c.p.ram 0x09 + 1) := by
  obtain ⟨E, f, L⟩ := h
  have lo := E.low
  have hi := E.high
  have en := E.entry.ram
  have y := (late_tick (R := Turn8 n) E.entry fun d h' hf e => body_goes hn h' hf (by rw [e]; exact en.two) (by rw [e]; exact en.mem) (by rw [e]; exact f)
    (by rw [e]; exact E.does) (by rw [e]; exact E.size) (by rw [e]; exact E.free) (by rw [e]; exact E.small) (by rw [e]; exact E.rested) (by rw [e]; exact E.herd)
    (by rw [e]; exact mp) (by rw [e]; omega) (by rw [e]; omega)).2 m c' t
  have en' : Entry late.Between c' := { y.2 with ram := y.2.ram.1 }
  cases y.2.ram.2 with
  | paused same nine =>
    have sm := of_all same
    have kc (i : UInt16) (hi : i ∈ cells) : c'.p.ram i = c.p.ram i := same i (all_cell hi)
    have p : placeR c'.p.ram = placeR c.p.ram := place_same sm.alike.2
    have keep : ∀ i ∈ allKept.held, i ∈ all := by
      have : (allKept.held.all fun i => all.contains i) = true := by native_decide
      intro i hi; simpa using List.all_eq_true.1 this i hi
    have dn {j : Foe} (hj : j = 0 ∨ j = 1) : Falling.Downed j c.p.ram → Falling.Downed j c'.p.ram :=
      Falling.Untouched.downed hj fun i hi => same i (keep i (List.mem_append_left _ hi))
    refine .inl ⟨⟨⟨en', E.herd.same fun i hi => same i (keep i hi), E.trail.paused sm.alike, ?_, e8, (kc _ (by decide)).trans E.free,
      (kc _ (by decide)).trans E.small, (kc _ (by decide)).trans E.size, by rw [p]; exact lo, by rw [p]; exact hi⟩, f', L.paused sm.alike⟩, nine⟩
    unfold Rested; rw [same 0x791 (all_tick (by decide))]
    exact E.rested.imp id (.imp id fun ⟨a, b, d⟩ => ⟨a, dn (.inl rfl) b, dn (.inr rfl) d⟩)
  | goes s q same real herd turn does rested free small size held l u foot =>
    refine .inr ⟨⟨⟨en', herd, E.trail.next same.alike real, rested, does, free, small, size, by omega, by omega⟩, f', L.next brisk same.alike real fun z one near => ?_⟩, turn⟩
    by_cases far : placeR c'.p.ram < 802688
    · exact .inl far
    · exact .inr ((rove z).from one f'.airy (by omega) (by omega))
  | hurt _ g => exact absurd e8 g.1.ne
  | leaves _ g => rw [e8] at g; exact absurd g (by decide)
  | grabs _ _ _ _ g _ _ => rw [e8] at g; exact absurd g (by decide)

/-- **The tick in which he takes the pole in one of the first ten frames**: above `$A2`, or `FairHold` behind it. -/
theorem Fitted10.low {c c' : Plan.Core} {m : Nat} (hk : k ≤ 9) (hn : n ≤ 401) (h : Fitted10 k n c) (t : Tick oneOne c m c')
    (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : c'.p.ram 0xCE < 0xA2 ∨ FairHold c'.p.ram := by
  obtain ⟨E, f, L⟩ := h
  have lo := E.low
  have hi := E.high
  have en := E.entry.ram
  have fairs : Fairs c.p.ram := fun _ _ e g low => L.fair hk e g low
  refine ((late_tick (R := fun _ r' => Grab9 r') E.entry fun d h' hf e => ?_).2 m c' t).2.ram.2 on
  exact body_low hn h' hf (by rw [e]; exact en.two) (by rw [e]; exact en.mem) (by rw [e]; exact f) (by rw [e]; exact E.does) (by rw [e]; exact E.size)
    (by rw [e]; exact E.free) (by rw [e]; exact E.small) (by rw [e]; exact E.rested) (by rw [e]; exact E.herd) (by rw [e]; exact fairs) (by rw [e]; omega) (by rw [e]; omega)

#print axioms Fit.begins
#print axioms Path10.fair
#print axioms Fitted10.next
#print axioms Fitted10.low
end Smb.Level.Surface.Steer
