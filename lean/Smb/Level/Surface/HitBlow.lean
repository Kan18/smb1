import Smb.Level.Surface.SoledNear
import Smb.Level.Surface.EdgeArc
import Smb.Level.Surface.HitKeep
import Smb.Level.Surface.HitHigh
import Smb.Level.Surface.HurtRead
import Smb.Level.Surface.PurseFrame
import Smb.Level.Surface.PurseTurn
import Smb.Level.Play.Prize

/-!
# A frame of normal control in which he is hurt, for a Mario of any size, anywhere on the screen

`hurt_blow`: from the exit pipe to the pole, with no hammer about (`Coins`) and no power-up out (`$1B` ≠ `$2E`), a tick that ends with `$0E` = `$A` begins left of pixel 3009.5, and behind his movement (`c1`) it is a `Blow`: at the enemies there is a state `e` in
normal control, not faster upwards than before the collision and not sunk into the floor (`Strike`, `Unsped`), and the injury changes `e` as `Injured` says; he is in a goomba's reach; and above the screen or high up over
the stairs the frame has not moved him since his movement.

Three things are proved of the same run, and joined at its end: `Strides.struck`, `Strides.reach`, `Strides.floats`. In an odd frame only a hammer could hurt him.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided Overhead Soled Strike Unsped restRows)
open Smb.Level.Play.Hurt (Injured evens odds)
open Smb.Level.Surface.Arcs (Lofty floatL lofty_run Hills HillsBy went_by clear_wide aside_by1)
open Smb.Level.Surface.Purse (parity collide_coins stray_even stray_odd stray_nine ctrl_odd clear_calm)

/-! ## The level's numbers, in 256ths of a pixel -/

/-- Pixel 3009.5: right of it no goomba reaches him up to charge 1415 (`n` ≤ 400). -/
local notation "poleFrom" => (770432 : Int)
/-- Pixel 3184.5, behind the pole. -/
local notation "poleTo" => (815232 : Int)

variable {r r' s q e : Ram} {c c' : Plan.Core} {n : Nat}

/-- **What a frame in which he is hurt has done**, from behind his movement `q` to its end `r'`. -/
structure Blow (n : Nat) (q r' : Ram) : Prop where
  hit : ∃ e : Ram, Collided q e ∧ Strike q e ∧ Unsped q e ∧ e 0x0E = 8 ∧ Injured e r'
  /-- He is in a goomba's reach: left of pixel 2806 + `n`/2. -/
  early : 2 * Push.px r' < 5612 + n
  /-- In an odd frame only a hammer could have hurt him. -/
  even : evens.mem (r' 9) = true
  still : Lofty q → ∀ a ∈ floatL, r' a = q a

private theorem coin_foe : ∀ i ∈ coinCells, i ∈ foes ∧ i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (coinCells.all fun i => foes.contains i && (decide (i < 0x800) && !inRanges moveRanges i)) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem six_held : 0x1B ∈ allKept.held := by native_decide
private theorem float_kept : ∀ a ∈ floatL, a ∈ Play.Hurt.kept := by decide

theorem Strides.coins (x : Strides r s c) (co : Coins r) : Coins c.p.ram := fun a ha => by
  obtain ⟨f, l, o⟩ := coin_foe a ha
  rw [x.moved.same a l o, x.steered.same a (foe_cell f)]; exact co a ha
theorem Strides.armed (x : Strides r s c) (w : Rested r) : Armed c.p.ram := armed_of w x.stomp fun _ hk g => x.downed hk g

private theorem no_a {Q : Plan.Core → Prop} (t : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 0x0E ≠ 0xA) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → Q c') := t.mono fun _ ⟨p, k⟩ => ⟨p, fun a => absurd a k⟩

/-- **Who hurts him**: a goomba in his reach, in an even frame. -/
theorem Strides.reach (hn : n ≤ 5000) (x : Strides r s c) (cl : ∀ {e : Ram}, (∀ a ∈ boxed8, e a = c.p.ram a) → e 0x0E = 8 → By1 c.p.ram e → 5612 + n ≤ 2 * Push.px e → ∃ m, Arcs.Clear n m e)
    (w : Rested r) (H : Herd n n r) (co : Coins r) (np : r 0x1B ≠ 0x2E) (lo : 256 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 1048576) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → evens.mem (c'.p.ram 9) = true ∧ 2 * Push.px c'.p.ram < 5612 + n ∧ placeR c.p.ram ≤ placeR c'.p.ram + 256) := by
  refine (collide_coins x.here (behind_of x.stack x.steer)).bind fun d ⟨h, b, _, C, cc, si⟩ => ?_
  have cd := cc (x.coins co)
  have six : Hurts.Bare5 d.p.ram ∨ Purse.Fresh d.p.ram := si.imp (fun k => .inr (by rw [k.2, x.held 0x1B six_held]; exact np)) id
  have Hd := C.herd (H.same x.held)
  have stray (e : d.p.ram 0x0E = 3 ∨ d.p.ram 0x0E = 4 ∨ d.p.ram 0x0E = 6) := (parity (d.p.ram 9)).elim (stray_even h b e) fun v => stray_odd h b e v cd
  rcases Collided.mode C x.eight.1 with e | e | e | e
  · have two := Collided.two C e
    have fast := Collided.fast C e
    have z7 : d.p.ram 0x747 = 0 := (fast _ (by decide)).trans x.free
    have w8 : Armed d.p.ram := armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)
    obtain ⟨b1, _⟩ := aside_by1 (Collided.beside C e).2 lo (by omega)
    by_cases far : 5612 + n ≤ 2 * Push.px d.p.ram
    · obtain ⟨m, g⟩ := cl (fun a ha => fast a (by revert a; decide)) e b1 far
      exact no_a (clear_calm hn h b Hd g z7 cd six)
    rcases parity (d.p.ram 9) with v | v
    · refine (Hurts.injured h b e ((two _ (by simp)).trans x.eight.2) z7 (w8.imp id And.left)).mono fun c' ⟨p, k⟩ => ⟨p, fun a => ?_⟩
      have I := k a
      have px : Push.px c'.p.ram = Push.px d.p.ram := by unfold Push.px; rw [I.same 0x6D (by decide), I.same 0x86 (by decide)]
      have pl : placeR c'.p.ram = placeR d.p.ram := by rw [px_place, px_place, px, I.same 0x400 (by decide)]
      exact ⟨by rw [I.same 9 (by decide)]; exact v, by omega, by rw [pl]; exact b1.low⟩
    · exact no_a (ctrl_odd h b e z7 v cd)
  · exact no_a (stray (.inl e))
  · exact no_a (stray (.inr (.inr e)))
  · exact no_a (stray (.inr (.inl e)))

/-- **What the collision has done before he is hurt.** -/
theorem Strides.struck (x : Strides r s c) (w : Rested r) (over : Overhead c.p.ram) (soled : Soled c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → evens.mem (c'.p.ram 9) = true → ∃ e : Ram, Collided c.p.ram e ∧ Strike c.p.ram e ∧ Unsped c.p.ram e ∧ e 0x0E = 8 ∧ Injured e c'.p.ram) := by
  refine (both_foes Falling.run_checked x.here (behind_of x.stack x.steer) over soled x.falls.state).bind fun d ⟨⟨h, b, _, C⟩, W⟩ => ?_
  have stray (e : d.p.ram 0x0E = 3 ∨ d.p.ram 0x0E = 4 ∨ d.p.ram 0x0E = 6) :
      Thru late.spec V d fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → evens.mem (c'.p.ram 9) = true → ∃ e : Ram, Collided c.p.ram e ∧ Strike c.p.ram e ∧ Unsped c.p.ram e ∧ e 0x0E = 8 ∧ Injured e c'.p.ram) := by
    by_cases v : evens.mem (d.p.ram 9) = true
    · exact no_a (stray_even h b e v)
    · exact (stray_nine h b).mono fun c' ⟨p, k⟩ => ⟨p, fun _ v' => absurd (k ▸ v') v⟩
  rcases Collided.mode C x.eight.1 with e | e | e | e
  · have two := Collided.two C e
    have fast := Collided.fast C e
    have w8 : Armed d.p.ram := armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)
    exact (Hurts.injured h b e ((two _ (by simp)).trans x.eight.2) ((fast _ (by decide)).trans x.free) (w8.imp id And.left)).mono fun c' ⟨p, k⟩ =>
      ⟨p, fun a _ => ⟨_, C, (W e).1, (W e).2, e, k a⟩⟩
  · exact stray (.inl e)
  · exact stray (.inr (.inr e))
  · exact stray (.inr (.inl e))

/-- **Above the screen and high up over the stairs** nothing moves him. -/
theorem Strides.floats (x : Strides r s c) (w : Rested r) (dry : c.p.ram 0x704 = 0) (hl : HillsBy 19712 c.p.ram) (L : Lofty c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 0xA → ∀ a ∈ floatL, c'.p.ram a = c.p.ram a) :=
  (lofty_run x.here x.stack x.steer hl x.falls.state dry L).bind fun d ⟨h, b, k⟩ =>
    (Hurts.injured h b ((k _ (by simp)).trans x.eight.1) ((k _ (by simp)).trans x.eight.2) ((k _ (by simp)).trans x.free) (by rw [k _ (by simp)]; exact (x.armed w).imp id And.left)).mono fun _ ⟨p, i⟩ =>
      ⟨p, fun a j hj => ((i a).same j (float_kept j hj)).trans (k j (List.mem_append_left _ hj))⟩

/-- What a frame that hurts him has done: `r` before it. -/
def Smites (n : Nat) (r r' : Ram) : Prop := r' 0x0E = 0xA → placeR r < poleFrom ∧ ∃ (s : Ram) (c1 : Plan.Core), Strides r s c1 ∧ Blow n c1.p.ram r'

theorem blow_body (hn : n ≤ 400) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : late.Mem c.p.ram)
    (S : Falling.Sound c.p.ram) (f : FitW c.p.ram) (H : Herd n n c.p.ram) (co : Coins c.p.ram) (np : c.p.ram 0x1B ≠ 0x2E) (hl : Hills c.p.ram) (hi : placeR c.p.ram < poleTo)
    (ways : placeR c.p.ram < poleFrom → ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 →
      256 * ((Smb.Bound.SpeedLink.hc c.p.ram).L.toNat : Int) ≤ placeR q → Overhead q ∧ Soled q) :
    Thru late.spec [] c (late.Ran (Smites n) c.p.ram) := by
  obtain ⟨e8, z7, z⟩ := S.play
  refine (Arcs.stride_unseen map_follows h hf h2 m f e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, kl, un⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun a => by
      rw [k.same 0x0E (all_cell (by decide)), e8] at a; exact absurd a (by decide)⟩
  have mo := f.moved m z x.steered x.moved
  have ro := f.right_of m z x.steered x.moved
  have lo : 4096 ≤ placeR c1.p.ram := by have := f.low; omega
  have cl {e : Ram} (sc : ∀ a ∈ boxed8, e a = c1.p.ram a) (e8 : e 0x0E = 8) (b : By1 c1.p.ram e) (far : 5612 + n ≤ 2 * Push.px e) : ∃ m, Arcs.Clear n m e :=
    clear_wide f m z x.steered x.moved x.box sc e8 b (by omega) (by omega) far
  have base := went_by (by omega) x cl S.quiet H un (by omega) (by omega)
  have near := x.reach (by omega) cl S.quiet H co np (by omega) (by omega)
  have one := base.both near (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)
  by_cases left : placeR c.p.ram < poleFrom
  · obtain ⟨a, b⟩ := ways left _ (fun a ha => kl a (List.mem_append_left _ ha)) mo.1 mo.2 ro
    have two := one.both (x.struck S.quiet a b) (List.mem_singleton.2 rfl) (fun _ R => R.1.here.pc) (fun _ x => x.1)
    have dry : c1.p.ram 0x704 = 0 := (x.moved.same _ (by decide) (by decide)).trans (x.steered.same.dry (mem_dry m).1).swim
    by_cases L : Lofty c1.p.ram
    · refine Thru.drop ((two.both (x.floats S.quiet dry (HillsBy.moved hl (fun a ha => kl a (List.mem_append_right _ ha)) mo.1 mo.2) L) (List.mem_singleton.2 rfl) (fun _ R => R.1.1.here.pc) (fun _ x => x.1)).mono ?_)
      rintro c' ⟨⟨⟨R, _, N⟩, _, T⟩, _, F⟩
      exact ⟨R.here, R.flags, R.mem, R.two, R.same, fun a => ⟨left, s, c1, x, T a (N a).1, (N a).2.1, (N a).1, fun _ => F a⟩⟩
    · refine Thru.drop (two.mono ?_)
      rintro c' ⟨⟨R, _, N⟩, _, T⟩
      exact ⟨R.here, R.flags, R.mem, R.two, R.same, fun a => ⟨left, s, c1, x, T a (N a).1, (N a).2.1, (N a).1, fun k => absurd k L⟩⟩
  · refine Thru.drop (one.mono ?_)
    rintro c' ⟨R, _, N⟩
    refine ⟨R.here, R.flags, R.mem, R.two, R.same, fun a => ?_⟩
    obtain ⟨_, e, p⟩ := N a
    have := (c'.p.ram 0x400).toNat_lt
    rw [px_place c'.p.ram] at p
    omega

open Stride in
/-- **A tick from normal control that hurts him**, up to charge 1415. The premises are those of `edge_seen`, with `Coins` (which `Untouched` has), `Prize.NoUp` and the map between the pipe and the pole. -/
theorem hurt_blow (hn : n ≤ 400) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitW c.p.ram) (H : Herd n n c.p.ram) (M : Mapping c.p.ram) (co : Coins c.p.ram) (np : Play.Prize.NoUp c.p.ram) (hl : Hills c.p.ram)
    (hi : placeR c.p.ram < poleTo) : ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 0xA →
      placeR c.p.ram < poleFrom ∧ ∃ (s : Ram) (c1 : Plan.Core), Strides c.p.ram s c1 ∧ Blow n c1.p.ram c'.p.ram := by
  have scr := M.screen
  have w := UInt16.lt_iff_toNat_lt.1 f.world
  rw [← screen_left] at w
  have near := (shown_right f.shown (by omega) w).2
  rw [place_split] at near
  have sub := (c.p.ram 0x400).toNat_lt
  have t := late_tick (R := Smites n) E fun d h hf e => blow_body hn h hf (by rw [e]; exact E.ram.two) (by rw [e]; exact E.ram.mem) (by rw [e]; exact S) (by rw [e]; exact f) (by rw [e]; exact H)
    (by rw [e]; exact co) (by rw [e]; exact np) (by rw [e]; exact hl) (by rw [e]; exact hi) (by
      rw [e]
      exact fun hi q e a b l => ⟨M.overhead_on e f.shown (by omega) w (by omega) (by omega),
        (M.soled_near (fun a ha => e a (by
          simp only [lows, restRows, Falling.headRows, Falling.brows, Falling.soles, List.mem_append] at ha ⊢
          exact ha.elim (fun h => .inl (h.elim (fun h => .inl (.inr h)) .inr)) .inr)) (by rw [← screen_left] at l; omega) (by omega) (by unfold placeR at b ⊢; omega)).1⟩)
  exact fun m c' x => (t.2 m c' x).2.ram.2

#print axioms hurt_blow
end Smb.Level.Surface.Steer
