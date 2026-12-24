import Smb.Level.Surface.CommonBase
import Smb.Level.Surface.SwiftTick

/-!
# `Swift` and `Low` at every charge, for `Common.Path.hit`

`Nimble`: both hold in normal control. While he is hurt `Raised` has them (`Poise`), and `Sick` has `Raised`.

* `nimble_next`: a tick from `Path`, `Sick` or `Leapt` keeps it. Asked for by name: a stomp by who has not jumped leaves him at `$CE` = `$68` or lower down (`Stomps`), and `LastFrame.low` of the frame in which control comes back.
* `Carried.nimble`: any `S` that is carried and gives the two is carried together with `Nimble`.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Steer (FitP late_tick mem_dry Same)
open Smb.Level.Surface.Arcs (stride_primed clear_primed went_by)

variable {n : Nat} {r r' q s : Ram} {c c' : Plan.Core}

/-- The first frame of a jump from the floor. -/
theorem primed_swift (P : Primed s) (d : Fall.Dry s) (e8 : s 0x0E = 8) (a : airOf q = airOf (moveRam s)) : Swift q := by
  obtain ⟨xa, l⟩ := P.air
  have k : airOf q = airMove (leap 0xB000 xa) false := by rw [a, primed_goes d (by rw [e8]; decide) P, l]
  intro u v
  have w : cat (q 0x9F) (q 0x433) = (airOf q).w := rfl
  show 0x28 ≤ (airOf q).g ∧ 0x90 ≤ (airOf q).d
  have b : (airOf q).w < 0xFC00 := by rw [← w]; unfold cat; generalize q 0x9F = a at *; generalize q 0x433 = b at *; bv_decide
  rw [k] at b ⊢
  simp only [airMove, leap, cat, tbl7, jumpClass, Smb.Routine.gravityVel, Bool.false_eq_true, ite_false] at b ⊢
  bv_decide

/-- He has jumped. -/
theorem primed_low (P : Primed s) : Low s := fun f _ => by
  obtain ⟨xa, l⟩ := P.air
  have d : s 0x70A = (leap 0xB000 xa).d := congrArg AirS.d l
  rw [f.1] at d
  simp only [leap, tbl7, jumpClass] at d
  exact absurd d (by bv_decide)

/-- **A tick with a jump that waits** ends in `Swift`, if it is not paused. -/
theorem primed_swift_tick (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitP c.p.ram) (H : Herd n n c.p.ram) (P : Primed c.p.ram) (hi : placeR c.p.ram < 778240) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Same c.p.ram c'.p.ram ∨ Swift c'.p.ram := fun m c' t e8 => by
  have m := E.ram.mem
  obtain ⟨r8, z7, z⟩ := S.play
  have x := late_tick (R := fun r r' => r' 0x0E = 8 → Same r r' ∨ Swift r') E fun d h' hf e => by
    have w := S.quiet
    have two := E.ram.two
    rw [← e] at m f H P r8 z7 z hi w two
    refine (stride_primed Steer.rest_follows h' hf two m f r8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, _, un⟩
    · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ => .inl (Steer.of_all k.same)⟩
    have mo := f.moved m z x.steered x.moved
    have lo : 4096 ≤ placeR c1.p.ram := by have := f.right_of m z x.steered x.moved; have := f.low; omega
    have h := x.steered.same
    have Ps : Primed s := P.same fun i hi => h i (by revert i; decide)
    have sw := primed_swift Ps (h.dry (mem_dry m).1) ((h _ (by decide)).trans r8) (airOf_congr fun i hi => x.moved.agree i (by revert i; decide))
    have arcs := went_by (n := n) (by omega) x (fun sc e8 b far => clear_primed f m z x.steered x.moved x.box sc e8 b (by omega) (by omega) far) w H un (by omega) (by omega)
    exact Thru.drop (arcs.mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, fun k => .inr (sw.went (R.rel k).choose_spec)⟩)
  exact (x.2 _ c' t).2.ram.2 e8

#print axioms primed_swift_tick
end Smb.Level.Surface.Perched

namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Perched (Swift Low swift_tick primed_swift_tick primed_low)

variable {n q B : Nat} {c c' : Plan.Core} {S : Smb.Level.Cls}

/-- **In normal control** only the jump with a run-up is faster upwards than 4 pixels a frame, and who has not jumped does not get above `$CE` = 8. -/
def Nimble (_ : Nat) (c : Plan.Core) : Prop := c.p.ram 0x0E = 8 → Swift c.p.ram ∧ Low c.p.ram

/-- **Asked for by name**: behind a stomp by who has not jumped he is at `$CE` = `$68` or lower down. -/
def Stomps (S : Smb.Level.Cls) : Prop := ∀ {n q c c'}, q < 1415 → Base q c → S q c → Path n q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 → Steer.Fresh c'.p.ram → c'.p.ram 0x9F = 0xFC → 0x6800 ≤ Arcs.drop c'.p.ram

theorem Path.nimble (h : Path n q c) (hq : q < 1415) (k : Charted c.p.ram) (s : Nimble q c) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8)
    (st : Steer.Fresh c'.p.ram → c'.p.ram 0x9F = 0xFC → 0x6800 ≤ Arcs.drop c'.p.ram) : Swift c'.p.ram ∧ Low c'.p.ram := by
  have w := h.way
  have x := swift_tick (n := n) (by have := h.roamed.clock; omega) h.roamed.entry h.sound (h.fitE k.ground).toFitW h.roamed.herd h.high w.arc.pull w.pulled (by have := w.left; omega) 1 c' t e8
  obtain ⟨a, b⟩ := s h.play.mode
  exact ⟨x.swift a, (x.low b).elim id fun v f u => Low.stomped v (Int.le_trans (by decide) (st f v)) f u⟩

/-- **The frame in which control comes back.** -/
theorem Healing.nimble (h : Healing Raised B n q c) (hq : q < 1415) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8)
    (lo : c'.p.ram 0x9F = 0xFC → c.p.ram 0x9F < 0x80 → 0xA6 ≤ c'.p.ram 0xCE ∧ c'.p.ram 0xB5 = 1) : Swift c'.p.ram ∧ Low c'.p.ram := by
  have P := h.hts.poise
  cases ((h.tick raised_heights (by omega)).2 1 c' t).2 with
  | paused h => exact absurd (h.task.symm.trans e8) (by decide)
  | dying h => exact absurd (h.does.symm.trans e8) (by decide)
  | grows _ d => rw [e8] at d; exact absurd d (by decide)
  | free _ _ T _ _ _ _ =>
    rcases T with w | ⟨_, v, _, d⟩
    · exact ⟨P.swift.same fun i hi => w i (by revert i; decide), P.low.same (Arcs.drop_same fun i hi => w i (by revert i; decide)) (Arcs.fast_same (w _ (by decide)) (w _ (by decide))) (w _ (by decide)) (w _ (by decide))⟩
    · obtain ⟨a, b⟩ := lo v d
      refine ⟨fun _ l => absurd (v ▸ l) (by decide), .stomped v ?_⟩
      have a := UInt8.le_iff_toNat_le.1 a
      have : (0xA6 : UInt8).toNat = 166 := rfl
      rw [Arcs.drop_ce b]; omega

theorem Leapt.nimble (h : Leapt n q c) (hq : q < 1415) (s : Nimble q c) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) : Swift c'.p.ram ∧ Low c'.p.ram := by
  have ⟨primed, one, _, hi⟩ := h.jump
  have play := h.sound.play
  have hn : n ≤ 401 := by have := h.roamed.clock; omega
  have f : Steer.FitP c.p.ram := .of_whole h.wide (by decide) h.sound.aloft.toAiry (fun _ => by rw [primed.word]; decide) (by rw [one]; decide) fun z => by rw [one] at z; exact absurd z (by decide)
  have still (same : Steer.Same c.p.ram c'.p.ram) : Swift c'.p.ram ∧ Low c'.p.ram := by
    obtain ⟨a, b⟩ := s play.mode
    exact ⟨a.same fun i hi => same i (by revert i; native_decide),
      b.same (Arcs.drop_same fun i hi => same i (by revert i; native_decide)) (Arcs.fast_same (same _ (by native_decide)) (same _ (by native_decide))) (same _ (by native_decide)) (same _ (by native_decide))⟩
  rcases primed_swift_tick hn h.roamed.entry h.sound f h.roamed.herd primed hi 1 c' t e8 with same | sw
  · exact still same
  · rcases ((h.next hn).2 1 c' t).2 with g | l
    · cases g with
      | on g =>
        obtain ⟨n', _, p⟩ := g
        have x := ((Steer.primed_seen hn h.roamed.entry h.sound f h.roamed.herd primed one h.jump.sane h.laid.map hi).2 1 c' t).2.2
        cases x with
        | paused _ same => exact still same
        | goes _ _ _ _ j => exact ⟨sw, fun f => absurd j (Arcs.fresh_not_jumped f)⟩
        | hurt _ o => exact absurd e8 o.ne
        | leaves d => rw [e8] at d; exact absurd d (by decide)
        | holds d => rw [e8] at d; exact absurd d (by decide)
      | hurt _ o => exact absurd e8 o.ne
      | leaves d => rw [e8] at d; exact absurd d (by decide)
      | grabs d => rw [e8] at d; exact absurd d (by decide)
    · exact ⟨sw, primed_low l.jump.primed⟩

/-- **`Carried.next`.** -/
theorem nimble_next (hB : B < 801280) (V : Void.Bare c.p.ram) (hq : q < 1415) (s : Nimble q c) (h : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c) (K : Path n q c → Charted c.p.ram)
    (st : Path n q c → c'.p.ram 0x0E = 8 → Steer.Fresh c'.p.ram → c'.p.ram 0x9F = 0xFC → 0x6800 ≤ Arcs.drop c'.p.ram)
    (lo : Healing Raised B n q c → c'.p.ram 0x0E = 8 → c'.p.ram 0x9F = 0xFC → c.p.ram 0x9F < 0x80 → 0xA6 ≤ c'.p.ram 0xCE ∧ c'.p.ram 0xB5 = 1)
    (t : Tick oneOne c 1 c') : Nimble (q + 1) c' := fun e8 => by
  rcases h with h | (h | h | h) | h
  · exact h.nimble hq (K h) s t e8 (st h e8)
  · cases ((h.tick raised_heights (by omega)).2 1 c' t).2 with
    | on h => exact absurd (h.task.symm.trans e8) (by decide)
    | runs h => exact absurd (h.task.symm.trans e8) (by decide)
    | dying h => exact absurd (h.does.symm.trans e8) (by decide)
  · cases ((h.tick raised_heights (by omega) (by show _ < 806912 + 640; omega) V).2 1 c' t).2 with
    | on h => exact absurd (h.task.symm.trans e8) (by decide)
    | last h => exact absurd (h.task.symm.trans e8) (by decide)
    | dying h => exact absurd (h.does.symm.trans e8) (by decide)
  · exact h.nimble hq t e8 (lo h e8)
  · exact h.nimble hq s t e8

/-- **It is carried** with any `S` that gives the two stomps. -/
theorem Carried.nimble (hB : B < 801280) (h : Carried B S) (st : Stomps S) (L : LastFrame B fun q c => Base q c ∧ S q c) : Carried B fun q c => S q c ∧ Nimble q c :=
  ⟨fun a d r => ⟨h.start a d r, fun _ => r.swift⟩, fun hq b s x K H t o => ⟨h.next hq b s.1 x K H t o,
    nimble_next hB b.1.bare hq s.2 x K (fun h e8 f v => st hq b s.1 h t e8 f v) (fun h e8 v d => (L.low (by omega) ⟨b, s.1⟩ h t e8 v d).imp id And.left) t⟩⟩

#print axioms Carried.nimble
end Smb.Level.Surface.Common
