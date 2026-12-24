import Smb.Level.Play.Walk
import Smb.Level.Play.LaunchStep
import Smb.Level.Play.Opening

/-!
# The launch: Mario's first 31 frames of play, and the envelope after them

`launch_frame` is `walk_frame` with the invariant `Launch` (the check of `Smb.Exec.Launch`) in place of the envelope
`Way`. It needs four facts about the frame that only the level can give (`OpenFrame`): no wall stops a direction
(`$490 & 3 = 3`), the area is not water, and the frames of certain air (`airLeft`, from `$1D` and `$782`) go on as on open
ground. After 31 frames `launch_way` gives the envelope `Way (40 * 256) 417 28 12`, which goes on at 640 a frame, and
`launch_place` the bound at frame 367.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (readX X stepX stopped forward raw source credit gain)
open Smb.Exec.Launch (LX LS succ lrOf airAfter allowL)
open Smb.Model.Play

/-! ## The frames of certain air -/

/-- The frames of air still certain, read at the start of a frame (`$8178`): none on the ground (`Player_State $1D = 0`);
in the air `JumpSwimTimer $782` less 12, and at least 1. A jump sets `$782` to `$20` and the timers take one off each frame:
in the recorded run the jump is in frame 195, `airLeft` is 20 at the start of frame 196 and 1 at
the start of frame 215, the 21st frame of air, in which he lands. -/
def airLeft (r : Ram) : Nat := if r 0x1D = 0 then 0 else max 1 ((r 0x782).toNat - 12)

theorem airLeft_ne {r : Ram} (h : airLeft r ≠ 0) : r 0x1D ≠ 0 := by
  unfold airLeft at h; intro e; simp [e] at h

/-! ## The level's part -/

/-- **What a frame of the launch needs of the level.** The frame goes from `r` (its start, as `walk_frame` has it) to `r'`
(the start of the next). If his routine runs, `a` is the state at `$B0E9` and `b` the one at `$B15A` (the first two cuts of
`walkEffs`), and the rest of the frame takes `b` to `r'`:
- `coll`: `Player_CollisionBits $490` at `$B0E9` has both low bits set, so no wall takes away a direction;
- `area`: `AreaType $74E` at `$B0E9` is not 0 (water);
- `air`: the frames of certain air go on as `airNext` says, `Player_State $1D` at `X_Physics` being `source a 0x1D`
  (on the ground he stays there unless he jumps; a jump keeps him in the air 21 frames; then he may land or not);
- `idle`: if the frame keeps what `beforeMove` keeps, as a frame without his routine does, `idleNext`: the counter is kept
  or, in the air, goes on as in a frame of air. -/
structure OpenFrame (fin : UInt8) (col : Nat) (r r' : Ram) : Prop where
  coll : ∀ a b, beforeMove.Still r a → Stepped a b → Trail colliding ((walkEffs fin col).drop 1) b r' → a 0x490 &&& 3 = 3
  area : ∀ a b, beforeMove.Still r a → Stepped a b → Trail colliding ((walkEffs fin col).drop 1) b r' → a 0x74E ≠ 0
  air : ∀ a b, beforeMove.Still r a → Stepped a b → Trail colliding ((walkEffs fin col).drop 1) b r' →
    airNext (airLeft r) (source a 0x1D) (airLeft r')
  idle : beforeMove.Still r r' → idleNext (airLeft r) (airLeft r')

/-! ## The inputs of `X_Physics` -/

theorem jump_keep (q : Ram) (i : UInt16)
    (h : i ∈ ([0x490, 0x74E, 0x0E, 0x783, 0x0A, 0x6FC, 0x0C] : List UInt16)) : jumpApply q i = q i := by
  unfold jumpApply
  split
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [Ram.set]
  · rfl

theorem jump_1D (q : Ram) : jumpApply q 0x1D = 1 ∨ jumpApply q 0x1D = q 0x1D := by
  unfold jumpApply
  split
  · left; simp (config := { decide := true }) [Ram.set]
  · right; rfl

set_option maxRecDepth 10000 in
/-- What `PlayerCtrlRoutine` makes of the joypad before `X_Physics`, outside a dying frame: `$0A` and `$0C` from `$6FC`, and
`$1D` set only by a jump. -/
theorem source_cells (r : Ram) (h8 : r 0x0E = 8) :
    source r 0x490 = r 0x490 ∧ source r 0x74E = r 0x74E ∧ source r 0x0E = r 0x0E ∧ source r 0x783 = r 0x783 ∧
      source r 0x0A = source r 0x6FC &&& 0xC0 ∧ source r 0x0C ≤ 3 ∧
      (source r 0x1D = 0 → r 0x1D = 0 ∧ source r 0x0C = lrOf (source r 0x6FC)) ∧
      (r 0x1D ≠ 0 → source r 0x1D ≠ 0) := by
  have e8 : (r 0x0E == 0x0B) = false := by rw [h8]; decide
  let q := crouchApply (ctrlInApply r)
  have hq (i : UInt16) (h : i ∈ ([0x490, 0x74E, 0x0E, 0x783, 0x0A, 0x6FC, 0x0C] : List UInt16)) : source r i = q i :=
    jump_keep q i h
  have q490 : q 0x490 = r 0x490 := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e8]
  have q74E : q 0x74E = r 0x74E := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e8]
  have q0E : q 0x0E = r 0x0E := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e8]
  have q783 : q 0x783 = r 0x783 := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e8]
  have q1D : q 0x1D = r 0x1D := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e8]
  have q6FC : q 0x6FC = ctrlInJoy r := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e8]
  have q0A : q 0x0A = ctrlInJoy r &&& 0xC0 := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e8]
  have q0C : q 0x0C = bif ctrlInDown r then 0 else ctrlInJoy r &&& 3 := by
    simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e8]
  have s1D : source r 0x1D = 1 ∨ source r 0x1D = r 0x1D := by
    rcases jump_1D q with h | h
    · exact .inl h
    · exact .inr (h.trans q1D)
  rw [hq 0x490 (by decide), hq 0x74E (by decide), hq 0x0E (by decide), hq 0x783 (by decide), hq 0x0A (by decide),
    hq 0x6FC (by decide), hq 0x0C (by decide), q490, q74E, q0E, q783, q6FC, q0A, q0C]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun h0 => ?_, fun h1 => ?_⟩
  · generalize ctrlInJoy r = j
    cases ctrlInDown r <;> simp only [Bool.cond_true, Bool.cond_false] <;> bv_decide
  · have r0 : r 0x1D = 0 := by
      rcases s1D with h | h
      · rw [h] at h0; exact absurd h0 (by decide)
      · rw [h] at h0; exact h0
    refine ⟨r0, ?_⟩
    unfold ctrlInDown lrOf
    rw [r0]
    generalize ctrlInJoy r = j
    cases h4 : (j &&& 4 != 0) <;> cases h3 : (j &&& 3 != 0) <;> simp
  · rcases s1D with h | h
    · rw [h]; decide
    · rw [h]; exact h1

/-! ## One frame -/

set_option maxHeartbeats 1000000 in
/-- **His routine, and a push out of a wall** (`moved` without the envelope): `pace` grows by at most `allowL` of the speed
the routine gives, and the speed cells are the step's, perhaps stopped. -/
theorem launch_moved {a b c d : Ram} (h8 : a 0x0E = 8) (s : Steer a) (world : (hc a).L < 0xFF00)
    (st : Stepped a b) (bc : colliding.Still b c) (cd : c = d ∨ Push.Pushed c d) :
    Steer d ∧ pace d ≤ pace a + allowL (speed a) ∧ readX d = stopped (readX (raw (source a))) (d 0x57) ∧
      (d 0x57 = speed a ∨ d 0x57 = 0) := by
  have ag := st.agree (steady st.dry s)
  have g {i : UInt16} (hi : Mcell i = true) : b i = moveRam a i := ag i hi
  have hb : hc b = hc (moveRam a) := by
    simp only [hc, g (i := 0x6D) (by decide), g (i := 0x86) (by decide), g (i := 0x400) (by decide), g (i := 0x71A) (by decide),
      g (i := 0x71C) (by decide), g (i := 0x71B) (by decide), g (i := 0x71D) (by decide), g (i := 0x3A1) (by decide), g (i := 0x57) (by decide),
      g (i := 0x6FF) (by decide), g (i := 0x755) (by decide), g (i := 0x785) (by decide), g (i := 0x09) (by decide)]
  have xb : readX b = readX (moveRam a) := by
    simp only [readX, g (i := 0x57) (by decide), g (i := 0x705) (by decide), g (i := 0x33) (by decide), g (i := 0x45) (by decide),
      g (i := 0x700) (by decide), g (i := 0x703) (by decide)]
  have fb : Falls b := (move_falls st.dry s.falls h8).congr fun i hi => by
    rw [← moveRam_eq]
    exact g (by revert i; decide)
  obtain ⟨lock, lr, hm⟩ := hc_move (r := a) st.dry.spring
  have hb := hb.trans hm
  have ok := speed_ok s.speed
  have bc' := Coast.of_colliding bc
  have cd' : (∀ i, i ∉ Push.pushed → d i = c i) ∧ ((hc d).P = (hc c).P ∨ (hc d).P = (hc c).P - 1 ∨ (hc d).P = (hc c).P + 1 ∧ ((hc c).spd - 1) &&& 0x80 ≠ 0) ∧
      (d 0x57 = c 0x57 ∨ d 0x57 = 0) := by
    rcases cd with rfl | p
    · exact ⟨fun _ _ => rfl, .inl rfl, .inl rfl⟩
    · exact ⟨p.1, push_ways p⟩
  obtain ⟨same, ways, spd⟩ := cd'
  have eP : (hc c).P = (hc b).P := by
    simp only [hc, HC.P, bc'.1.own 0x6D (by decide), bc'.1.own 0x86 (by decide)]
  have eS : (hc c).spd = (hc b).spd := bc'.2
  rw [eP, eS] at ways
  have keep {i : UInt16} (hi : i ∈ marioCells) (h1 : i ≠ 0x6D) (h2 : i ≠ 0x86) : d i = b i :=
    (same i (by revert i; decide)).trans (bc'.1.own i hi)
  obtain ⟨n1, n2, n3⟩ := nudged (r := b) (r' := d) rfl fun i hi h1 h2 => keep (by revert i; decide) h1 h2
  have str := stride_c (hc a) (speed a) lock lr (hc d).P ok s.edge world
  simp only at str
  rw [← hb] at str
  obtain ⟨s1, s2, _, s4, s5⟩ := str
  have q := s4 ways
  have sh := shown_c (hc a) (speed a) lock lr (hc d).P ok s.edge s.shown world
  simp only at sh
  rw [← hb] at sh
  have b57 : b 0x57 = speed a ∨ b 0x57 = 0 := s1
  have d57 : d 0x57 = speed a ∨ d 0x57 = 0 := by
    rcases spd with e | e
    · rw [e, bc'.2]; exact b57
    · exact .inr e
  refine ⟨⟨?_, n2.trans s2, n3.trans (sh (ways.imp id fun h => h.imp id (·.1))), ?_, ?_⟩, ?_, ?_, d57⟩
  · rw [keep (by decide) (by decide) (by decide), st.same _ (by decide) (by decide)]; exact s.size
  · rcases d57 with e | e <;> rw [e]
    · exact ok
    · decide
  · refine falls_loose fb (fun e he => ?_) (keep (by decide) (by decide) (by decide))
    have : d e.1 = c e.1 := same _ (by revert e; decide)
    rw [this]; exact bc'.1.air e he
  · unfold pace
    rw [n1, allowL_eq]
    have q := UInt32.le_iff_toNat_le.1 q
    have s5 := UInt32.le_iff_toNat_le.1 s5
    unfold allow at q
    have f40 : (forward (speed a)).toNat ≤ 40 := (rate (readX (raw (source a))) ok).1
    split at q <;> rename_i f
    · rw [ite_eq_left f]
      rw [UInt32.toNat_add, UInt32.toNat_mul] at q
      simp at q s5
      omega
    · rw [ite_eq_right f]
      rw [UInt32.toNat_add] at q
      simp at q s5
      omega
  · have e1 : readX d = { readX b with v := d 0x57 } := by
      simp only [readX, keep (i := 0x705) (by decide) (by decide) (by decide), keep (i := 0x33) (by decide) (by decide) (by decide),
        keep (i := 0x45) (by decide) (by decide) (by decide), keep (i := 0x700) (by decide) (by decide) (by decide),
        keep (i := 0x703) (by decide) (by decide) (by decide)]
    rw [e1, xb, x_move]; rfl

/-- A full stop after a stop. -/
theorem stopped_with (y : X) (w v : UInt8) : { stopped y w with v } = stopped y v := rfl

section
variable {fin : UInt8} {col : Nat}

set_option maxHeartbeats 1000000 in
/-- **One whole frame of the launch** (`walk_frame` with `Launch` in place of `Way`): Mario stays steerable, he stays in
the launch check's layers, and the level loader gets at most 3 pixels on. -/
theorem launch_frame {base i b : Nat} {r r' : Ram} (h8 : r 0x0E = 8) (s : Steer r)
    (w : Launch base i (pace r) (readX r) (airLeft r)) (hi : i < Smb.Exec.Launch.frames)
    (world : (hc r).L < 0xFF00) (p : Behind fin b r) (hb : b + 3 < 16 * col)
    (t : Trail beforeMove (walkEffs fin col) r r') (o : OpenFrame fin col r r') :
    Steer r' ∧ Launch base (i + 1) (pace r') (readX r') (airLeft r') ∧ Behind fin (b + 3) r' := by
  have before {x : Ram} (h : beforeMove.Still r x) : Coast r x ∧ x 0x57 = r 0x57 ∧ x 0x0E = r 0x0E ∧ x 0x1D = r 0x1D ∧
      ∀ i ∈ loading.held, x i = r i :=
    ⟨⟨fun i hi => h.1 i (by revert i; decide), .inl (h.1 _ (by decide)), fun c hc => .inl (h.1 _ (by
      have : ∀ c ∈ colliding.loose.map (·.1), c ∈ beforeMove.held := by decide
      exact this _ (List.mem_map.2 ⟨c, hc, rfl⟩)))⟩, h.1 _ (by decide), h.1 _ (by decide), h.1 _ (by decide),
      fun i hi => h.1 i (by revert i; decide)⟩
  rcases t with t | ⟨a, b1, h1, h2, h3⟩
  · -- his routine did not run
    obtain ⟨c, e57, _, _, l⟩ := before (x := r') t
    refine ⟨c.steer s, ?_, (p.congr l).mono (by omega)⟩
    have ex : readX r' = readX r := by rw [c.speeds, e57]; rfl
    have ep : pace r' = pace r := by unfold pace; rw [c.screen.1]
    rw [ex, ep]
    exact w.move hi (idle_succ (o.idle t)) w.1 (by omega) (by omega)
  · obtain ⟨c, _, e8, e1D, l⟩ := before h1
    have sa := c.steer s
    have wa : (hc a).L < 0xFF00 := by
      have : (hc a).L = (hc r).L := by simp only [hc, HC.L, c.own 0x71A (by decide), c.own 0x71C (by decide)]
      rw [this]; exact world
    have xa : readX a = readX r := by rw [c.speeds, (before h1).2.1]; rfl
    have pa : pace a = pace r := by unfold pace; rw [c.screen.1]
    have pb := (p.congr l).stepped sa h2
    -- the routine as the model has it
    have a8 : a 0x0E = 8 := e8.trans h8
    obtain ⟨c490, c74E, c0E, c783, c0A, c0C, cg, cair⟩ := source_cells a a8
    have step := Smb.Bound.Opening33.read_raw (source a)
    rw [Stride.source_x] at step
    have hcoll := o.coll a b1 h1 h2 h3
    have harea := o.area a b1 h1 h2 h3
    have hair := o.air a b1 h1 h2 h3
    rw [c490, c74E, c0E, c783, a8, xa] at step
    -- the rest of the frame
    have fin_ {d : Ram} (z : Coast d r' ∧ ∀ b, b < 16 * col → Behind fin b d → Behind fin b r')
        (g : Steer d ∧ pace d ≤ pace a + allowL (speed a) ∧ readX d = stopped (readX (raw (source a))) (d 0x57) ∧
          (d 0x57 = speed a ∨ d 0x57 = 0)) (q : Behind fin (b + 3) d) :
        Steer r' ∧ Launch base (i + 1) (pace r') (readX r') (airLeft r') ∧ Behind fin (b + 3) r' := by
      obtain ⟨g1, g2, g3, g4⟩ := g
      refine ⟨z.1.steer g1, ?_, z.2 _ hb q⟩
      let y := readX (raw (source a))
      have sy : speed a = y.v := rfl
      have ok : speedOk y.v = true := speed_ok sa.speed
      have ex : readX r' = stopped y (r' 0x57) := by rw [z.1.speeds, g3]; rfl
      have ep : pace r' = pace d := by unfold pace; rw [z.1.screen.1]
      have hw : r' 0x57 = y.v ∨ r' 0x57 = 0 := by
        rcases z.1.speed with e | e
        · rw [e, ← sy]; exact g4
        · exact .inr e
      have dir := (Smb.Bound.Opening33.stopped_ok y (r' 0x57) hw).1
      have hs := routine_succ (x := readX r) hcoll harea (fun h0 => ⟨(cg h0).2, c0A⟩) (fun _ => c0C)
        (fun h => cair (by rw [e1D]; exact airLeft_ne h)) hair step hw
      have g2 : pace d ≤ pace r + allowL y.v := by rw [← pa]; exact g2
      have := allowL_le ok
      rw [ex, ep]
      exact w.move hi hs dir g2 (by omega)
    rcases h3 with t | ⟨x, y, k1, k2, k3⟩
    · exact fin_ (tail_mark (.inl rfl) t) (launch_moved a8 sa wa h2 (Follow.Still.refl _ _) (.inl rfl)) pb
    · exact fin_ (tail_mark (.inl rfl) k3) (launch_moved a8 sa wa h2 k1 (.inr k2))
        ((pb.congr (mode_coast (.inl rfl) k1).2).pushed k2)

#print axioms launch_frame
end

/-! ## Where the launch begins -/

/-- **The launch's first frame**: Mario at rest on the ground, facing right (`$33 = 1`), moving direction 0 and `$705 = 0`
(fact S: `InitializeArea` clears `$45` and `$705`, `Entrance_GameTimerSetup` sets `$33`). -/
theorem launch_begin {base : Nat} {r : Ram} (still : r 0x57 = 0 ∧ r 0x700 = 0 ∧ r 0x703 = 0)
    (S : r 0x705 = 0 ∧ r 0x33 = 1 ∧ r 0x45 = 0) (ground : r 0x1D = 0) (hp : pace r ≤ base) :
    Launch base 0 (pace r) (readX r) (airLeft r) := by
  have a0 : airLeft r = 0 := by unfold airLeft; simp [ground]
  rw [a0]
  refine Launch.start ?_ hp
  simp [ofX, readX, Smb.Exec.Launch.start, still.1, still.2.1, still.2.2, S.1, S.2.1, S.2.2]

theorem Begins.launch {c : Plan.Core} (h : Begins c) (S : c.p.ram 0x705 = 0 ∧ c.p.ram 0x33 = 1 ∧ c.p.ram 0x45 = 0)
    (ground : c.p.ram 0x1D = 0) : Launch (40 * 256) 0 (pace c.p.ram) (readX c.p.ram) (airLeft c.p.ram) :=
  launch_begin h.still S ground h.place

/-! ## After the launch: the envelope at 640 a frame -/

theorem credit_le (x : X) (ok : speedOk x.v = true) : (credit x).toNat ≤ 10647 := by
  have h : credit x ≤ 10647 := by
    cases x; simp only [speedOk, credit, forward] at *; bv_decide
  exact UInt16.le_iff_toNat_le.1 h

theorem gain_28 : gain 28 12 = 9632 := by decide

/-- **The bridge.** At the end of the launch Mario is inside the envelope that is 28 frames old, has 12 frames of
acceleration behind it and is 417 ahead of him: from here on it grows by 640 a frame. -/
theorem launch_way {base : Nat} {r : Ram} (s : Steer r)
    (w : Launch base Smb.Exec.Launch.frames (pace r) (readX r) (airLeft r)) : Way base 417 28 12 r := by
  have d := w.done
  have c := credit_le (readX r) s.speed
  refine ⟨by decide, ?_, ?_, w.1, fun h => absurd h (by decide)⟩
  · rw [gain_28]; simp only [Smb.Exec.Launch.goal] at d; omega
  · simp only [Smb.Bound.Opening33.limit]; omega

theorem gain_336 : (List.range 337).all (fun q => (List.range 13).all fun m =>
    decide (m ≤ min (28 + q) 12 → gain (28 + q) m < 224673)) = true := by
  native_decide

/-- **At frame 367 he is not at pixel 916.** In the 336 frames after the launch, Mario in the envelope that starts at frame
31 has not got to pixel 916, where the recorded run goes down the pipe in frame 368. -/
theorem launch_place {q m : Nat} {r : Ram} (w : Way (40 * 256) 417 (28 + q) m r) (s : Steer r) (hq : q ≤ 336) :
    place r = 65535 ∨ place r < 916 := by
  have g := List.all_eq_true.1 (List.all_eq_true.1 gain_336 q (List.mem_range.2 (by omega))) m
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

#print axioms Begins.launch
#print axioms launch_way
#print axioms launch_place
end Smb.Level.Play
