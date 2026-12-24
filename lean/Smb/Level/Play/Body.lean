import Smb.Level.Play.Paced
import Smb.Level.Play.Launch
import Smb.Level.Play.Sized
import Smb.Level.Play.Stages

/-!
# Mario's numbers through the parts of a frame, in every kind of frame

`Drift`: nothing moves him, but for a full stop. `Truck`: where the level loader is and how far the screen has gone.
`body_moved` and `body_sized` are his routine (with a push out of a wall) as it runs in normal control or after an injury,
and while his size changes. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Sim Smb.Abs Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Bound.Opening33 (X readX stepX stopped forward raw source)
open Smb.Exec.Launch (allowL lrOf)
open Smb.Model.Play

/-! ## Nothing moves him -/

/-- Mario's cells and the screen's, without the flag of the change of size. -/
def mine : List UInt16 := [0x6D, 0x86, 0x400, 0x71B, 0x71D, 0x3A1, 0x33, 0x45, 0x700, 0x703, 0x705, 0x70A, 0x6FF, 0x71A, 0x71C]

/-- The values his vertical speed and state may be set to. -/
def airs : Cells := [(0x9F, .set [0, 1, 0xFC, 0xFE]), (0x433, .set [0]), (0x1D, .set [0, 1, 2])]

structure Drift (r r' : Ram) : Prop where
  own : ∀ a ∈ mine, r' a = r a
  speed : r' 0x57 = r 0x57 ∨ r' 0x57 = 0
  air : Loose airs r r'

theorem Drift.refl (r : Ram) : Drift r r := ⟨fun _ _ => rfl, .inl rfl, Loose.refl _ _⟩

theorem Drift.trans {a b c : Ram} (h : Drift a b) (h' : Drift b c) : Drift a c :=
  ⟨fun i hi => (h'.own i hi).trans (h.own i hi), by
    rcases h'.speed with e | e
    · rw [e]; exact h.speed
    · exact .inr e, h.air.trans h'.air⟩

theorem Drift.of_same {r r' : Ram} (h : ∀ a ∈ mine ++ [0x57, 0x9F, 0x433, 0x1D], r' a = r a) : Drift r r' := by
  refine ⟨fun i hi => h i (List.mem_append_left _ hi), .inl (h _ (by decide)), fun c hc => .inl (h _ ?_)⟩
  have : ∀ c ∈ airs.map (·.1), c ∈ mine ++ [0x57, 0x9F, 0x433, 0x1D] := by decide
  exact this _ (List.mem_map.2 ⟨c, hc, rfl⟩)

theorem falls_airs {r r' : Ram} (f : Falls r) (h : Loose airs r r') (g : r' 0x70A = r 0x70A) : Falls r' := by
  have l9 := h (0x9F, .set [0, 1, 0xFC, 0xFE]) (by simp [airs])
  have l4 := h (0x433, .set [0]) (by simp [airs])
  have l1 := h (0x1D, .set [0, 1, 2]) (by simp [airs])
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at l9 l4 l1
  have sp := f.speed
  refine ⟨?_, ?_⟩
  · rw [g]
    generalize r 0x9F = v at *
    generalize r 0x433 = w at *
    generalize r 0x70A = d at *
    generalize r' 0x9F = v' at *
    generalize r' 0x433 = w' at *
    simp only [vOk] at *
    bv_decide
  · rcases l1 with e | e
    · rw [e]; exact f.state
    · exact e

theorem Drift.screen {r r' : Ram} (h : Drift r r') :
    q32 (hc r') = q32 (hc r) ∧ Stride.edge (hc r') = Stride.edge (hc r) ∧ Stride.shown (hc r') = Stride.shown (hc r) := by
  have e {i} (hi : i ∈ mine) := h.own i hi
  refine ⟨?_, ?_, ?_⟩
  · exact q32_fields (e (i := 0x6D) (by decide)) (e (i := 0x86) (by decide)) (e (i := 0x400) (by decide)) (e (i := 0x71A) (by decide))
      (e (i := 0x71C) (by decide))
  · simp only [Stride.edge, HC.R, HC.L, Smb.Bound.SpeedLink.hc, e (i := 0x71A) (by decide), e (i := 0x71C) (by decide), e (i := 0x71B) (by decide),
      e (i := 0x71D) (by decide), e (i := 0x3A1) (by decide)]
  · exact shown_fields (e (i := 0x6D) (by decide)) (e (i := 0x86) (by decide)) (e (i := 0x71A) (by decide)) (e (i := 0x71C) (by decide))

theorem Drift.pace {r r' : Ram} (h : Drift r r') : pace r' = pace r := by unfold Stride.pace; rw [h.screen.1]

theorem Drift.speeds {r r' : Ram} (h : Drift r r') : readX r' = { readX r with v := r' 0x57 } := by
  have e {i} (hi : i ∈ mine) := h.own i hi
  simp only [Smb.Bound.Opening33.readX, e (i := 0x705) (by decide), e (i := 0x33) (by decide), e (i := 0x45) (by decide),
    e (i := 0x700) (by decide), e (i := 0x703) (by decide)]

/-- What his routine needs of him in every frame in which he is alive. -/
structure Hale (r : Ram) : Prop where
  firm : Firm r
  stale : stale r

theorem Drift.hale {r r' : Ram} (h : Drift r r') (s : Hale r) : Hale r' := by
  refine ⟨⟨h.screen.2.1.trans s.firm.edge, h.screen.2.2.trans s.firm.shown, ?_, falls_airs s.firm.falls h.air (h.own _ (by decide))⟩, ?_⟩
  · rcases h.speed with e | e <;> rw [e]
    · exact s.firm.speed
    · decide
  · have := s.stale
    unfold Play.stale at this ⊢
    rw [h.own 0x6FF (by decide)]; exact this

/-! ## The loader and the screen -/

/-- The loader is at most `b` in and within 384 of the screen, and the screen is between `s` and `l`. -/
structure Truck (w : Prop) (fin : UInt8) (b s l : Nat) (r : Ram) : Prop where
  load : w → Behind fin b r
  lead : w → Lead 384 r
  low : s ≤ Scroll.screen r
  high : Scroll.screen r ≤ l

section
variable {w : Prop} {fin : UInt8} {b s l : Nat} {r r' : Ram}

theorem Truck.congr (h : Truck w fin b s l r) (e : ∀ a ∈ loading.held, r' a = r a) : Truck w fin b s l r' :=
  ⟨fun i => (h.load i).congr e, fun i => (h.lead i).congr e, by rw [screen_congr e]; exact h.low, by rw [screen_congr e]; exact h.high⟩

theorem Truck.mono {b' s' l' : Nat} (h : Truck w fin b s l r) (h1 : b ≤ b') (h2 : s' ≤ s) (h3 : l ≤ l') : Truck w fin b' s' l' r :=
  ⟨fun i => (h.load i).mono h1, h.lead, Nat.le_trans h2 h.low, Nat.le_trans h.high h3⟩

theorem Truck.loaded {col : Nat} (h : Truck w fin b s l r) (hb : w → b < 16 * col) (t : Loaded fin col r r') : Truck w fin b s l r' := by
  have sc : Scroll.screen r' = Scroll.screen r := by
    rcases t with t | ⟨e1, e2, _⟩
    · exact screen_congr t
    · unfold Scroll.screen; rw [e1, e2]
  exact ⟨fun i => (h.load i).loaded (hb i) t, fun i => (h.lead i).loaded (h.load i).1 (Nat.lt_of_le_of_lt (h.load i).2 (hb i)) t, by rw [sc]; exact h.low, by rw [sc]; exact h.high⟩

theorem Truck.scrolled (h : Truck w fin b s l r) (t : Scroll.Scrolled r r') (hl : l + 3 < 65536) : Truck w fin (b + 3) s (l + 3) r' := by
  have hi := h.high
  have lo := h.low
  obtain ⟨u, hu, hs, _⟩ := id t
  have hu : u.toNat ≤ 3 := UInt8.le_iff_toNat_le.1 hu
  rw [Nat.mod_eq_of_lt (by omega)] at hs
  exact ⟨fun i => (h.load i).scrolled t, fun i => (h.lead i).scrolled t (by omega), by omega, by omega⟩

theorem screen_left (r : Ram) : Scroll.screen r = (hc r).L.toNat := by
  have e (a b : UInt8) : pos16 a b = a.toUInt16 * 256 + b.toUInt16 := by simp only [pos16]; bv_decide
  have := (r 0x71A).toNat_lt; have := (r 0x71C).toNat_lt
  simp only [Scroll.screen, hc, HC.L, e, UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt16.toNat_ofNat]
  omega

theorem Truck.world (h : Truck w fin b s l r) (hl : l < 0xFF00) : (hc r).L < 0xFF00 := by
  have := h.high
  rw [screen_left] at this
  exact UInt16.lt_iff_toNat_lt.2 (by simp only [UInt16.reduceToNat]; omega)

/-- The screen goes right by at most 3, and never left. -/
theorem screen_stepped' (g : Steer r) (st : Stepped r r') (hs : Scroll.screen r + 3 < 65536) :
    Scroll.screen r ≤ Scroll.screen r' ∧ Scroll.screen r' ≤ Scroll.screen r + 3 := by
  obtain ⟨u, hu, _, hsc⟩ := move_both st.dry.spring g.speed g.edge
  have ag := st.agree (steady st.dry g)
  have e : Scroll.screen r' = Scroll.screen (moveRam r) := by
    unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
  have hu : u.toNat ≤ 3 := UInt8.le_iff_toNat_le.1 hu
  rw [e, hsc, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Truck.stepped (h : Truck w fin b s l r) (g : Steer r) (st : Stepped r r') (hl : l + 3 < 65536) : Truck w fin (b + 3) s (l + 3) r' := by
  have hi := h.high
  have lo := h.low
  have sc := screen_stepped' g st (by omega)
  exact ⟨fun i => (h.load i).stepped g st, fun i => (h.lead i).stepped g st (by omega), by omega, by omega⟩

theorem Truck.sized (h : Truck w fin b s l r) (g : Hale r) (ag : AgreeM r' (sizeRam r))
    (same : ∀ i, i < 0x800 → inRanges moveRanges i = false → r' i = r i) (hl : l + 3 < 65536) : Truck w fin (b + 3) s (l + 3) r' := by
  have hi := h.high
  have lo := h.low
  have sc := screen_sized g.firm g.stale ag (by omega)
  exact ⟨fun i => (h.load i).sized g.firm g.stale ag same, fun i => (h.lead i).sized g.firm g.stale ag same (by omega), by omega, by omega⟩
end

/-! ## His routine -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- The amount he has moved is a step of at most 3 pixels either way. -/
theorem amount_c (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) :
    (scC (mvC a v) lock lr).xs ≤ 3 ∨ 0xFD ≤ (scC (mvC a v) lock lr).xs := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally]
  bv_decide

/-- `move_falls` for every frame but a dying one. -/
theorem move_falls' {r : Ram} (d : Dry r) (f : Falls r) (n : r 0x0E ≠ 0x0B) : Falls (relApply (scrollApply (ctrl2Apply (raw (source r))))) := by
  have g : Falls (raw (source r)) := raw_falls (pre_falls d f) (by rw [pre_same r _ (by decide)]; exact n)
  refine g.congr fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold scrollApply
  rcases hi with rfl | rfl | rfl | rfl <;>
    · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
      rfl

set_option maxHeartbeats 1000000 in
/-- **His routine, and a push out of a wall** (`launch_moved`, but for any frame except a dying one). -/
theorem body_moved {a b c d : Ram} (n : a 0x0E ≠ 0x0B) (s : Steer a) (world : (hc a).L < 0xFF00)
    (st : Stepped a b) (bc : colliding.Still b c) (b6 : c 0x6FF = b 0x6FF) (cd : d = c ∨ Push.Pushed c d) :
    Hale d ∧ pace d ≤ pace a + allowL (speed a) ∧ readX d = stopped (readX (raw (source a))) (d 0x57) ∧
      (d 0x57 = speed a ∨ d 0x57 = 0) := by
  have ag := st.agree (steady st.dry s)
  have g {i : UInt16} (hi : Mcell i = true) : b i = moveRam a i := ag i hi
  have hb : hc b = hc (moveRam a) := agree_hc ag
  have xb : readX b = readX (moveRam a) := by
    simp only [readX, g (i := 0x57) (by decide), g (i := 0x705) (by decide), g (i := 0x33) (by decide), g (i := 0x45) (by decide),
      g (i := 0x700) (by decide), g (i := 0x703) (by decide)]
  have fb : Falls b := (move_falls' st.dry s.falls n).congr fun i hi => by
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
  have am := amount_c (hc a) (speed a) lock lr ok s.edge
  rw [← hb] at am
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
  refine ⟨⟨⟨n2.trans s2, n3.trans (sh (ways.imp id fun h => h.imp id (·.1))), ?_, ?_⟩, ?_⟩, ?_, ?_, d57⟩
  · rcases d57 with e | e <;> rw [e]
    · exact ok
    · decide
  · refine falls_loose fb (fun e he => ?_) (keep (by decide) (by decide) (by decide))
    have : d e.1 = c e.1 := same _ (by revert e; decide)
    rw [this]; exact bc'.1.air e he
  · unfold stale
    rw [same _ (by decide), b6]; exact am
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

/-- **The same while his size changes.** -/
theorem body_sized {a b c d : Ram} (s : Hale a) (st : Sizing a b) (world : (hc a).L < 0xFF00) (bc : colliding.Still b c)
    (b6 : c 0x6FF = b 0x6FF) (cd : d = c ∨ Push.Pushed c d) : Hale d ∧ pace d ≤ pace a + 768 := by
  have ag := st.agree s.firm.falls.state
  obtain ⟨k1, _, _⟩ := sized_keeps s.firm s.stale world ag
  obtain ⟨h1, h2, _, _⟩ := sized s.firm s.stale st.dry world ag bc (cd.imp Eq.symm id)
  refine ⟨⟨h1, ?_⟩, h2⟩
  have e : d 0x6FF = a 0x6FF := by
    refine Eq.trans ?_ (b6.trans k1)
    rcases cd with rfl | p
    · rfl
    · exact p.1 _ (by decide)
  have := s.stale
  unfold stale at this ⊢
  rw [e]; exact this

/-! ## As his speed cells see it -/

/-- A frame in which his routine does not move him, for every speed that may still be set to 0. -/
theorem paced_rest {x : X} {p : Nat} {v : UInt8} (h : v = x.v ∨ v = 0) : Paced x p { x with v } p :=
  .inl ⟨.inl rfl, h, by omega⟩

/-- A frame in normal control, at the moment his routine and the push are done. -/
theorem paced_moved {a b c d : Ram} (e8 : a 0x0E = 8) (dry : a 0x74E ≠ 0) (s : Steer a) (world : (hc a).L < 0xFF00)
    (st : Stepped a b) (bc : colliding.Still b c) (b6 : c 0x6FF = b 0x6FF) (cd : d = c ∨ Push.Pushed c d) {v : UInt8}
    (hv : v = d 0x57 ∨ v = 0) : Paced (readX a) (pace a) { readX d with v } (pace d) := by
  obtain ⟨_, g2, g3, g4⟩ := body_moved (by rw [e8]; decide) s world st bc b6 cd
  obtain ⟨c490, c74E, c0E, c783, c0A, c0C, cg, _⟩ := source_cells a e8
  have step := Smb.Bound.Opening33.read_raw (source a)
  rw [Stride.source_x, c0E, e8] at step
  have ok : speedOk (readX (raw (source a))).v = true := speed_ok s.speed
  refine .inr ⟨_, _, _, _, _, _, _, _, by rw [c74E]; exact dry, fun h0 => ⟨(cg h0).2, c0A⟩, fun _ => c0C, step, ok, ?_, ?_, g2⟩
  · rcases hv with rfl | rfl
    · exact g4
    · exact .inr rfl
  · rw [g3]; rfl

/-- Where `pace` puts him. -/
theorem place_of_pace {r : Ram} (s : shown (hc r) = true) (world : (hc r).L < 0xFF00) {n : Nat} (h : pace r < 256 * n) (hn : n ≤ 65536) :
    place r = 65535 ∨ place r < n := by
  rcases shown_le (hc r) s world with e | e
  · left; unfold place; rw [e]; rfl
  · right
    have e := UInt32.le_iff_toNat_le.1 e
    rw [UInt32.toNat_mul] at e
    have l := (hc r).P.toNat_lt
    simp at e
    unfold pace at h
    unfold place
    omega

#print axioms body_moved
#print axioms body_sized
#print axioms paced_moved
end Smb.Level.Play
