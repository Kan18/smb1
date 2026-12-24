import Smb.Level.Surface.LintelA
import Smb.Level.Surface.LintelB
import Smb.Level.Surface.LintelC
import Smb.Level.Surface.EdgeArc
import Smb.Level.Surface.OpenHills

/-!
# On his way up over the last stairs nothing gives him a speed upwards

`Unlifted q r'`: `q` behind his movement, `r'` at the end of the frame. If he rises there, he has just stomped an enemy, or his height and his gravities are as his
movement left them, and he is not faster upwards.

* `lands_only`: on any map, only a landing changes `$CE` or `$433`, and then `$9F` is 0.
* `calm_by`: so on any map, from the collision to the end of the frame, he rises as before, or a brick has given him `$9F` = `$FE`. That is slower, unless `$9F` was `$FF`.
* `lintel_run`: over the last stairs there is no brick: from pixel 3000 to 3039, `$CE` from `$30` to `$AF`.
* `Opened.lintel`: the map has it. This is always so, whatever the loader has drawn.
-/

/-! ## The numbers of 1-1 -/

/-- Pixels 3000 and 3040. -/
local notation "from_" => 768000
local notation "stairs" => 778240

namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- As they were, or he has landed. -/
def Shifts (r x : Ram) : Prop := (x 0xCE = r 0xCE ∧ x 0x433 = r 0x433) ∨ x 0x9F = 0
theorem Shifts.kept {r x y : Ram} (h : Shifts r x) (e : ∀ i ∈ ([0xCE, 0x9F, 0x433] : List UInt16), y i = x i) : Shifts r y := by
  unfold Shifts; rw [e 0xCE (by decide), e 0x9F (by decide), e 0x433 (by decide)]; exact h

theorem collides_shifts {r r' : Ram} (t : Trip false true flying (effs2 Falling.collides) r r') : Shifts r r' ∨ r' 0x0E = 4 := by
  have still {a b : Ram} (s : flying.Still a b) (h : Shifts r a) : Shifts r b := h.kept (still_cells s (by native_decide))
  have go {j : Station late} {js : List (Station late)} {x : Ram} (hj : j.2.2 = flying) (o : j.1 = .opt) (ef : ∀ a b, j.2.1.eff a b → Shifts r a → Shifts r b)
      (next : ∀ {x}, Trip false true flying (effs2 js) x r' → Shifts r x → Shifts r r' ∨ r' 0x0E = 4)
      (t : Trip false true flying (effs2 (j :: js)) x r') (h : Shifts r x) : Shifts r r' ∨ r' 0x0E = 4 := by
    rcases t with ⟨_, t⟩ | ⟨e, _⟩ | ⟨a, b, s, e, t⟩
    · exact next t h
    · rw [o] at e; cases e
    · have t : Trip false true j.2.2 (effs2 js) b r' := t
      rw [hj] at t
      exact next t (ef a b e (still s h))
  have mark {a b : Ram} (e' : b = a) (h : Shifts r a) : Shifts r b := e' ▸ h
  -- his head only meets something on his way up, so he has not landed before
  have up {w : List (UInt16 × UInt16)} {v : UInt8} (hw : ([0xCE, 0x433] : List UInt16).all (fun a => !inRanges w a) = true) {a b : Ram} (d : Did (upFam w v) a b)
      (h : Shifts r a) : Shifts r b := by
    obtain ⟨F, hF, q, hq, pre, _, same⟩ := d
    obtain rfl := List.mem_singleton.1 hF
    obtain rfl := List.mem_singleton.1 hq
    have u : 0x80 ≤ a 0x9F := by simpa using mem_bytes.1 (pre (0x9F, bytes (0x80 ≤ ·)) (List.mem_singleton.2 rfl))
    have e : ∀ i ∈ ([0xCE, 0x433] : List UInt16), b i = a i := fun i hi => same i (by revert i; decide) (by simpa using List.all_eq_true.1 hw i hi)
    rcases h with h | h
    · exact .inl ⟨(e _ (by simp)).trans h.1, (e _ (by simp)).trans h.2⟩
    · rw [h] at u; exact absurd u (by decide)
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t (.inl ⟨rfl, rfl⟩)
  refine go rfl rfl (fun a b e h => up (w := one9F) (v := 1) (by decide) e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => up (w := blockW) (v := 0) (by decide) e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => up (w := one9F) (v := 0xFE) (by decide) e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => ?_) (fun t h => ?_) t h
  · obtain ⟨F, hF, _, _, _, _, same⟩ : Did latePower a b := e
    obtain rfl := List.mem_singleton.1 hF
    exact h.kept fun i hi => same i (by revert i; decide) (by revert i; decide)
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => ?_) (fun t h => ?_) t h
  · obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, _⟩ : Did landFam a b := e
    obtain rfl := List.mem_singleton.1 hF
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hl
    exact .inr (by simpa [VS.mem] using post (0x9F, .set [0]) (by simp))
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.kept fun i hi => (show Push.Pushed a b from e).1 i (by revert i; decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
  · exact .inl (still t.2 h)
  · right
    obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam a b := e
    obtain rfl := List.mem_singleton.1 hF
    obtain rfl := List.mem_singleton.1 hq
    obtain rfl := List.mem_singleton.1 hl
    rw [t.2.1 0x0E List.mem_cons_self]
    simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)

/-- **On any map only a landing changes `$CE` or `$433`.** -/
theorem lands_only {q e : Ram} (C : Collided q e) (e8 : e 0x0E = 8) : Shifts q e := by
  obtain ⟨d, t, s⟩ := C
  rcases collides_shifts t with w | w
  · exact w.kept (still_cells s (by native_decide))
  · rcases Steer.glide_mode s with g | g
    · rw [e8, w] at g; cases g
    · rw [e8] at g; cases g
end Smb.Level.Surface.Falling

namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Steer Smb.Level.Fall Smb.Level.Surface.Soon Smb.Level.Surface.Skies
open Smb.Level.Surface.Falling (Collided Downed)
set_option maxRecDepth 12000

variable {n : Nat} {r s q e r' : Ram} {c d : Plan.Core}

/-- His height, the fraction of his speed, and his gravities. -/
def lofts : List UInt16 := [0xB5, 0xCE, 0x416, 0x433, 0x709, 0x70A]
/-- **If he rises behind the frame**, he has just stomped an enemy, or his movement left him so, but perhaps faster. -/
def Unlifted (q r' : Ram) : Prop := 0x80 ≤ r' 0x9F → r' 0x9F = 0xFC ∨ 0x80 ≤ q 0x9F ∧ q 0x9F ≤ r' 0x9F ∧ ∀ i ∈ lofts, r' i = q i
/-- Or a brick has set `$9F` to `$FE`. -/
def Calmed (q r' : Ram) : Prop := 0x80 ≤ r' 0x9F → r' 0x9F = 0xFC ∨ 0x80 ≤ q 0x9F ∧ (r' 0x9F = q 0x9F ∨ r' 0x9F = 0xFE) ∧ ∀ i ∈ lofts, r' i = q i

private theorem two_kept : ∀ a ∈ wholeOf 0 ++ wholeOf 1, a ∈ allKept.held := fun _ ha => List.mem_append_left _ ha

/-- **On any map**, from the collision to the end of the frame. -/
theorem calm_by (hn : n ≤ 5000) (x : Strides r s c) (w : Rested r) (H : Herd n n r) : Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 → Calmed c.p.ram c'.p.ram) := by
  refine (Falling.collide_run Falling.run_checked x.here (behind_of x.stack x.steer)).bind fun d ⟨h, b, sv, C⟩ => ?_
  have Hd := C.herd (H.same x.held)
  have gone {u : UInt8} (hu : u = 3 ∨ u = 4 ∨ u = 6) (e : d.p.ram 0x0E = u) : Thru late.spec V d fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 → Calmed c.p.ram c'.p.ram) := by
    refine (else_half hn hu h b Hd e).mono fun _ R => ⟨R.here.pc, fun k => ?_⟩
    obtain ⟨_, o | ⟨o | ⟨_, o⟩, _⟩⟩ := R.rel
    · exact absurd k o.1.ne
    · rw [k] at o; subst o; exact absurd hu (by decide)
    · rw [k] at o; exact absurd o (by decide)
  rcases Collided.mode C x.eight.1 with e | e | e | e
  · have two := Collided.two C e
    have fast := Collided.fast C e
    have B := collided_bends C e
    have D := Falling.Collided.drops C e
    have L := Falling.lands_only C e
    have E := Falling.Collided.eases C e
    have k0 : Calmed c.p.ram d.p.ram := fun u => by
      have q9 : 0x80 ≤ c.p.ram 0x9F := UInt8.not_lt.1 fun k => u8_absurd (D.down k) u
      obtain ⟨l1, l2⟩ := L.resolve_right fun k => by rw [k] at u; exact absurd u (by decide)
      have v : d.p.ram 0x9F = c.p.ram 0x9F ∨ d.p.ram 0x9F = 0xFE := by
        rcases E with k | k | k | k
        · exact .inl (k _ (by decide))
        · rw [k] at u; exact absurd u (by decide)
        · rw [k] at u; exact absurd u (by decide)
        · exact .inr k
      refine .inr ⟨q9, v, fun i hi => ?_⟩
      simp only [lofts, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact B.kept.1
      · exact l1
      · exact B.kept.2.1
      · exact l2
      · exact B.kept.2.2.1
      · exact B.kept.2.2.2
    refine (half_wide hn hn h b Hd e ((two _ (by simp)).trans x.eight.2) ((fast _ (by decide)).trans x.free)
      (armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g))).mono fun c' R => ⟨R.here.pc, fun k => ?_⟩
    rcases R.rel.2.2 with o | ⟨_, o | a | T | ⟨T, _⟩, _⟩
    · exact absurd k o.ne
    · exact absurd k o.ne
    · intro u
      rw [a 0x9F (by decide)] at u ⊢
      exact (k0 u).imp id fun ⟨q9, v, l⟩ => ⟨q9, v, fun i hi => (a i (by revert i; decide)).trans (l i hi)⟩
    · exact fun _ => .inl T.up
    · exact fun _ => .inl T.up
  · exact gone (.inl rfl) e
  · exact gone (.inr (.inr rfl)) e
  · exact gone (.inr (.inl rfl)) e

/-! ## Over the last stairs -/

/-- No brick there. -/
def Lintel (r : Ram) : Prop := ∀ d ∈ lintelMap, r d.1 ∈ d.2

/-- Where the table holds. -/
structure Under (q : Ram) : Prop where
  one : q 0xB5 = 1
  lo : from_ ≤ placeR q
  hi : placeR q < stairs
  y1 : 0x30 ≤ q 0xCE
  y2 : q 0xCE < 0xB0

private theorem span_mem {a n : Nat} {u : UInt8} (h1 : a ≤ u.toNat) (h2 : u.toNat < a + n) : (Steer.span a n).mem u = true := by
  simp only [Steer.span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩
private theorem band_in {u : UInt8} (a : 0x30 ≤ u) (b : u < 0xB0) : ∃ y ∈ lintelBands, y.mem u = true := by
  have : ∀ n < 0xB0, 0x30 ≤ n → ∃ y ∈ lintelBands, y.mem n.toUInt8 = true := by native_decide
  have := this u.toNat (UInt8.lt_iff_toNat_lt.1 b) (UInt8.le_iff_toNat_le.1 a)
  rwa [show u.toNat.toUInt8 = u from UInt8.ofNat_toNat] at this
private theorem slower {u : UInt8} (h : u ≠ 0xFF) : u ≤ 0xFE := by bv_decide

theorem lintel_pre {q : Ram} (m : late.Mem q) (L : Lintel q) (P : Under q) (e8 : q 0x0E = 8) (st : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2) (up : q 0x9F = 0xFF) (dry : q 0x704 = 0) :
    ∃ x, lintelOk x = true ∧ ∃ y ∈ lintelBands, Has (lintelPre x y) q := by
  obtain ⟨y, hy, my⟩ := band_in P.y1 P.y2
  have g4 : (VS.set [0, 4]).mem (q 0x714) = true := VS.sub_sound (by native_decide : (gAt late.G 0x714).sub (.set [0, 4]) = true) (m.glob 0x714)
  have g1 : (VS.set [0, 1]).mem (q 0x754) = true := VS.sub_sound (by native_decide : (gAt late.G 0x754).sub (.set [0, 1]) = true) (m.glob 0x754)
  have pl : placeR q = (((q 0x6D).toNat * 65536 + (q 0x86).toNat * 256 + (q 0x400).toNat : Nat) : Int) := rfl
  have f4 := (q 0x400).toNat_lt
  have f8 := (q 0x86).toNat_lt
  have lo := P.lo
  have hi := P.hi
  have pg : q 0x6D = 0x0B := UInt8.toNat_inj.1 (by show _ = 11; omega)
  have pn : (q 0x6D).toNat = 11 := by rw [pg]; rfl
  have xs : ∃ x, lintelOk x = true ∧ x.mem (q 0x86) = true := by
    by_cases a : (q 0x86).toNat < 0xC0
    · exact ⟨_, lintel_a, span_mem (by omega) (by omega)⟩
    by_cases b : (q 0x86).toNat < 0xD0
    · exact ⟨_, lintel_b, span_mem (by omega) (by omega)⟩
    · exact ⟨_, lintel_c, span_mem (by omega) (by omega)⟩
  obtain ⟨x, ok, mx⟩ := xs
  refine ⟨x, ok, y, hy, Has.sort (Has.app (Has.app (fun d hd => ?_) fun d hd => ?_) fun d hd => ?_)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, pg]
    · exact mx
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    simpa [VS.mem] using L a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, e8]
    · simp [VS.mem, P.one]
    · simpa [VS.mem] using st
    · exact my
    · simp [VS.mem, up]
    · simp [VS.mem, dry]
    · exact g1
    · exact g4

private def carried : List UInt16 := allKept.held ++ [0x0E, 0x70B, 0x747, 0x791]
private theorem carried_out : (carried.all fun a => decide (a < 0x800) && !inRanges lintelW a) = true := by native_decide
private theorem stack_out : ∀ d ∈ (0x0E, VS.set [4, 8]) :: (0xB5, VS.set [1]) :: stackC, d.1 < 0x800 ∧ inRanges lintelW d.1 = false := by decide
private theorem all_carried : ∀ a ∈ (0x9F : UInt16) :: carried, a ∈ all := by
  have : ((0x9F : UInt16) :: carried).all (fun a => all.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

section
attribute [local irreducible] late lintelPre
/-- **Over the last stairs**: `$9F` = `$FF` is still so at the end of the frame, or he does not rise, or he has stomped an enemy. -/
theorem lintel_by (hn : n ≤ 5000) (x : Strides r s c) (m : late.Mem r) (w : Rested r) (H : Herd n n r) (L : Lintel c.p.ram) (P : Under c.p.ram) (up : c.p.ram 0x9F = 0xFF) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 → 0x80 ≤ c'.p.ram 0x9F → c'.p.ram 0x9F = 0xFC ∨ c'.p.ram 0x9F = 0xFF) := by
  have dry : c.p.ram 0x704 = 0 := (x.moved.same _ (by decide) (by decide)).trans (x.steered.same.dry (mem_dry m).1).swim
  obtain ⟨X, ok, y, hy, pre⟩ := lintel_pre x.here.mem L P x.eight.1 x.falls.state up dry
  refine ((Area.casesAt ok (List.mem_map.2 ⟨y, hy, rfl⟩) x.here.here x.here.flags pre x.here.mem).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).bind ?_
  rintro c3 ⟨a, post⟩
  have v3 : c3.p.ram 0x9F = 0xFF ∨ c3.p.ram 0x9F = 0 ∨ c3.p.ram 0x9F = 1 := by simpa [VS.mem] using post (0x9F, .set [0xFF, 0, 1]) (List.mem_singleton.2 rfl)
  have bk : Has Steer.backC c3.p.ram := fun d hd => by
    have b0 : Has Steer.backC c.p.ram := fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · simp [VS.mem, x.eight.1]
      rcases List.mem_cons.1 hd with rfl | hd
      · simp [VS.mem, P.one]
      · exact x.stack d hd
    rw [a.same _ (stack_out d hd).1 (stack_out d hd).2]; exact b0 d hd
  refine (from_collision_time ⟨a.here, a.flags, a.mem, rfl⟩ bk).bind fun c4 ⟨h4, b, a4, _⟩ => ?_
  have o := clear_of a.same carried_out
  have e (i : UInt16) (hi : i ∈ carried) : c4.p.ram i = c.p.ram i := (a4 i (all_carried i (List.mem_cons_of_mem _ hi))).trans (o i hi)
  have ek (i : UInt16) (hi : i ∈ allKept.held) : c4.p.ram i = r i := (e i (by simp [carried, hi])).trans (x.held i hi)
  refine (half_wide hn hn h4 b (H.same ek) ((e _ (by simp [carried])).trans x.eight.1) ((e _ (by simp [carried])).trans x.eight.2) ((e _ (by simp [carried])).trans x.free)
    (armed_of w ((e _ (by simp [carried])).trans x.stomp) fun k hk g => Falling.Untouched.downed hk (fun a ha => ek a (two_kept a ha)) g)).mono fun c' R => ⟨R.here.pc, fun k u => ?_⟩
  rcases R.rel.2.2 with o | ⟨_, o | t | T | ⟨T, _⟩, _⟩
  · exact absurd k o.ne
  · exact absurd k o.ne
  · have v : c'.p.ram 0x9F = c3.p.ram 0x9F := (t _ (by decide)).trans (a4 _ (all_carried _ List.mem_cons_self))
    rw [v] at u ⊢
    rcases v3 with v3 | v3 | v3
    · exact .inr v3
    · rw [v3] at u; exact absurd u (by decide)
    · rw [v3] at u; exact absurd u (by decide)
  · exact .inl T.up
  · exact .inl T.up
end

/-- **Nothing gives him a speed upwards there.** -/
theorem lintel_run (hn : n ≤ 5000) (x : Strides r s c) (m : late.Mem r) (w : Rested r) (H : Herd n n r) (L : Lintel c.p.ram) (P : Under c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 → Unlifted c.p.ram c'.p.ram) := by
  by_cases up : c.p.ram 0x9F = 0xFF
  · refine ((calm_by hn x w H).both (lintel_by hn x m w H L P up) (List.mem_singleton.2 rfl) (fun _ R => R.1) (fun _ R => R.1)).mono ?_
    rintro c' ⟨⟨p, A⟩, _, B⟩
    refine ⟨p, fun k u => ?_⟩
    rcases B k u with b | b
    · exact .inl b
    · exact (A k u).imp id fun ⟨q9, _, l⟩ => ⟨q9, by rw [b, up]; exact UInt8.le_refl _, l⟩
  · refine (calm_by hn x w H).mono fun c' ⟨p, A⟩ => ⟨p, fun k u => (A k u).imp id fun ⟨q9, v, l⟩ => ⟨q9, ?_, l⟩⟩
    rcases v with v | v <;> rw [v]
    · exact UInt8.le_refl _
    · exact slower up

/-! ## The map -/

theorem lintel_places : (lintelMap.all fun d => Map.tells Open.soonSheet.extra (d.1, .set d.2) && Map.tells Open.lastSheet.extra (d.1, .set d.2)) = true := by native_decide

/-- **From what is carried**, at any time. -/
theorem _root_.Smb.Level.Surface.Opened.lintel (h : Opened r) : Lintel r := fun a ha => by
  have t := List.all_eq_true.1 lintel_places a ha
  rw [Bool.and_eq_true] at t
  have : (VS.set a.2).mem (r a.1) = true := h.elim (fun h => Map.tells_mem t.1 h.1) fun h => Map.tells_mem t.2 h.1
  simpa [VS.mem] using this

#print axioms lintel_run
#print axioms Opened.lintel
end Smb.Level.Surface.Arcs
