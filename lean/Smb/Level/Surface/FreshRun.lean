import Smb.Level.Surface.FreshOpenA
import Smb.Level.Surface.FreshOpenB
import Smb.Level.Surface.FreshOpenC
import Smb.Level.Surface.EdgeArc

/-!
# From the collision to the end of the frame, where there is nothing but the floor and the pole's block

`Sparse q`: nothing to land on (`Free`), or he is between the stairs and the pole's columns above the floor, or by the pole. `Rests q r'`: behind the frame he is in the air at the same height and
not faster upwards, but for a stomp; or he stands on the floor, or on the block, and then he came from the first 5 pixels of its row. `rests`: that is so for every size, anywhere on the screen.
-/

/-! ## The numbers of 1-1 -/

/-- Pixel 3040: the end of the stairs. -/
local notation "stairs" => 778240
/-- Pixel 3072: the first of the column 192. -/
local notation "middle" => 786432
/-- Pixel 3136: the first column of the map by the pole. -/
local notation "columns" => 802816
/-- Pixel 3156: the top of the pole's block carries him from here on. -/
local notation "block" => 807936

namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Steer Smb.Level.Fall Smb.Level.Surface.Soon Smb.Level.Surface.Skies
open Smb.Level.Surface.Falling (Collided Downed)
set_option maxRecDepth 12000

variable {n : Nat} {r s q e r' : Ram} {c d : Plan.Core}

/-! ## The band between `ArcHills` and `OpenAir` -/

/-- Rows 6 to 10 are empty around him. -/
structure Gap (q : Ram) : Prop where
  left : placeR q < middle → ∀ a ∈ gapLeft, q a = 0
  right : middle ≤ placeR q → ∀ a ∈ gapRight, q a = 0

private theorem span_mem {a n : Nat} {u : UInt8} (h1 : a ≤ u.toNat) (h2 : u.toNat < a + n) : (Steer.span a n).mem u = true := by
  simp only [Steer.span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩

private theorem gap_band {u : UInt8} (a : 0x80 ≤ u) (b : u < 0x97) : ∃ y ∈ gapBands, y.mem u = true := by
  have : ∀ n < 0x97, 0x80 ≤ n → ∃ y ∈ gapBands, y.mem n.toUInt8 = true := by native_decide
  have := this u.toNat (UInt8.lt_iff_toNat_lt.1 b) (UInt8.le_iff_toNat_le.1 a)
  rwa [show u.toNat.toUInt8 = u from UInt8.ofNat_toNat] at this

theorem gap_pre {q : Ram} (m : late.Mem q) (O : Gap q) (lo : stairs ≤ placeR q) (hi : placeR q < columns) (e8 : q 0x0E = 8) (one : q 0xB5 = 1)
    (st : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2) (a : 0x80 ≤ q 0xCE) (b : q 0xCE < 0x97) (dry : q 0x704 = 0) :
    ∃ p, gapOk p gapBands = true ∧ ∃ y ∈ gapBands, Has (openPre p y) q := by
  obtain ⟨y, hy, my⟩ := gap_band a b
  have g4 : (VS.set [0, 4]).mem (q 0x714) = true := VS.sub_sound (by native_decide : (gAt late.G 0x714).sub (.set [0, 4]) = true) (m.glob 0x714)
  have g1 : (VS.set [0, 1]).mem (q 0x754) = true := VS.sub_sound (by native_decide : (gAt late.G 0x754).sub (.set [0, 1]) = true) (m.glob 0x754)
  have rest : Has [(0x0E, .set [8]), (0xB5, .set [1]), (0x1D, .set [0, 1, 2]), (0xCE, y), (0x704, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])] q := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, e8]
    · simp [VS.mem, one]
    · simpa [VS.mem] using st
    · exact my
    · simp [VS.mem, dry]
    · exact g1
    · exact g4
  have f4 := (q 0x400).toNat_lt
  have f8 := (q 0x86).toNat_lt
  have map {l : List UInt16} (h : ∀ a ∈ l, q a = 0) : Has (l.map (·, .set [0])) q := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    simp [VS.mem, h a ha]
  have at_ {p : UInt8} {X : VS} (hp : q 0x6D = p) (hx : X.mem (q 0x86) = true) : Has [(0x6D, .set [p]), (0x86, X)] q := fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, hp]
    · exact hx
  have pl : placeR q = (((q 0x6D).toNat * 65536 + (q 0x86).toNat * 256 + (q 0x400).toNat : Nat) : Int) := rfl
  by_cases k : placeR q < middle
  · have l := map (O.left k)
    have pg : q 0x6D = 0x0B := UInt8.toNat_inj.1 (by show _ = 11; omega)
    have pn : (q 0x6D).toNat = 11 := by rw [pg]; rfl
    by_cases z : (q 0x86).toNat < 0xF3
    · exact ⟨_, gap_left, y, hy, Has.sort (Has.app (Has.app (at_ pg (span_mem (by omega) (by omega))) l) rest)⟩
    · exact ⟨_, List.all_eq_true.1 gap_edge (Steer.span (0xF3 + ((q 0x86).toNat - 0xF3)) 1) (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩),
        y, hy, Has.sort (Has.app (Has.app (at_ pg (span_mem (by omega) (by omega))) l) rest)⟩
  have pg : q 0x6D = 0x0C := UInt8.toNat_inj.1 (by show _ = 12; omega)
  have pn : (q 0x6D).toNat = 12 := by rw [pg]; rfl
  exact ⟨_, gap_right, y, hy, Has.sort (Has.app (Has.app (at_ pg (span_mem (by omega) (by omega))) (map (O.right (by omega)))) rest)⟩

private theorem stack_out : ∀ d ∈ (0x0E, VS.set [4, 8]) :: (0xB5, VS.set [1]) :: stackC, d.1 < 0x800 ∧ inRanges openW d.1 = false := by decide

section
attribute [local irreducible] late openPre
/-- **The collision in the band**: he is in the air, and everything else is as it was. -/
theorem gap_run {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (O : Gap c.p.ram) (lo : stairs ≤ placeR c.p.ram) (hi : placeR c.p.ram < columns)
    (e8 : c.p.ram 0x0E = 8) (one : c.p.ram 0xB5 = 1) (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (a : 0x80 ≤ c.p.ram 0xCE) (b : c.p.ram 0xCE < 0x97)
    (dry : c.p.ram 0x704 = 0) :
    Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has Steer.backC c'.p.ram ∧ (c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧
      ∀ a, a < 0x800 → inRanges openW a = false → c'.p.ram a = c.p.ram a := by
  obtain ⟨p, ok, y, hy, pre⟩ := gap_pre h.mem O lo hi e8 one st a b dry
  refine ((Area.casesAt ok (List.mem_map.2 ⟨y, hy, rfl⟩) h.here h.flags pre h.mem).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨a, post⟩
  have w : Has Steer.backC c.p.ram := fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, e8]
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, one]
    · exact k d hd
  exact ⟨⟨a.here, a.flags, a.mem, rfl⟩, w.same fun d hd => a.same _ (stack_out d hd).1 (stack_out d hd).2,
    by simpa [VS.mem] using post (0x1D, .set [1, 2]) (List.mem_singleton.2 rfl), a.same⟩
end

/-! ## To the end of the frame -/

/-- **Behind the frame.** -/
structure Rests (q r' : Ram) : Prop where
  air : r' 0x1D ≠ 0 → (∀ i ∈ ([0xB5, 0xCE, 0x416] : List UInt16), r' i = q i) ∧ (fast q ≤ fast r' ∨ r' 0x9F = 0xFC)
  stand : r' 0x1D = 0 → r' 0xB5 = 1 ∧ (0xB0 ≤ r' 0xCE ∨ block ≤ placeR r' ∧ q 0xB5 = 1 ∧ q 0xCE < 0xA5)

/-- There is nothing but the floor, the pole and its block. -/
def Sparse (q : Ram) : Prop := Free q ∨ (q 0xB5 = 1 ∧ (stairs ≤ placeR q ∧ placeR q < columns) ∧ 0x80 ≤ q 0xCE ∧ q 0xCE < 0xB0) ∨ AtPost q

theorem Skips.rests (h : Skips q r') : Rests q r' := ⟨fun _ => ⟨h.high, h.slow⟩, fun z => absurd z h.air⟩

theorem rest_tail (hn : n ≤ 5000) (h : Here 0xAEF6 0xF9 .top d) (b : Has bodyC d.p.ram) (H : Herd n n d.p.ram) (e8 : d.p.ram 0x0E = 8) (z : d.p.ram 0x70B = 0) (z7 : d.p.ram 0x747 = 0)
    (w : Armed d.p.ram) (S : Rests q d.p.ram) : Thru late.spec V d fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 → Rests q c'.p.ram) := by
  refine (half_wide hn hn h b H e8 z z7 w).mono fun c' R => ⟨R.here.pc, fun k => ?_⟩
  have go (D : Drift d.p.ram c'.p.ram) (e : ∀ i ∈ ([0xB5, 0xCE, 0x416, 0x1D] : List UInt16), c'.p.ram i = d.p.ram i)
      (v : c'.p.ram 0x9F = 0xFC ∨ (c'.p.ram 0x9F = d.p.ram 0x9F ∧ c'.p.ram 0x433 = d.p.ram 0x433)) : Rests q c'.p.ram := by
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [e 0x1D (by decide)] at a
    · obtain ⟨g, w⟩ := S.air a
      refine ⟨fun i hi => (e i (by revert i; decide)).trans (g i hi), v.elim .inr fun ⟨v1, v2⟩ => ?_⟩
      rw [fast_same v1 v2, v1]; exact w
    · rw [e 0xB5 (by decide), e 0xCE (by decide), place_drift D]; exact S.stand a
  rcases R.rel.2.2 with o | ⟨_, o | e | T | ⟨T, _⟩, D⟩
  · exact absurd k o.ne
  · exact absurd k o.ne
  · exact go D (fun i hi => e i (by revert i; decide)) (.inr ⟨e _ (by decide), e _ (by decide)⟩)
  · exact go D (fun i hi => T.rest i (by revert i; decide)) (.inl T.up)
  · exact go D (fun i hi => T.rest i (by revert i; decide)) (.inl T.up)

private def carried : List UInt16 := allKept.held ++ [0x0E, 0x70B, 0x747, 0x791, 0xB5, 0xCE, 0x416, 0x9F, 0x433]
private theorem carried_out : (carried.all fun a => decide (a < 0x800) && !inRanges openW a) = true := by native_decide
private theorem hit_out : (allKept.held ++ [0x70B, 0x747, 0x791]).all (fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
private theorem two_kept : ∀ a ∈ wholeOf 0 ++ wholeOf 1, a ∈ allKept.held := fun _ ha => List.mem_append_left _ ha
private theorem all_carried : ∀ a ∈ [(0x1D : UInt16), 0x6D, 0x86, 0x400] ++ carried, a ∈ all := by
  have : ([(0x1D : UInt16), 0x6D, 0x86, 0x400] ++ carried).all (fun a => all.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

/-- Landing by the pole. -/
theorem post_stands (si : Site q) (so : Soft4 q) (one : q 0xB5 = 1) (y : 0xA0 ≤ q 0xCE) :
    (collided q 0x1D ≠ 0 → (∀ i ∈ ([0xB5, 0xCE, 0x416] : List UInt16), collided q i = q i) ∧ fast q ≤ fast (collided q)) ∧
    (collided q 0x1D = 0 → collided q 0xB5 = 1 ∧ (0xB0 ≤ collided q 0xCE ∨ block ≤ placeR (collided q) ∧ q 0xB5 = 1 ∧ q 0xCE < 0xA5)) := by
  have a := (near_of si so).resolve_right fun k => u8_absurd k.y y
  obtain ⟨hd, sd, _, b⟩ := a.behind
  have one' : collided q 0xB5 = 1 := (b.keep _ (by decide)).trans one
  have st := b.st
  have vy := b.vy
  have fr := b.frac
  have yy := b.y
  constructor
  · intro z
    have l : poleLands (q 0x86) (q 0xCE) (q 0x9F) hd = false := by
      by_cases k : poleLands (q 0x86) (q 0xCE) (q 0x9F) hd = true
      · rw [ite_eq_left k] at st; exact absurd st z
      · simpa using k
    rw [l] at vy fr
    unfold poleY at yy; rw [l] at yy
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact b.keep _ (by decide)
      · exact yy
      · exact b.keep _ (by decide)
    · have v : collided q 0x9F = q 0x9F ∨ (0x80 ≤ q 0x9F ∧ collided q 0x9F = 1) := by
        rw [vy]; show poleHead _ _ _ _ = _ ∨ (_ ∧ poleHead _ _ _ _ = _)
        unfold poleHead
        cases k : poleBump (q 0x86) (q 0xCE) (q 0x9F) hd
        · exact .inl rfl
        · refine .inr ⟨?_, rfl⟩
          unfold poleBump at k
          simp only [Bool.and_eq_true, decide_eq_true_eq] at k
          simp_all
      have fr : collided q 0x433 = q 0x433 := fr
      unfold fast; rw [fr]
      rcases v with k | ⟨k, k1⟩
      · rw [k]; exact Int.le_refl _
      · rw [k1]
        have a1 : 0x8000 ≤ cat (q 0x9F) (q 0x433) := Soon.cat_up k
        have a2 : cat 1 (q 0x433) < 0x8000 := by unfold cat; bv_decide
        rw [signed_up a1, signed_dn a2]
        have := (cat (q 0x9F) (q 0x433)).toNat_lt; omega
  · intro z
    refine ⟨one', ?_⟩
    have l : poleLands (q 0x86) (q 0xCE) (q 0x9F) hd = true := by
      by_cases k : poleLands (q 0x86) (q 0xCE) (q 0x9F) hd = true
      · exact k
      · rw [ite_eq_right k] at st; exact absurd z st
    unfold poleY at yy; rw [l] at yy
    rcases u8_split (q 0xCE) 0xB0 with k | k
    · obtain ⟨x5, y5⟩ := foot_here a.x1 y k l
      refine .inr ⟨?_, one, y5⟩
      rw [hit_rests si so y5]
      have := UInt8.le_iff_toNat_le.1 x5
      rw [show (0x54 : UInt8).toNat = 84 from rfl] at this
      unfold placeR; rw [si.page, show (0x0C : UInt8).toNat = 12 from rfl]; omega
    · refine .inl ?_
      rw [yy]; show 0xB0 ≤ q 0xCE &&& 0xF0
      generalize q 0xCE = u at *; bv_decide

/-- **From the collision to the end of the frame**, where the map is sparse. -/
theorem rests (hn : n ≤ 5000) (x : Strides r s c) (site : AtPost c.p.ram → Site c.p.ram ∧ Soft4 c.p.ram) (m : late.Mem r) (w : Rested r) (H : Herd n n r) (hl : HillsBy 19712 c.p.ram)
    (V8 : stairs ≤ placeR c.p.ram → placeR c.p.ram < columns → Vacant c.p.ram) (F : Sparse c.p.ram) (page : c.p.ram 0xB5 ≤ 1) (K : c.p.ram 0xB5 = 0 → c.p.ram 0x1D ≠ 0) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 → Rests c.p.ram c'.p.ram) := by
  have free (F : Free c.p.ram) := (skips_by hn x site m w H hl F page K).mono fun _ ⟨a, b⟩ => (⟨a, fun k => (b k).rests⟩ : _ ∧ _)
  have dry : c.p.ram 0x704 = 0 := (x.moved.same _ (by decide) (by decide)).trans (x.steered.same.dry (mem_dry m).1).swim
  rcases F with F | ⟨one, ⟨lo, hi⟩, y1, y2⟩ | p
  · exact free F
  · have run : Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has Steer.backC c'.p.ram ∧ (c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧
        ∀ a, a < 0x800 → inRanges openW a = false → c'.p.ram a = c.p.ram a := by
      rcases u8_split (c.p.ram 0xCE) 0x97 with y | y
      · have O := V8 lo hi
        refine gap_run x.here x.stack ⟨fun k a ha => ?_, fun k a ha => ?_⟩ lo hi x.eight.1 one x.falls.state y1 y dry
        · have t : ∀ a ∈ gapLeft, a ∈ openLeft ∨ a = cell 6 190 ∨ a = cell 6 191 ∨ a = cell 6 192 := by decide
          rcases t a ha with h | rfl | rfl | rfl
          · exact O.left k a h
          · exact hl.behind 6 (by omega) 190 (by omega) (by omega) (by omega) (by omega)
          · exact hl.behind 6 (by omega) 191 (by omega) (by omega) (by omega) (by omega)
          · exact hl.behind 6 (by omega) 192 (by omega) (by omega) (by omega) (by omega)
        · have t : ∀ a ∈ gapRight, a ∈ openRight ∨ ∃ k < 5, a = cell 6 (192 + k) := by decide
          rcases t a ha with h | ⟨j, hj, rfl⟩
          · exact O.right k (by omega) a h
          · by_cases near : 4096 * ((192 + j : Nat) : Int) ≤ placeR c.p.ram + 19712 ∧ placeR c.p.ram ≤ 4096 * ((192 + j : Nat) : Int) + 19712
            · exact hl.behind 6 (by omega) (192 + j) (by omega) (by omega) near.2 near.1
            · exact absurd near (by omega)
      · exact open_run x.here x.stack (V8 lo hi) lo (by omega) x.eight.1 one x.falls.state y y2 (fun k => by omega) dry
    refine run.bind fun c3 ⟨h3, k3, st, hm⟩ => (from_collision_time h3 k3).bind fun c4 ⟨h4, b, a4, _⟩ => ?_
    have o := clear_of hm carried_out
    have e (i : UInt16) (hi : i ∈ carried) : c4.p.ram i = c.p.ram i := (a4 i (all_carried i (List.mem_append_right _ hi))).trans (o i hi)
    have ek (i : UInt16) (hi : i ∈ allKept.held) : c4.p.ram i = r i := (e i (by simp [carried, hi])).trans (x.held i hi)
    refine rest_tail hn h4 b (H.same ek) ((e _ (by simp [carried])).trans x.eight.1) ((e _ (by simp [carried])).trans x.eight.2) ((e _ (by simp [carried])).trans x.free)
      (armed_of w ((e _ (by simp [carried])).trans x.stomp) fun k hk g => Falling.Untouched.downed hk (fun a ha => ek a (two_kept a ha)) g) (Skips.rests ⟨?_, fun i hi => e i ?_, .inl ?_⟩)
    · rw [a4 _ (all_carried _ (by simp))]; rcases st with st | st <;> rw [st] <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> simp [carried]
    · exact Int.le_of_eq (fast_same (e 0x9F (by simp [carried])) (e 0x433 (by simp [carried]))).symm
  · rcases u8_split (c.p.ram 0xCE) 0xA0 with y | y
    · exact free (.inr (.inr ⟨p, y⟩))
    obtain ⟨si, so⟩ := site p
    refine (the_hit x.here x.stack si so).bind fun c3 ⟨h3, k3, hit, hm⟩ => (from_collision_time h3 k3).bind fun c4 ⟨h4, b, a4, _⟩ => ?_
    have o := clear_of hm hit_out
    have ek (i : UInt16) (hi : i ∈ allKept.held) : c4.p.ram i = r i := ((a4 i (all_carried i (by simp [carried, hi]))).trans (o i (by simp [hi]))).trans (x.held i hi)
    cases hit with
    | free off cc =>
      have e (i : UInt16) (hi : i ∈ [(0x1D : UInt16), 0x6D, 0x86, 0x400] ++ carried) (o : bgcOut i = false) : c4.p.ram i = collided c.p.ram i := (a4 i (all_carried i hi)).trans (cc i o)
      have e8 : c4.p.ram 0x0E = 8 := (e _ (by simp [carried]) (by decide)).trans ((collided_other c.p.ram (by decide) (by decide) (by decide)).trans si.engine)
      have pe : placeR c4.p.ram = placeR (collided c.p.ram) := by
        unfold placeR; rw [e 0x6D (by simp) (by decide), e 0x86 (by simp) (by decide), e 0x400 (by simp) (by decide)]
      obtain ⟨air, stand⟩ := post_stands si so p.2 y
      refine rest_tail hn h4 b (H.same ek) e8 (((a4 _ (all_carried _ (by simp [carried]))).trans (o _ (by simp))).trans x.eight.2)
        (((a4 _ (all_carried _ (by simp [carried]))).trans (o _ (by simp))).trans x.free)
        (armed_of w (((a4 _ (all_carried _ (by simp [carried]))).trans (o _ (by simp))).trans x.stomp) fun k hk g => Falling.Untouched.downed hk (fun a ha => ek a (two_kept a ha)) g)
        ⟨fun z => ?_, fun z => ?_⟩ <;> rw [e 0x1D (by simp) (by decide)] at z
      · obtain ⟨a1, a2⟩ := air z
        refine ⟨fun i hi => (e i ?_ (by revert i; decide)).trans (a1 i hi), .inl (Int.le_trans a2 (Int.le_of_eq (fast_same (e _ (by simp [carried]) (by decide)) (e _ (by simp [carried]) (by decide))).symm))⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> simp [carried]
      · rw [e 0xB5 (by simp [carried]) (by decide), e 0xCE (by simp [carried]) (by decide), pe]; exact stand z
    | pole on held =>
      obtain ⟨u, v, _, ev, k⟩ := held
      have e4 : c4.p.ram 0x0E = 4 := by rw [a4 _ (all_carried _ (by simp [carried])), ← ev]; exact k.routine
      refine (else_half hn (.inr (.inl rfl)) h4 b (H.same ek) e4).mono fun c' R => ⟨R.here.pc, fun e8 => ?_⟩
      rcases R.rel.2 with k | ⟨k | ⟨_, k⟩, _⟩
      · exact absurd e8 k.1.ne
      · rw [k] at e8; exact absurd e8 (by decide)
      · rw [k] at e8; exact absurd e8 (by decide)

#print axioms gap_run
#print axioms rests
end Smb.Level.Surface.Arcs
