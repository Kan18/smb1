import Smb.Level.Surface.PerchRun
import Smb.Level.Surface.PerchHeights
import Smb.Level.Surface.ArcCross
import Smb.Level.Play.PerchFront
import Smb.Level.Play.Twin

/-!
# A tick in which he is hurt and his routine runs: his heights

`Area.rolls`: `Area.aches` with what the tiles say (`Tells`). `poise_tick`: it keeps `Poise`, for either `$70B`, and leaves the stomps' count `$791` alone.

It also keeps `Edged` (over the stairs only a wall takes him left of the screen's edge) `Late` (the change of size takes 37 frames or more) and `Short` (so he does not get far).

Asked for besides: the map as in normal control (`ways`: `Overhead` and `Soled` at the collision, `Hills` in front of the frame), and that he is left of pixel 3036 while his size changes (`wall`; `Short.wall` gives it).
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Falling (Overhead Soled)
open Smb.Level.Surface.Arcs (Bald Hills HillsBy)
open Smb.Level.Surface.Steer (Pushes px_place Rimmed)
open Smb.Level.Surface.Soon (Touch Unstuck Primed)
open Smb.Level.Play.Shrink (Front Paused still hurtC homeC shrinkC pose)
open Smb.Level.Play.Ache (Aches Runs Left)
open Smb.Level.Play.Mapped (blocks Reads)
open Smb.Bound.SpeedLink (hc)

variable {K n w : Nat} {r r' p d s q : Ram} {c c' : Plan.Core}

/-! ## His place in front of the collision -/

theorem front_drift (f : Front r p) : Drift r p :=
  .of_same fun i hi => f.same i ((by decide : ∀ i ∈ mine ++ [0x57, 0x9F, 0x433, 0x1D], i ∈ still) i hi) ((by decide : ∀ i ∈ mine ++ [0x57, 0x9F, 0x433, 0x1D], i ≠ 0x747) i hi)
    ((by decide : ∀ i ∈ mine ++ [0x57, 0x9F, 0x433, 0x1D], i ≠ 0x09) i hi)

/-- What `Wide.routine_whole` and `Wide.sized_whole` ask for. -/
theorem front_wide (hw : w ≤ 65000) (W : Wide.Whole w r) (f : Front r p) :
    Hale p ∧ (hc p).L < 0xFF00 ∧ 16 ≤ (hc p).L.toNat ∧ (p 0x785 = 0 → ((p 0x755).toNat : Int) ≤ Wide.dist p + 4 ∧ Wide.dist p ≤ (p 0x755).toNat + 4) ∧ placeR p = placeR r ∧ Wide.dist p = Wide.dist r := by
  have l := W.low; have u := W.high
  have D := front_drift f
  obtain ⟨a1, a2, a3⟩ := Wide.dist_drift D
  refine ⟨D.hale W.hale, by rw [a2]; exact UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega), by rw [a2]; omega, fun t => ?_, a3, a1⟩
  rw [f.same 0x755 (by decide) (by decide) (by decide), a1]
  refine (W.seen.read W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)).resolve_left fun k => ?_
  rw [← f.same 0x785 (by decide) (by decide) (by decide), t] at k; exact absurd k (by decide)

theorem runs_place (hw : w ≤ 65000) (W : Wide.Whole w r) (f : Front r p) (m : Runs p d) : placeR d ≤ placeR r + 1024 ∧ placeR r ≤ placeR d + 640 := by
  obtain ⟨g, a, b, t, e, _⟩ := front_wide hw W f
  have R := Wide.runs_whole m g a b t
  rw [← e]; exact ⟨R.right, R.left⟩

/-- **While his size changes his routine does not take him to the right**, but if he is a pixel left of the screen: then the edge takes him along, by that pixel. -/
theorem sized_back (hw : w ≤ 65000) (W : Wide.Whole w r) (f : Front r p) (m : Play.Sizing p d) : placeR d ≤ placeR r ∨ placeR d ≤ placeR r + 256 ∧ Wide.dist r < 0 := by
  obtain ⟨g, a, b, t, e, e'⟩ := front_wide hw W f
  have C := Wide.sized_whole m g a b t
  obtain ⟨lock, lr, hm⟩ := hc_size p
  have hd : hc d = Smb.Bound.SpeedPlay.scC (hc p) lock lr := (Play.agree_hc (m.agree g.firm.falls.state)).trans hm
  have a1 := at32_place p; have a2 := at32_place d
  rcases Wide.still_back (hc p) lock lr g.stale g.firm.edge a (UInt16.le_iff_toNat_le.2 b) g.firm.shown with k | k <;> rw [← hd] at k
  · -- at the screen's left edge
    have l : (hc d).L.toNat = (hc p).L.toNat ∧ Wide.dist d = 0 := by
      have k' : Wide.gap d = 0 := by unfold Wide.gap; rw [k]; rfl
      have ld := C.edge.2
      have lw := UInt16.lt_iff_toNat_lt.1 a
      rw [show (0xFF00 : UInt16).toNat = 65280 from rfl] at lw
      have sd : Stride.shown (hc d) = true := by unfold Stride.shown; rw [k]; decide
      have s := (Wide.dist_shown sd (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by have := C.edge.1; omega)).2.2.1 C.shown.1
      have z : Wide.dist d = 0 := by omega
      exact ⟨C.moves.resolve_right fun h => by omega, z⟩
    have e1 : Wide.dist d = Push.px d - (hc d).L.toNat := rfl
    have e2 : Wide.dist p = Push.px p - (hc p).L.toNat := rfl
    have sb : d 0x400 = p 0x400 := by
      show (hc d).sub = (hc p).sub
      rw [hd]; rfl
    have low := (Wide.dist_shown g.firm.shown (UInt16.lt_trans a (by decide)) b).1
    rw [← e, ← e', Steer.px_place d, Steer.px_place p, sb]
    omega
  · have k := UInt32.le_iff_toNat_le.1 k
    have b1 := at32_place p
    left; omega

theorem steps_ran (hw : w ≤ 65000) (W : Wide.Whole w r) (f : Front r p) (z : p 0x70B = 0) (m : Play.Stepped p d) : Wide.Ran p d := by
  obtain ⟨g, a, b, t, _⟩ := front_wide hw W f
  exact Wide.routine_whole m ⟨z, g.firm.edge, g.firm.shown, g.firm.speed, g.firm.falls⟩ a b t

/-- In front of the collision he is at most 2.5 pixels further. -/
theorem runs_near (hw : w ≤ 65000) (W : Wide.Whole w r) (f : Front r p) (m : Runs p d) : placeR d ≤ placeR r + 640 := by
  obtain ⟨_, _, _, _, e, _⟩ := front_wide hw W f
  rcases m with ⟨z, m⟩ | m
  · have := (steps_ran hw W f z m).right; omega
  · rcases sized_back hw W f m with k | ⟨k, _⟩ <;> omega

/-- Behind his routine he is on the screen. -/
theorem runs_right (hw : w ≤ 65000) (W : Wide.Whole w r) (f : Front r p) (m : Runs p d) : 256 * ((hc r).L.toNat : Int) ≤ placeR d := by
  obtain ⟨g, a, b, t, _⟩ := front_wide hw W f
  have R := Wide.runs_whole m g a b t
  have l := R.edge.1
  rw [(Wide.dist_drift (front_drift f)).2.1] at l
  have := R.shown.1; have := Wide.place_px d
  omega

/-! ## The frame -/

/-- **How such a frame goes**: `p` behind the count, `d` behind his routine, `s` in front of the collision. -/
inductive Rolled (r r' : Ram) : Prop
  | paused (same : Paused r r')
  | runs (p d s : Ram) (count : Front r p) (move : Runs p d) (same : ∀ i ∈ still, s i = d i) (map : ∀ a ∈ blocks, s a = r a) (left : Left s r') (reads : Reads Tells s r')

theorem same_place (same : ∀ i ∈ still, s i = d i) : placeR s = placeR d := by
  unfold placeR; rw [same 0x6D (by decide), same 0x86 (by decide), same 0x400 (by decide)]

theorem roll_body (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mem : passing.Mem c.p.ram) (z : Aches c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h1 : Idle.hundreds.2.mem (c.p.ram 0x7F8) = true) (hw : w ≤ 65000) (W : Wide.Whole w c.p.ram)
    (ways : ∀ q : Ram, (∀ a ∈ blocks, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → 256 * ((hc c.p.ram).L.toNat : Int) ≤ placeR q → Overhead q ∧ Soled q) :
    Thru passing.spec [] c (passing.Ran Rolled c.p.ram) := by
  refine (Mapped.front_map h hf h2 mem fun d hd => by
    simp only [shrinkC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [Idle.early, VS.mem, h0]
    · simp [VS.mem, z.task]
    · exact mem_bytes.2 z.count
    · simpa [VS.mem] using z.size).bind fun c1 R => ?_
  rcases R with R | ⟨m1, s1, f, b1⟩
  · exact Thru.here R.here.bad (R.mem.quiet passing_limits) ⟨R.here, R.flags, R.mem, R.two, R.same, .paused R.rel⟩
  have e (i : UInt16) (hi : i ∈ still) (a : i ≠ 0x747) (b : i ≠ 0x09) := f.same i hi a b
  refine (Mapped.runs_map m1 (by rw [e 0x70B (by decide) (by decide) (by decide)]; exact z.size)
    (z.falls.congr fun i hi => e i (by revert i; decide) (by revert i; decide) (by revert i; decide))).bind fun c2 ⟨m2, s2, st, b2, q, d, hq, mv, sd⟩ => ?_
  have f := f.of hq
  have o (i : UInt16) (hi : i ∈ ([0x746, 0x7F8] : List UInt16)) : c2.p.ram i = c.p.ram i := by
    have a : i ∈ still := by revert i; decide
    have b : i < 0x800 := by revert i; decide
    have n : inRanges moveRanges i = false := by revert i; decide
    rw [sd i a, mv.elim (fun m => m.2.same i b n) fun m => m.same i b n]
    exact f.same i a (by revert i; decide) (by revert i; decide)
  have map : ∀ a ∈ blocks, c2.p.ram a = c.p.ram a := fun a ha => (b2 a ha).trans (b1 a ha)
  have pl := runs_place hw W f mv
  have nr := runs_near hw W f mv
  have rt := runs_right hw W f mv
  rw [← same_place sd] at pl nr rt
  obtain ⟨over, soled⟩ := ways _ map pl.2 nr rt
  exact (Mapped.tiled m2 st (by rw [o _ (by simp)]; exact h0) (by rw [o _ (by simp)]; exact h1) (tells_run m2 st over soled)).mono fun c3 R =>
    ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), .runs q d _ f mv sd map R.rel.1 R.rel.2⟩

/-- **The tick**, in any area that fits `clock`. -/
theorem _root_.Smb.Level.Play.Area.rolls {A : Area} (hA : A.fitsClock = true) (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (z : Aches c.p.ram) (hw : w ≤ 65000) (W : Wide.Whole w c.p.ram)
    (ways : ∀ q : Ram, (∀ a ∈ blocks, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → 256 * ((hc c.p.ram).L.toNat : Int) ≤ placeR q → Overhead q ∧ Soled q) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => passing.Between r ∧ Rolled c.p.ram r) c' :=
  have e := Area.ending_entry hA he t
  Shrink.passing_tick e fun _ h hf er => roll_body h hf (er ▸ e.ram.two) (er ▸ e.ram.mem) (er ▸ z) (er ▸ h0) (er ▸ Play.hundred t.digits h100) hw (er ▸ W) (er ▸ ways)

/-! ## What it does to him -/

private theorem air_from {x : Ram} (h : Shrink.Air s x) (e : ∀ i ∈ pose, q i = s i) : Shrink.Air q x := by
  have c := e 0xCE (by decide); have v := e 0x9F (by decide); have f := e 0x433 (by decide); have t := e 0x1D (by decide)
  exact h.imp (fun u => ⟨by rw [c]; exact u.y, by rw [f]; exact u.f, by rw [t]; exact u.st, by rw [v]; exact u.v⟩) fun l => ⟨by rw [c]; exact l.low, by rw [c]; exact l.y, l.f, l.st, l.v⟩

/-- **From the frame to `Lets`.** `q` is `s`, but perhaps for `$0E`. -/
theorem lets_of (left : Left s r') (reads : Reads Tells s r') (eA : r' 0x0E = 0xA) (e : ∀ i ∈ still, i ≠ 0x0E → q i = s i) (hills : Bald s → HillsBy 19712 s) : Lets q r' := by
  have k (i : UInt16) (hi : i ∈ still) (n : i ≠ 0x0E) := e i hi n
  have b : Shrink.Body s r' := left.1.goes.resolve_right fun k => by rcases k with k | k | k <;> rw [k] at eA <;> exact absurd eA (by decide)
  obtain ⟨x, t, xA, xe⟩ := reads eA
  have bald (h : q 0xB5 = 0 ∨ q 0xB5 = 1 ∧ Bald q) (pl : placeR q = placeR s) : s 0xB5 = 0 ∨ s 0xB5 = 1 ∧ Bald s ∧ HillsBy 19712 s := by
    rw [← k 0xB5 (by decide) (by decide)]
    refine h.imp id fun ⟨a, B⟩ => ?_
    have B : Bald s := by unfold Arcs.Bald at B ⊢; rwa [pl, k 0xCE (by decide) (by decide)] at B
    exact ⟨a, B, hills B⟩
  have no {P : Prop} (h : x 0x0E = 4 ∨ P) : P := h.resolve_left fun h => by rw [xA] at h; exact absurd h (by decide)
  have qC := k 0xCE (by decide) (by decide)
  have q9 := k 0x9F (by decide) (by decide)
  have qf := k 0x433 (by decide) (by decide)
  have qD := k 0x1D (by decide) (by decide)
  have qB := k 0xB5 (by decide) (by decide)
  have xC := xe 0xCE (by decide)
  have x9 := xe 0x9F (by decide)
  have xD := xe 0x1D (by decide)
  have air := air_from (q := q) b.air fun i hi => k i (by revert i; decide) (by revert i; decide)
  have pl : placeR q = placeR s := by unfold placeR; rw [k 0x6D (by decide) (by decide), k 0x86 (by decide) (by decide), k 0x400 (by decide) (by decide)]
  refine ⟨⟨air, fun i hi => (left.1.kept i (by revert i; decide)).trans (k i (by revert i; decide) (by revert i; decide)).symm, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, fun h => ?_⟩
  · rw [qB, qC, q9, xC, xD]; exact fun a b c d => no (t.floor a b c d)
  · rw [qB, qC, q9, x9]; exact fun a b c d f => no (t.rise a b c d f)
  · intro a b' c d
    have g := no (t.wait (qB.symm.trans a) (qD.symm.trans b') (qC.symm.trans c) (by rw [← q9]; exact d))
    rw [xD, xC, x9]
    refine g.imp (fun ⟨g1, g2⟩ => ⟨g1, ?_⟩) id
    rw [← x9] at g2 ⊢
    have stay {P : Prop} (z : r' 0x9F = 0 ∨ r' 0x9F = 1 ∨ r' 0x9F = 0xFE) : P := by
      rcases z with z | z | z <;> (rw [z] at g2; exact absurd g2 (by decide))
    rcases air with u | l
    · exact u.v.elim id fun u => stay u.2
    · exact stay (.inl l.v)
  · have sh := b.shift
    unfold Shrink.Shift Push.px at sh ⊢
    rw [k 0x57 (by decide) (by decide), k 0x6D (by decide) (by decide), k 0x86 (by decide) (by decide)]; exact sh
  · rw [k 0x400 (by decide) (by decide)]; exact b.own _ (by decide)
  · intro i hi
    simp only [Steer.five, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [k _ (by decide) (by decide)]; exact b.own _ (by decide)
    · rw [k _ (by decide) (by decide)]; exact b.own _ (by decide)
    all_goals exact (left.1.kept _ (by decide)).trans (k _ (by decide) (by decide)).symm
  · intro h
    have g : Floats s x := t.skip (bald h pl)
    refine ⟨by rw [xD]; rcases g.1 with g | g <;> rw [g] <;> decide, fun i hi => ?_⟩
    rw [xe i (by revert i; decide), k i (by revert i; decide) (by revert i; decide)]; exact g.2.1 i hi
  · have g := (t.skip (bald (h.imp id fun h => ⟨h.1, h.2.1⟩) pl)).2.2 (by rw [← qB, ← qC]; exact h.imp id (·.2.2))
    rw [pl]; unfold placeR
    rw [xe 0x6D (by decide), xe 0x86 (by decide), g.1, g.2, b.own 0x400 (by decide)]

private theorem hills_in : ∀ a ∈ Arcs.hillCells, a ∈ blocks := by native_decide

/-- **What a frame that moves him adds to his place**, with the push of a wall: as `FitW.gain`. -/
theorem step_gain (R : Wide.Ran p d) (low : -1 ≤ Wide.dist p) (P : Pushes d r') : placeR r' ≤ placeR p + 640 ∨ Rimmed p r' := by
  have a := R.right; have b := R.moves; have c := R.slow
  rcases P with P | ⟨v, P⟩
  · exact .inl (by omega)
  rcases c (v.imp id UInt8.le_iff_toNat_le.1) with c | c
  · have k1 := Wide.place_px d; have k2 := Wide.place_px p
    rcases (by omega : placeR r' ≤ placeR p + 640 ∨ Wide.dist p < 0) with g | g
    · exact .inl g
    refine .inr ⟨by omega, ?_⟩
    have e1 : Wide.dist d = Push.px d - (hc d).L.toNat := rfl
    have e2 : Wide.dist p = Push.px p - (hc p).L.toNat := rfl
    have := (r' 0x400).toNat_lt; have := (d 0x400).toNat_lt
    rw [px_place, px_place] at P
    omega
  · exact .inl (by omega)

/-- What his sides do to his place. -/
theorem left_aside (left : Left s r') (eA : r' 0x0E = 0xA) : Aside s r' := by
  have b : Shrink.Body s r' := left.1.goes.resolve_right fun k => by rcases k with k | k | k <;> rw [k] at eA <;> exact absurd eA (by decide)
  refine ⟨b.shift, b.own _ (by decide), fun i hi => ?_⟩
  simp only [Steer.five, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact b.own _ (by decide)
  · exact b.own _ (by decide)
  all_goals exact left.1.kept _ (by decide)

/-- **A frame that moves him**, anywhere on the screen. -/
theorem Rolled.gain (R : Rolled r r') (eA : r' 0x0E = 0xA) (z : r 0x70B = 0) (hw : w ≤ 65000) (W : Wide.Whole w r) (lo : 2048 ≤ placeR r) : placeR r' ≤ placeR r + 640 ∨ Rimmed r r' := by
  cases R with
  | paused same =>
    have : placeR r' = placeR r := by unfold placeR; rw [same 0x6D (by decide), same 0x86 (by decide), same 0x400 (by decide)]
    exact .inl (by omega)
  | runs p d s f m sd map left reads =>
    have zp : p 0x70B = 0 := (f.same _ (by decide) (by decide) (by decide)).trans z
    have m : Play.Stepped p d := m.elim (·.2) fun m => by have := m.size; rw [zp] at this; exact absurd this (by decide)
    obtain ⟨g, a, b, _, e, e'⟩ := front_wide hw W f
    obtain ⟨p1, p2⟩ := runs_place hw W f (.inl ⟨zp, m⟩)
    have up : placeR d < 16776960 := by
      have l := W.high; have dd := (steps_ran hw W f zp m).shown; have ed := (steps_ran hw W f zp m).edge
      have e1 : Wide.dist d = Push.px d - (hc d).L.toNat := rfl
      have e2 : (hc p).L = (hc r).L := (Wide.dist_drift (front_drift f)).2.1
      have := (d 0x400).toNat_lt
      rw [e2] at ed; rw [px_place]; omega
    have ps := same_place sd
    have P := ((left_aside left eA).near (by omega) (by omega)).2
    have P : Pushes d r' := by unfold Steer.Pushes at P ⊢; rwa [ps, sd 0x57 (by decide)] at P
    have x := step_gain (steps_ran hw W f zp m) (Wide.dist_shown g.firm.shown (UInt16.lt_trans a (by decide)) b).1 P
    unfold Steer.Rimmed at x ⊢
    rwa [e, e', (front_px f)] at x
where
  front_px {r p : Ram} (f : Front r p) : Push.px p = Push.px r := by
    unfold Push.px; rw [f.same 0x6D (by decide) (by decide) (by decide), f.same 0x86 (by decide) (by decide) (by decide)]

/-- Pixel 3132: from here a frame can take him to pixel 3136, where `Hills` ends. -/
local notation "far" => (801792 : Int)
/-- Pixel 3036: a frame that pushes him twice does not take him past pixel 3038, behind the stairs. -/
local notation "pushed" => (777216 : Int)

/-- **Who is left of the screen's edge over the stairs is not above the last one**: only a wall takes him there. -/
def Edged (r : Ram) : Prop := 734720 ≤ placeR r → Wide.dist r < 0 → 0x3000 ≤ Arcs.drop r

/-- **`Edged` holds behind every frame in which his routine runs.** -/
theorem Rolled.edged (R : Rolled r r') (E : Edged r) (page : r' 0xB5 ≤ 1) (eA : r' 0x0E = 0xA) (hw : w ≤ 65000) (W : Wide.Whole w r) (hl : Hills r) (hi : placeR r < far) : Edged r' := by
  cases R with
  | paused same =>
    obtain ⟨a, _, b⟩ := Wide.dist_same (r := r) (r' := r') fun i hi => same i (by revert i; decide)
    unfold Edged
    rw [a, b, Arcs.drop_same fun i hi => same i (by revert i; decide)]; exact E
  | runs p d s f m sd map left reads =>
    intro lo n
    obtain ⟨g, a, b, t, e, _⟩ := front_wide hw W f
    obtain ⟨p1, p2⟩ := runs_place hw W f m
    have near := runs_near hw W f m
    have ps := same_place sd
    have low := W.low
    have L : Lets s r' := lets_of left reads eA (fun _ _ _ => rfl) fun _ => Arcs.HillsBy.moved hl (fun a ha => map a (hills_in a ha)) (by rw [ps]; exact p2) (by rw [ps]; exact near)
    have ds := (Wide.dist_same (r := d) (r' := s) fun i hi => sd i (by revert i; decide)).1
    have d0 := (Wide.runs_whole m g a b t).shown.1
    -- behind his routine he is on the screen, so something has pushed him
    have mv : placeR r' ≠ placeR s := fun k => by
      have e1 : Wide.dist r' = Push.px r' - (hc r').L.toNat := rfl
      have e2 : Wide.dist s = Push.px s - (hc s).L.toNat := rfl
      have l : (hc r').L = (hc s).L := by simp only [Smb.Bound.SpeedLink.hc, Smb.Bound.SpeedLink.HC.L, left.1.kept 0x71A (by decide), left.1.kept 0x71C (by decide)]
      rw [px_place, px_place, L.aside.sub] at k
      rw [l] at e1
      omega
    have l0 : 2048 ≤ placeR s := by rw [px_place] at lo; rw [px_place]; have e2 : Wide.dist s = Push.px s - (hc s).L.toNat := rfl
                                    rw [(Wide.dist_same (r := d) (r' := s) fun i hi => sd i (by revert i; decide)).2.1] at e2
                                    have := (Wide.runs_whole m g a b t).edge.1; omega
    have nr := (L.aside.near (by omega) (by omega)).2.most
    have one : s 0xB5 = 1 := (Steer.byte_two (by rw [← L.touch.kept 0xB5 (by decide)]; exact page)).resolve_left fun z => mv (L.stay (.inl z))
    have c : 0x30 ≤ s 0xCE := UInt8.not_lt.1 fun k => mv (L.stay (.inr ⟨one, ⟨by omega, .inl ⟨k, by omega⟩⟩, k⟩))
    exact (Arcs.bends_height (touch_bends L.touch) one).2.1 c

/-- **How a frame changes his heights**, if he is hurt still behind it, wherever he is on the screen. `d`: while his size changes a wall and the screen's edge add up to 2 pixels to his place. -/
theorem Rolled.poise (R : Rolled r r') (eA : r' 0x0E = 0xA) (zA : r 0x0E = 0xA) (hw : w ≤ 65000) (W : Wide.Whole w r) (land : r 0x74E ≠ 0) (P : Poise K n r) (E : Edged r) (hl : Hills r)
    (lo : 2048 ≤ placeR r) (hi : placeR r < far) (wall : r 0x70B = 1 → placeR r < pushed) :
    ∃ d ≤ 2, Poise (K + d) (n + 1) r' ∧ (Unstuck r' ∨ Paused r r') ∧ (d = 0 ∨ r 0x70B = 1 ∧ placeR r < placeR r') := by
  have G := fun z => R.gain eA z hw W lo
  cases R with
  | paused same => exact ⟨0, by omega, (P.same fun i hi => same i ((by decide : ∀ i ∈ poiseL, i ∈ Shrink.idleM.held) i hi)).wait, .inr same, .inl rfl⟩
  | runs p d s f m sd map left reads =>
    have pr (i : UInt16) (hi : i ∈ still) (a : i ≠ 0x747) (b : i ≠ 0x09) : p i = r i := f.same i hi a b
    have Pp : Poise K n p := P.same fun i hi => pr i ((by decide : ∀ i ∈ poiseL, i ∈ still) i hi) ((by decide : ∀ i ∈ poiseL, i ≠ 0x747) i hi) ((by decide : ∀ i ∈ poiseL, i ≠ 0x09) i hi)
    obtain ⟨g, _, _, _, e, e'⟩ := front_wide hw W f
    obtain ⟨p1, p2⟩ := runs_place hw W f m
    have near := runs_near hw W f m
    have ps := same_place sd
    have hills : HillsBy 19712 s := Arcs.HillsBy.moved hl (fun a ha => map a (hills_in a ha)) (by rw [ps]; exact p2) (by rw [ps]; exact near)
    have px : Push.px p = Push.px r := Rolled.gain.front_px f
    rcases m with ⟨z, m⟩ | m
    · have ne : p 0x0E ≠ 0x0B ∧ p 0x0E ≠ 7 := by rw [pr _ (by decide) (by decide) (by decide), zA]; decide
      have S : Play.Steer p := ⟨z, g.firm.edge, g.firm.shown, g.firm.speed, g.firm.falls⟩
      have L : Lets (freed d) r' := lets_of left reads eA (fun i hi n => (freed_same d n).trans (sd i hi).symm) fun _ => hills
      have fd : placeR (freed d) = placeR d := by unfold placeR; rw [freed_same d (by decide), freed_same d (by decide), freed_same d (by decide)]
      obtain ⟨a1, _, a3⟩ := Wide.dist_drift (freed_drift p)
      have fx : Push.px (freed p) = Push.px p := by unfold Push.px; rw [freed_same p (by decide), freed_same p (by decide)]
      refine (fun k => ⟨0, by omega, k.1, .inl fun one => .inl (k.2 one), .inl rfl⟩) ((Pp.same fun i hi => freed_same p ((by decide : ∀ i ∈ poiseL, i ≠ 0x0E) i hi)).moves ((freed_drift p).hale g) (freed_does p) ((freed_same p (by decide)).trans z)
        (by rw [freed_same p (by decide), pr _ (by decide) (by decide) (by decide)]; exact land) (m.freed S ne) L (by omega) (by omega) (by rw [show placeR (freed p) = placeR p by unfold placeR; rw [freed_same p (by decide), freed_same p (by decide), freed_same p (by decide)]]; omega) ?_)
      have x := G ((pr _ (by decide) (by decide) (by decide)).symm.trans z)
      unfold Steer.Rimmed at x ⊢
      rw [a1, a3, fx, e, e', px]; exact x
    · have one : r 0x70B = 1 := (pr _ (by decide) (by decide) (by decide)).symm.trans m.size
      have L : Lets d r' := lets_of left reads eA (fun i hi _ => (sd i hi).symm) fun _ => hills
      have back := sized_back hw W f m
      have wl := wall one
      have dp : Arcs.drop p = Arcs.drop r := Arcs.drop_same fun i hi => pr i (by revert i; decide) (by revert i; decide) (by revert i; decide)
      have most := (L.aside.near (by omega) (by omega)).2.most
      have go (b : Nat) (g : placeR r' ≤ placeR p + 256 * b) := Pp.sizes m L (by omega) (by omega) (by
        rw [e, dp]; exact back.imp id fun ⟨x, y⟩ => ⟨x, fun k => E k y⟩) g
      by_cases g : placeR r' ≤ placeR r
      · exact ⟨0, by omega, (go 0 (by omega)).1, .inl (go 0 (by omega)).2, .inl rfl⟩
      · have x := go 2 (by omega)
        exact ⟨2, by omega, x.1, .inl x.2, .inr ⟨one, by omega⟩⟩

/-! ## Where a push can still happen -/

theorem _root_.Smb.Level.Surface.Soon.Primed.same {r r' : Ram} (h : Primed r) (k : ∀ i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x706, 0x708] : List UInt16), r' i = r i) : Primed r' :=
  ⟨(k _ (by decide)).trans h.up, by rw [show airOf r' = airOf r from airOf_congr fun i hi => k i (by revert i; decide)]; exact h.air, by rw [k 0x708 (by decide), k 0xCE (by decide)]; exact h.origin,
    (k _ (by decide)).trans h.gap⟩

/-- The change of size begins with `$747` = `$F0` and takes 37 frames or more: `$70D` counts every fourth frame, up to 9. -/
def Late (r : Ram) : Prop := 0xF1 ≤ (r 0x747).toNat ∨ (r 0x70B = 1 ∧ 4 * (r 0x70D).toNat + (r 0x09 &&& 3).toNat + (r 0x747).toNat ≤ 244) ∨ (r 0x70B = 0 ∧ (r 0x747).toNat ≤ 204)

/-- His place, and a pixel more if he is left of the screen: then the screen's edge can pull him in. -/
def edge (r : Ram) : Int := placeR r + if Wide.dist r < 0 then 256 else 0
/-- **He does not get far while he is hurt.** He was hit by a goomba, `$747` at `$FF`; from `$F0` on he goes a pixel in a frame at most, and from `$CC` on, when his size is right again, 2.5 more. -/
def Short (n : Nat) (r : Ram) : Prop :=
  edge r < 718720 + 128 * ((n : Int) - (255 - (r 0x747).toNat : Nat)) + 256 * (240 - (r 0x747).toNat : Nat) + if r 0x70B = 0 then 640 * (204 - (r 0x747).toNat : Nat) else 0

theorem edge_place (r : Ram) : placeR r ≤ edge r := by unfold edge; split <;> omega

/-- So he is left of pixel 3036 all the time. -/
theorem Short.wall (h : Short n r) (hn : n ≤ 401) (c : 0xC9 ≤ r 0x747) : placeR r < pushed := by
  have := UInt8.le_iff_toNat_le.1 c
  rw [show (0xC9 : UInt8).toNat = 201 from rfl] at this
  have := edge_place r; have := (r 0x747).toNat_lt
  unfold Short at h
  split at h <;> omega

/-- The stomps' count stands still. -/
theorem Rolled.stomps (R : Rolled r r') : r' 0x791 = r 0x791 := by
  cases R with
  | paused same => exact same _ (by decide)
  | runs p d s f m sd map left reads =>
    exact (((left.1.kept _ (by decide)).trans (sd _ (by decide))).trans (m.elim (fun m => m.2.same _ (by decide) (by decide)) fun m => m.same _ (by decide) (by decide))).trans
      (f.same _ (by decide) (by decide) (by decide))

private theorem within_le {v : UInt8} (h : Play.within 0xCA 0xF0 v = true) : v ≤ 0xF0 := by
  unfold Play.within at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

/-- `$747` over a frame that is not paused. -/
theorem count_down (f : Front r p) (m : Runs p d) (sd : ∀ i ∈ still, s i = d i) (left : Left s r') : (r' 0x747).toNat + 1 = (r 0x747).toNat := by
  have k : r' 0x747 = r 0x747 - 1 := (left.1.kept _ (by decide)).trans ((sd _ (by decide)).trans ((m.elim (fun m => m.2.same _ (by decide) (by decide)) fun m => m.same _ (by decide) (by decide)).trans f.count))
  have two := UInt8.le_iff_toNat_le.1 f.two
  rw [show (2 : UInt8).toNat = 2 from rfl] at two
  rw [k, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by show 1 ≤ _; omega)), show (1 : UInt8).toNat = 1 from rfl]; omega

private theorem phase_up (u : UInt8) : ((u + 1) &&& 3 ≠ 0 → ((u + 1) &&& 3).toNat = (u &&& 3).toNat + 1) ∧ ((u + 1) &&& 3 = 0 → (u &&& 3).toNat = 3 ∧ ((u + 1) &&& 3).toNat = 0) := by
  have t : ((List.range 256).all fun k => let u := k.toUInt8
    (((u + 1) &&& 3 == 0) || ((u + 1) &&& 3).toNat == (u &&& 3).toNat + 1) && (((u + 1) &&& 3 != 0) || ((u &&& 3).toNat == 3 && ((u + 1) &&& 3).toNat == 0))) = true := by native_decide
  have t := List.all_eq_true.1 t u.toNat (List.mem_range.2 u.toNat_lt)
  rw [show u.toNat.toUInt8 = u from UInt8.ofNat_toNat] at t
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at t
  exact ⟨fun k => t.1.resolve_left k, fun k => t.2.resolve_left fun j => j k⟩

/-- **The change of size takes its time.** -/
theorem Rolled.late (R : Rolled r r') (h : Late r) (z : Aches r) : Late r' := by
  have big : (r 0x747).toNat ≤ 240 := by
    have t := (UInt8.le_iff_toNat_le.1 (within_le z.count))
    rwa [show (0xF0 : UInt8).toNat = 240 from rfl] at t
  cases R with
  | paused same => unfold Late; rw [same 0x747 (by decide), same 0x70B (by decide), same 0x70D (by decide), same 0x09 (by decide)]; exact h
  | runs p d s f m sd map left reads =>
    have cnt := count_down f m sd left
    have thru (i : UInt16) (hi : i ∈ ([0x70B, 0x70D, 0x09] : List UInt16)) : s i = p i := by
      refine (sd i (by revert i; decide)).trans ?_
      exact m.elim (fun m => m.2.same i (by revert i; decide) (by revert i; decide)) fun m => m.same i (by revert i; decide) (by revert i; decide)
    have nine : r' 0x09 = r 0x09 + 1 := (left.1.kept _ (by decide)).trans ((thru _ (by decide)).trans f.turn)
    have pic := left.1.pic
    unfold Shrink.Pic at pic
    rw [thru 0x70B (by decide), thru 0x70D (by decide), thru 0x09 (by decide), f.turn, f.same 0x70B (by decide) (by decide) (by decide), f.same 0x70D (by decide) (by decide) (by decide)] at pic
    obtain ⟨u1, u2⟩ := phase_up (r 0x09)
    right
    rcases pic with ⟨a, b⟩ | ⟨a, k, b, e⟩ | ⟨a, k, e⟩
    · refine .inr ⟨b, ?_⟩
      rcases h with h | ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · rw [a] at h; exact absurd h (by decide)
      · omega
    all_goals
      have h : 4 * (r 0x70D).toNat + (r 0x09 &&& 3).toNat + (r 0x747).toNat ≤ 244 := by
        rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact h
        · rw [a] at h; exact absurd h (by decide)
    · have := u1 k
      exact .inl ⟨b, by rw [nine, e]; omega⟩
    · have := u2 k
      rcases e with ⟨l, e, b⟩ | ⟨n9, _, b⟩
      · refine .inl ⟨b, ?_⟩
        have := UInt8.lt_iff_toNat_lt.1 l
        rw [show (9 : UInt8).toNat = 9 from rfl] at this
        rw [nine, e, UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [n9, show (9 : UInt8).toNat = 9 from rfl] at h
        exact .inr ⟨b, by omega⟩

/-- **What a frame adds**: the screen's edge pulls him in by a pixel only if he is a pixel left of it, and a wall adds one more. -/
theorem Rolled.far (R : Rolled r r') (z : Aches r) (eA : r' 0x0E = 0xA) (hw : w ≤ 65000) (W : Wide.Whole w r) (lo : 2048 ≤ placeR r) (hi : placeR r < far) :
    (r 0x70B = 0 → edge r' ≤ edge r + 896) ∧ (r 0x70B = 1 → edge r' ≤ edge r + 256) := by
  have G := fun z => R.gain eA z hw W lo
  unfold edge
  cases R with
  | paused same =>
    obtain ⟨a, _, b⟩ := Wide.dist_same (r := r) (r' := r') fun i hi => same i (by revert i; decide)
    rw [a, b]; constructor <;> intro _ <;> omega
  | runs p d s f m sd map left reads =>
    refine ⟨fun one => ?_, fun one => ?_⟩
    · rcases G one with g | g
      · split <;> split <;> omega
      · have g1 := g.1; have g2 := g.most
        split <;> split <;> omega
    have op : p 0x70B = 1 := (f.same 0x70B (by decide) (by decide) (by decide)).trans one
    have m : Play.Sizing p d := m.resolve_left fun k => by rw [k.1] at op; exact absurd op (by decide)
    obtain ⟨g, a, b, t, e, e'⟩ := front_wide hw W f
    have back := sized_back hw W f m
    have ps := same_place sd
    have pl := runs_place hw W f (.inr m)
    have most := ((left_aside left eA).near (by omega) (by omega)).1
    have C := Wide.sized_whole m g a b t
    obtain ⟨ds, ls, _⟩ := Wide.dist_same (r := d) (r' := s) fun i hi => sd i (by revert i; decide)
    have l : (hc r').L = (hc s).L := by simp only [Smb.Bound.SpeedLink.hc, Smb.Bound.SpeedLink.HC.L, left.1.kept 0x71A (by decide), left.1.kept 0x71C (by decide)]
    have e1 : Wide.dist r' = Push.px r' - (hc r').L.toNat := rfl
    have e2 : Wide.dist s = Push.px s - (hc s).L.toNat := rfl
    have x1 := px_place r'; have x2 := px_place s
    have sb := (left_aside left eA).sub
    rw [sb] at x1
    have d0 := C.shown.1
    rw [l] at e1
    have by1 := most.2
    split <;> split <;> omega

/-- While his size changes. -/
def Tight (n : Nat) (r r' : Ram) : Prop := r 0x70B = 1 → edge r' < 718720 + 128 * ((n : Int) - (255 - (r 0x747).toNat : Nat)) + 256 * (241 - (r 0x747).toNat : Nat)

/-- **`Short` lasts.** While his size changes he is a pixel in a frame further at most (`Tight`): left of pixel 3020 before charge 1416. -/
theorem Rolled.short (R : Rolled r r') (h : Short n r) (l : Late r) (z : Aches r) (eA : r' 0x0E = 0xA) (hw : w ≤ 65000) (W : Wide.Whole w r) (lo : 2048 ≤ placeR r) (hi : placeR r < far) :
    Short (n + 1) r' ∧ Tight n r r' := by
  have F := R.far z eA hw W lo hi
  have big : (r 0x747).toNat ≤ 240 := by
    have t := (UInt8.le_iff_toNat_le.1 (within_le z.count))
    rwa [show (0xF0 : UInt8).toNat = 240 from rfl] at t
  have tight : Tight n r r' := fun one => by
    have := F.2 one
    unfold Short at h
    rw [one, ite_eq_right (by decide)] at h
    omega
  refine ⟨?_, tight⟩
  cases R with
  | paused same =>
    have e : edge r' = edge r := by
      obtain ⟨a, _, b⟩ := Wide.dist_same (r := r) (r' := r') fun i hi => same i (by revert i; decide)
      unfold edge; rw [a, b]
    unfold Short at h ⊢
    rw [e, same 0x747 (by decide), same 0x70B (by decide)]
    generalize (if r 0x70B = 0 then (640 * (204 - (r 0x747).toNat : Nat) : Int) else 0) = x at h ⊢
    omega
  | runs p d s f m sd map left reads =>
    have cnt := count_down f m sd left
    rcases z.size with one | one
    · -- a frame that moves him
      have v : (r 0x747).toNat ≤ 204 := by
        rcases l with l | ⟨l, _⟩ | ⟨_, l⟩
        · omega
        · rw [one] at l; exact absurd l (by decide)
        · exact l
      have s0 : s 0x70B = 0 := (sd _ (by decide)).trans ((m.elim (fun m => m.2.same _ (by decide) (by decide)) fun m => m.same _ (by decide) (by decide)).trans ((f.same 0x70B (by decide) (by decide) (by decide)).trans one))
      have o' : r' 0x70B = 0 := by
        have pic := left.1.pic
        unfold Shrink.Pic at pic
        rcases pic with ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _⟩
        · exact b
        all_goals rw [s0] at a; exact absurd a (by decide)
      have := F.1 one
      unfold Short at h ⊢
      rw [one, ite_eq_left rfl] at h
      rw [o', ite_eq_left rfl]
      omega
    · have := tight one
      unfold Short
      split <;> omega

/-- **One tick while he is hurt and his routine runs**, at any size, `$70B` = 0 or 1, wherever he is on the screen. -/
theorem poise_tick {A : Area} (hA : A.fitsClock = true) (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (z : Aches c.p.ram) (hw : w ≤ 65000) (W : Wide.Whole w c.p.ram) (land : c.p.ram 0x74E ≠ 0) (P : Poise K n c.p.ram) (E : Edged c.p.ram) (hl : Hills c.p.ram) (lo : 2048 ≤ placeR c.p.ram) (hi : placeR c.p.ram < far)
    (wall : c.p.ram 0x70B = 1 → placeR c.p.ram < pushed)
    (ways : ∀ q : Ram, (∀ a ∈ blocks, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → 256 * ((hc c.p.ram).L.toNat : Int) ≤ placeR q → Overhead q ∧ Soled q) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ c'.p.ram 0x791 = c.p.ram 0x791 ∧
      (c'.p.ram 0x0E = 0xA → Edged c'.p.ram ∧ (Late c.p.ram → Late c'.p.ram ∧ (Short n c.p.ram → Short (n + 1) c'.p.ram ∧ Tight n c.p.ram c'.p.ram)) ∧
        ∃ d ≤ 2, Poise (K + d) (n + 1) c'.p.ram ∧ (Unstuck c'.p.ram ∨ Paused c.p.ram c'.p.ram) ∧ (d = 0 ∨ c.p.ram 0x70B = 1 ∧ placeR c.p.ram < placeR c'.p.ram)) := by
  have x := Area.rolls hA he t h0 h100 z hw W ways
  refine ⟨x.1, fun m c' y => have ⟨one, e⟩ := x.2 m c' y; ⟨one, e.ram.2.stomps, fun eA => ?_⟩⟩
  obtain ⟨d, l, Q, u, k⟩ := e.ram.2.poise eA z.task hw W land P E hl lo hi wall
  exact ⟨e.ram.2.edged E Q.perch.page eA hw W hl hi, fun l => ⟨e.ram.2.late l z, fun h => e.ram.2.short h l z eA hw W lo hi⟩, d, l, Q, u, k⟩

#print axioms Area.rolls
#print axioms poise_tick
end Smb.Level.Surface.Perched
