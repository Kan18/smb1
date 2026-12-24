import Smb.Level.Surface.HitPathCut
import Smb.Level.Surface.Last
import Smb.Level.Room.CalmDown

/-!
# From the touch of the pole to the end of the climbing code

`grabJ`: one cut from `$DE47` (`FlagpoleCollision`, `$0E` is not 5) through `PutPlayerOnVine` to its `rts` at `$DEBC`. Three things are read off three sets of runs over the same
stretch: how he hangs on the pole (`hang_ok`), that the scroll lock goes up by one (`lock_ok`), and that his height and its row are written down (`high_ok`).
The low byte `$06` of the column's address in the block buffer is told to the check (`col`), and is not 0, so his page stays.
-/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- `Area.did` with the end still among the places not visited before (`did_at` for any area). -/
theorem reached {A : Area} {hints : String} {x : VS} {pc end_ : UInt16} {s : UInt8} {fam : List Family}
    (hp : A.familiesOk hints x pc end_ s fam = true) {F : Family} (hF : F ∈ fam) {q : Case} (hq : q ∈ F.cases) {c : Plan.Core} (h : At pc s c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (hx : x.mem c.p.regs.x = true) (hpre : ∀ d ∈ q.pre, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) :
    Thru A.spec (end_ :: V) c fun c' => A.Across end_ s F.writes c.p.ram c' ∧ ∃ l ∈ q.posts, Has l c'.p.ram := by
  simp only [Area.familiesOk, Bool.and_eq_true] at hp
  obtain ⟨hl, hp⟩ := hp
  have hp := List.all_eq_true.1 (List.all_eq_true.1 hp F hF) q hq
  simp only [Area.caseFits, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize build _ _ _ _ _ _ _ _ = ps at hp
  obtain ⟨⟨hall, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem, List.mem_range, Bool.or_eq_true] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent
  have hk := (checked_of_procOk (allOk_at hall (ps.size - 1) (by omega) (by omega))).keeps
  have hold : Holds (fun _ => true) A.G c.p.ram { extEntry pc s with x := x, cells := q.pre } c.p :=
    ⟨h.pc, h.sp, rfl, hx, rfl, flags_mem _ hf, h.i, h.bad, hpre, m.glob, fun _ _ => rfl⟩
  refine (calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨y, hy, hh, hr⟩ | ⟨y, hy, _⟩⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, l, hl', h5⟩ := hex y hy
    refine ⟨⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      ⟨(env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn)⟩, fun a ha hw => ?_⟩,
      l, hl', fun d hd => VS.sub_sound (h5 d hd) (known_mem hh d.1)⟩
    have := hsv a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, hw] at this
    exact hh.frame a (this.resolve_left (by decide))
  · rw [hab] at hy; exact absurd hy List.not_mem_nil

/-! ## The stretch -/

def grabHints : String := headHints ++ "\ntrack 713\ntrack 70f\ntrack 723\ntrack 86\nsplitcb 33 de88 debc 1 2\n"
/-- What the climbing code writes; `$6D` is not among it. -/
def grabW : List (UInt16 × UInt16) := [(0, 0), (0x0E, 0x13), (0x1D, 0x1D), (0x33, 0x33), (0x57, 0x57), (0x86, 0x86), (0xFC, 0xFC), (0x10F, 0x10F), (0x1F4, 0x1F5),
  (0x705, 0x705), (0x70F, 0x70F), (0x713, 0x713), (0x723, 0x723)]
/-- His pixel in the page behind the grab, from the column's address and the way he faces (`ClimbXPosAdder`). -/
def pixelAt (col : UInt8) (left : Bool) : UInt8 := (col <<< 4) + (if left then 0x07 else 0xF9)
/-- The row of the score: the last of `$18`, `$22`, `$50`, `$68`, `$90` that is not below his height. -/
def scoreRow (y : UInt8) : UInt8 := if 0x90 ≤ y then 4 else if 0x68 ≤ y then 3 else if 0x50 ≤ y then 2 else if 0x22 ≤ y then 1 else 0
def hangC : Cells := [(0x0E, .set [4]), (0x1D, .set [3]), (0x57, .set [0]), (0x705, .set [0]), (0x713, .set [0x40])]
/-- `$0E` in front; 3 because the check does not know that no pipe is near the pole. -/
def modes : VS := .set [3, 8, 9, 0xA, 0xB, 0xC]
/-- The tile's column in front. -/
def colC (col : UInt8) : Cells := [(6, .set [col])]

def hangFam (col : UInt8) : List Family := [⟨grabW, [⟨colC col ++ [(0x0E, modes)],
  [(0x33, .set [1]) :: (0x86, .set [pixelAt col false]) :: hangC, (0x33, .set [2]) :: (0x86, .set [pixelAt col true]) :: hangC]⟩]⟩]
def lockFam (col : UInt8) : List Family := [⟨grabW, (List.range 256).map fun n => ⟨colC col ++ [(0x0E, modes), (0x723, .set [n.toUInt8])], [[(0x723, .set [n.toUInt8 + 1])]]⟩⟩]
def highFam (col : UInt8) : List Family := [⟨grabW, (List.range 256).map fun n => ⟨colC col ++ [(0x0E, modes), (0xCE, .set [n.toUInt8])],
  [[(0x70F, .set [n.toUInt8]), (0x10F, .set [scoreRow n.toUInt8])]]⟩⟩]

/-! ## The cut -/

def tiles : VS := .set [0x24, 0x25]

/-- **From the touch of the pole to the end of the climbing code.** The column that was looked up is at `hi * 256 + col` in the block buffer. -/
structure Took (hi col : UInt8) (r r' : Ram) : Prop where
  mode : modes.mem (r 0x0E) = true
  /-- The last lookup of a tile: its column, and what was found (`$03`). -/
  column : r 6 = col ∧ r 7 = hi
  tile : r 3 = 0x24 ∨ r 3 = 0x25
  screen : r 0xB5 = 1
  on : r' 0x0E = 4
  climbs : r' 0x1D = 3
  speed : r' 0x57 = 0
  force : r' 0x705 = 0
  score : r' 0x713 = 0x40
  /-- The side he hangs on, and his pixel. -/
  side : r' 0x33 = 1 ∧ r' 0x86 = pixelAt col false ∨ r' 0x33 = 2 ∧ r' 0x86 = pixelAt col true
  lock : r' 0x723 = r 0x723 + 1
  height : r' 0x70F = r 0xCE ∧ r' 0x10F = scoreRow (r 0xCE)
  same : ∀ a, a < 0x800 → inRanges grabW a = false → r' a = r a

def tookNew (col : UInt8) : Cells := hangC ++ [(0x33, .set [1, 2]), (0x86, .set [pixelAt col false, pixelAt col true])]
def takeReq (hi col : UInt8) : Cells := [(6, .set [col]), (7, .set [hi]), (0x0E, modes), (0xB5, .set [1]), (3, tiles)]
def takeCut (g : Global) (hi col : UInt8) : Cut where
  pc := 0xDE47
  pre b := b.s == 0xF5 && b.p.sub (.set flags) && low b && (takeReq hi col).all fun d => (known g b d.1).sub d.2
  after b := [pastBox b 0xDEBC grabW (tookNew col)]

theorem two {v a b : UInt8} (h : (VS.set [a, b]).mem v = true) : v = a ∨ v = b := by simpa [VS.mem] using h
theorem byte_mem (u : UInt8) : (VS.set [u.toNat.toUInt8]).mem u = true := by simp [VS.mem]
theorem hasNil {r : Ram} : Has [] r := fun _ h => absurd h List.not_mem_nil
theorem hasCons {d : UInt16 × VS} {l : Cells} {r : Ram} (h : d.2.mem (r d.1) = true) (k : Has l r) : Has (d :: l) r := List.forall_mem_cons.2 ⟨h, k⟩
theorem in256 (u : UInt8) : u.toNat ∈ List.range 256 := List.mem_range.2 u.toNat_lt

theorem took {A : Area} {col : UInt8} (h1 : A.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 (hangFam col) = true)
    (h2 : A.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 (lockFam col) = true) (h3 : A.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 (highFam col) = true)
    {c : Plan.Core} (h : At 0xDE47 0xF5 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) (e6 : c.p.ram 6 = col) (e : modes.mem (c.p.ram 0x0E) = true) :
    Thru A.spec V c fun c' => A.Across 0xDEBC 0xF5 grabW c.p.ram c' ∧ (∃ l ∈ [(0x33, VS.set [1]) :: (0x86, VS.set [pixelAt col false]) :: hangC,
        (0x33, VS.set [2]) :: (0x86, VS.set [pixelAt col true]) :: hangC], Has l c'.p.ram) ∧
      c'.p.ram 0x723 = c.p.ram 0x723 + 1 ∧ c'.p.ram 0x70F = c.p.ram 0xCE ∧ c'.p.ram 0x10F = scoreRow (c.p.ram 0xCE) := by
  have p6 : (VS.set [col]).mem (c.p.ram 6) = true := by simp [VS.mem, e6]
  have a := reached h1 (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) h hf rfl
    (hasCons p6 (hasCons e hasNil)) m
  have b := reached h2 (List.mem_singleton.2 rfl) (List.mem_map.2 ⟨_, in256 (c.p.ram 0x723), rfl⟩) h hf rfl
    (hasCons p6 (hasCons e (hasCons (byte_mem _) hasNil))) m
  have d := reached h3 (List.mem_singleton.2 rfl) (List.mem_map.2 ⟨_, in256 (c.p.ram 0xCE), rfl⟩) h hf rfl
    (hasCons p6 (hasCons e (hasCons (byte_mem _) hasNil))) m
  have x := Thru.both (b := 0xDEBC) a (Thru.both (b := 0xDEBC) b d List.mem_cons_self (fun _ q => q.1.here.pc) fun _ q => q.1.here.pc)
    List.mem_cons_self (fun _ q => q.1.here.pc) fun _ q => q.1.1.here.pc
  refine (x.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨a, l, hl, hp⟩, ⟨_, l2, hl2, q⟩, _, l3, hl3, k⟩
  obtain rfl := List.mem_singleton.1 hl2
  obtain rfl := List.mem_singleton.1 hl3
  refine ⟨a, ⟨l, hl, hp⟩, ?_, ?_, ?_⟩
  · simpa [VS.mem] using q _ (List.mem_singleton.2 rfl)
  · simpa [VS.mem] using k (0x70F, _) List.mem_cons_self
  · simpa [VS.mem] using k (0x10F, _) (List.mem_cons_of_mem _ List.mem_cons_self)

def takeJoint (A : Area) (hi col : UInt8) (h1 : A.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 (hangFam col) = true)
    (h2 : A.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 (lockFam col) = true) (h3 : A.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 (highFam col) = true) : Joint A where
  cut := takeCut A.G hi col
  eff := Took hi col
  need := fun _ => True
  sound := by
    intro b c hpc hpre f _
    have hh := f.hold
    simp only [takeCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨p1, p2⟩, p3⟩, p5⟩ := hpre
    have R {d : UInt16 × VS} (hd : d ∈ takeReq hi col) : d.2.mem (c.p.ram d.1) = true := VS.sub_sound (p5 d hd) (known_mem hh d.1)
    have e6 : c.p.ram 6 = col := by simpa [VS.mem] using R (d := (6, .set [col])) (by simp [takeReq])
    have e7 : c.p.ram 7 = hi := by simpa [VS.mem] using R (d := (7, .set [hi])) (by simp [takeReq])
    have eE := R (d := (0x0E, modes)) (by simp [takeReq])
    have eB : c.p.ram 0xB5 = 1 := by simpa [VS.mem] using R (d := (0xB5, .set [1])) (by simp [takeReq])
    have e3 := R (d := (3, tiles)) (by simp [takeReq])
    refine (took h1 h2 h3 ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans p1⟩ (mem_flags _ (VS.sub_sound p2 hh.p)) f.mem e6 eE).mono ?_
    rintro c2 ⟨a, ⟨l, hl, hp⟩, k1, k2, k3⟩
    have hang : ∀ d ∈ hangC, d.2.mem (c2.p.ram d.1) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact fun d hd => hp d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
    have side : c2.p.ram 0x33 = 1 ∧ c2.p.ram 0x86 = pixelAt col false ∨ c2.p.ram 0x33 = 2 ∧ c2.p.ram 0x86 = pixelAt col true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact .inl ⟨by simpa [VS.mem] using hp (0x33, _) List.mem_cons_self, by simpa [VS.mem] using hp (0x86, _) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · exact .inr ⟨by simpa [VS.mem] using hp (0x33, _) List.mem_cons_self, by simpa [VS.mem] using hp (0x86, _) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have H {a : UInt16} {v : UInt8} (h : (a, VS.set [v]) ∈ hangC) : c2.p.ram a = v := by simpa [VS.mem] using hang _ h
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f p1 p3 a (new := tookNew col) fun d hd => ?_⟩,
      ⟨eE, ⟨e6, e7⟩, two e3, eB, H (by simp [hangC]), H (by simp [hangC]), H (by simp [hangC]), H (by simp [hangC]), H (by simp [hangC]), side, k1, ⟨k2, k3⟩, a.same⟩,
      fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact hang d hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rcases side with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [VS.mem, e]
      · rcases side with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [VS.mem, e]

/-! ## In 1-1: column 6 -/

theorem hang_ok : last.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 (hangFam 6) = true := by native_decide
theorem lock_ok : last.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 (lockFam 6) = true := by native_decide
theorem high_ok : last.familiesOk grabHints .top 0xDE47 0xDEBC 0xF5 (highFam 6) = true := by native_decide
def grabJ : Joint last := takeJoint last 5 6 hang_ok lock_ok high_ok

#print axioms takeJoint
end Smb.Level.Surface.Grab
