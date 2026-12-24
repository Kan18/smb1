import Smb.Level.Play.Drift
import Smb.Level.Play.Frames
import Smb.Level.Play.Stretch
import Smb.Level.Play.Route

/-!
# A goomba on a solid tile stays in its row

`RunNormalEnemies` (`$C8E0` to `$D6D5`) for slot `k` with a goomba in state 0 (it walks) or 4 (flat), on the screen's page, `$CF+k` = `y`. Of the map its turn reads one tile for the height, the one
at (8, 24) from its place: `tileUnder`. If that is solid the goomba falls no pixel and is not set on another row: `Area.foe_row` says that behind its turn it is in the same row and in state 0 or 4,
or it is defeated, or its slot is empty. Whatever Mario does to it, a stomp among it, does not lift it.

Nothing here is about one level. The height, the solid tiles `T` and the area are parameters, and `RowChecks` is what is to be run for them. The turn may do anything to Mario and to the rest of the RAM
but for the cells `mates` (the heights of the other enemies).
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- Its height on the screen, and the height's page. -/
def Foe.top (k : Foe) : UInt16 := 0xCF + k.val.toUInt16
def Foe.sheet (k : Foe) : UInt16 := 0xB6 + k.val.toUInt16

def Known (l : Cells) (r : Ram) : Prop := ∀ d ∈ l, d.2.mem (r d.1) = true

/-- **A goomba in the row of the height `y`**, walking or flat. -/
def rowOn (k : Foe) (y : UInt8) : Cells :=
  [(k.on, .set [1]), (k.kind, .set [6]), (k.state, .set [0, 4]), (k.speed, .set [8, 0xF8]), (k.top, .set [y]), (k.sheet, .set [1])]
/-- An empty slot, and a defeated goomba. -/
def offFoe (k : Foe) : Cells := [(k.on, .set [0])]
def deadFoe (k : Foe) : Cells := [(k.on, .set [1]), (k.kind, .set [0, 1, 6]), (k.state, .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27])]

/-! ## The tile under it -/

/-- The column of the block buffer, from the page and the pixel of its place. -/
def columnOf (p x : UInt8) : Nat := ((p &&& 1).toNat * 256 + x.toNat + 8) / 16 % 32
/-- The cell of the block buffer in that column, 24 pixels below the height `y`. -/
def cellOf (y : UInt8) (c : Nat) : UInt16 := ((if c < 16 then 0x500 else 0x5D0) + ((y.toNat + 24) / 16 * 16 - 32) + c % 16 : Nat).toUInt16
/-- **The cell that `ChkUnderEnemy` reads.** -/
def tileUnder (k : Foe) (y : UInt8) (r : Ram) : UInt16 := cellOf y (columnOf (r k.page) (r k.pixel))

/-- The places over one column. -/
structure Berth where
  odd : Bool
  pixel : Nat
  width : Nat
  column : Nat
def Berth.cells (b : Berth) (k : Foe) : Cells := [(k.page, bytes fun p => (p &&& 1 == 1) == b.odd), (k.pixel, .set ((List.range b.width).map fun i => (b.pixel + i).toUInt8))]
def berths : List Berth := (List.range 32).flatMap fun c =>
  if c % 16 = 0 then [⟨c / 16 == 1, 0, 8, c⟩, ⟨c / 16 == 0, 0xF8, 8, c⟩] else [⟨c / 16 == 1, 16 * (c % 16) - 8, 16, c⟩]

theorem berths_all : ((List.range 256).all fun p => (List.range 256).all fun x => berths.any fun b =>
    b.odd == (p.toUInt8 &&& 1 == 1) && decide (b.pixel ≤ x) && decide (x < b.pixel + b.width) && b.column == columnOf p.toUInt8 x.toUInt8) = true := by native_decide

theorem berth_of (k : Foe) (r : Ram) : ∃ b ∈ berths, Known (b.cells k) r ∧ b.column = columnOf (r k.page) (r k.pixel) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 berths_all _ (List.mem_range.2 (r k.page).toNat_lt)) _ (List.mem_range.2 (r k.pixel).toNat_lt)
  obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
  rw [show (r k.page).toNat.toUInt8 = r k.page from UInt8.ofNat_toNat, show (r k.pixel).toNat.toUInt8 = r k.pixel from UInt8.ofNat_toNat] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨b, hb, fun d hd => ?_, h4⟩
  simp only [Berth.cells, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact mem_bytes.2 (by simp [h1])
  · simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
    exact ⟨(r k.pixel).toNat - b.pixel, by omega, by rw [show b.pixel + ((r k.pixel).toNat - b.pixel) = (r k.pixel).toNat by omega]; exact UInt8.ofNat_toNat⟩

/-! ## The checks -/

/-- All but `kept`. -/
def keepAll (kept : List UInt16) : List (UInt16 × UInt16) := ((List.range 0x800).map Nat.toUInt16).filterMap fun a => if kept.contains a then none else some (a, a)

theorem keepAll_out {kept : List UInt16} {a : UInt16} (h : a ∈ kept) : inRanges (keepAll kept) a = false := by
  rw [Bool.eq_false_iff]
  intro e
  simp only [inRanges, keepAll, List.any_eq_true, List.mem_filterMap, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨p, ⟨b, _, hb⟩, h1, h2⟩ := e
  split at hb
  · cases hb
  · rename_i hk
    obtain rfl := Option.some.inj hb
    have : b = a := UInt16.le_antisymm h1 h2
    subst this
    exact hk (by simpa using h)

/-- A stretch of slot `k`'s turn: `tl` holds at both ends, the cells `kept` stay, and one of `posts` holds behind it. -/
def Area.stepsOk (A : Area) (hints : String) (k : Foe) (tl : Cells) (pc e : UInt16) (kept : List UInt16) (pre : Cells) (posts : List Cells) : Bool :=
  kept.all (· < 0x800) && A.familiesOk hints (.set [k.x]) pc e 0xF7 [⟨keepAll kept, [⟨sorted (pre ++ tl), posts.map (· ++ tl)⟩]⟩]

/-- In slot `k`'s turn. -/
structure Area.Turn (A : Area) (k : Foe) (tl : Cells) (pc : UInt16) (c : Plan.Core) : Prop where
  here : At pc 0xF7 c
  flags : c.p.regs.p &&& 0x3C = 0x24
  slot : c.p.regs.x = k.x
  mem : A.Mem c.p.ram
  tail : Known tl c.p.ram

theorem Known.app {l l' : Cells} {r : Ram} (h : Known l r) (h' : Known l' r) : Known (l ++ l') r := fun d hd => (List.mem_append.1 hd).elim (h d) (h' d)

theorem Area.steps {A : Area} {hints : String} {k : Foe} {tl : Cells} {pc e : UInt16} {kept : List UInt16} {pre : Cells} {posts : List Cells}
    (hp : A.stepsOk hints k tl pc e kept pre posts = true) {c : Plan.Core} (T : A.Turn k tl pc c) (h : Known pre c.p.ram) :
    Thru A.spec V c fun c' => A.Turn k tl e c' ∧ (∃ l ∈ posts, Known l c'.p.ram) ∧ ∀ a ∈ kept, c'.p.ram a = c.p.ram a := by
  simp only [Area.stepsOk, Bool.and_eq_true] at hp
  obtain ⟨low, hp⟩ := hp
  have hw : ∀ a ∈ kept, inRanges (keepAll kept) a = false := fun a ha => keepAll_out ha
  generalize keepAll kept = w at hp hw
  refine (Area.did hp (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) T.here T.flags (by simp [VS.mem, T.slot]) (fun d hd => (h.app T.tail) d (mem_sorted hd)) T.mem).mono ?_
  rintro c' ⟨a, x, l, hl, post⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact ⟨⟨a.here, a.flags, by simpa [VS.mem] using x, a.mem, fun d hd => post d (List.mem_append_right _ hd)⟩, ⟨l', hl', fun d hd => post d (List.mem_append_left _ hd)⟩,
    fun i hi => a.same i (of_decide_eq_true (List.all_eq_true.1 low i hi)) (hw i hi)⟩

/-- The cells that say where it is, and the row of tiles under it. -/
def standing (k : Foe) (y : UInt8) : List UInt16 := [k.page, k.pixel] ++ (List.range 32).map (cellOf y)

/-- **What is to be checked** for an area, a slot, a height and the solid tiles `T`. -/
structure RowChecks (A : Area) (k : Foe) (y : UInt8) (T : List UInt8) (tl : Cells) (mates : List UInt16) : Prop where
  /-- `$C8E0` to `$C8F1`: it is drawn, and its box is made. -/
  draw : ∃ h, A.stepsOk h k tl 0xC8E0 0xC8F1 (mates ++ standing k y) (rowOn k y) [rowOn k y] = true
  /-- To `$C8F7`: the tile under it and at its sides, and the other enemies. -/
  floor : ∀ b ∈ berths, ∀ t ∈ T, ∃ h, A.stepsOk h k tl 0xC8F1 0xC8F7 mates (rowOn k y ++ (b.cells k ++ [(cellOf y b.column, .set [t])])) [rowOn k y, deadFoe k] = true
  /-- To `$C8FA`: Mario. -/
  touch : ∀ q ∈ [rowOn k y, deadFoe k], ∃ h, A.stepsOk h k tl 0xC8F7 0xC8FA mates q [rowOn k y, deadFoe k] = true
  /-- To `$D6D5`: it moves, or is erased. -/
  move : ∀ q ∈ [rowOn k y, deadFoe k], ∃ h, A.stepsOk h k tl 0xC8FA 0xD6D5 mates q [rowOn k y, deadFoe k, offFoe k] = true

/-- In its row, defeated, or gone. -/
def InRow (k : Foe) (y : UInt8) (r : Ram) : Prop := ∃ q ∈ [rowOn k y, deadFoe k, offFoe k], Known q r

/-- **A goomba with a solid tile under it stays in its row through its own turn.** -/
theorem Area.foe_row {A : Area} {k : Foe} {y : UInt8} {T : List UInt8} {tl : Cells} {mates : List UInt16} (C : RowChecks A k y T tl mates) {c : Plan.Core}
    (h : A.Turn k tl 0xC8E0 c) (g : Known (rowOn k y) c.p.ram) (solid : c.p.ram (tileUnder k y c.p.ram) ∈ T) :
    Thru A.spec V c fun c' => A.Turn k tl 0xD6D5 c' ∧ InRow k y c'.p.ram ∧ ∀ a ∈ mates, c'.p.ram a = c.p.ram a := by
  obtain ⟨_, h1⟩ := C.draw
  refine (Area.steps h1 h g).bind fun c1 ⟨t1, ⟨q1, hq1, g1⟩, e1⟩ => ?_
  obtain rfl := List.mem_singleton.1 hq1
  have at_ (a : UInt16) (ha : a ∈ standing k y) : c1.p.ram a = c.p.ram a := e1 a (List.mem_append_right _ ha)
  obtain ⟨b, hb, w, col⟩ := berth_of k c1.p.ram
  have cb : b.column < 32 := by rw [col]; exact Nat.mod_lt _ (by decide)
  have tile : c1.p.ram (cellOf y b.column) = c.p.ram (tileUnder k y c.p.ram) := by
    rw [at_ _ (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 cb, rfl⟩)), col, at_ k.page (by simp [standing]), at_ k.pixel (by simp [standing])]; rfl
  obtain ⟨_, h2⟩ := C.floor b hb _ solid
  refine (Area.steps h2 t1 (g1.app (w.app fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, tile]))).bind fun c2 ⟨t2, ⟨q2, hq2, g2⟩, e2⟩ => ?_
  obtain ⟨_, h3⟩ := C.touch q2 hq2
  refine (Area.steps h3 t2 g2).bind fun c3 ⟨t3, ⟨q3, hq3, g3⟩, e3⟩ => ?_
  obtain ⟨_, h4⟩ := C.move q3 hq3
  exact (Area.steps h4 t3 g3).mono fun c4 ⟨t4, k4, e4⟩ => ⟨t4, k4, fun a ha => ((e4 a ha).trans (e3 a ha)).trans ((e2 a ha).trans (e1 a (List.mem_append_left _ ha)))⟩

#print axioms Area.foe_row
end Smb.Level.Play
