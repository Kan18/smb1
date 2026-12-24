import Smb.Level.InsRmw
import Smb.Level.Size
import Smb.Level.Play.Normal
import Smb.Sum.Stages

/-!
# The cuts for frames in which Mario grows, is hurt or dies, with their proofs

`pauseJoint`, `tickJoint` and `incJoint` are the timers at the head of a frame, `animJoint` is one step of the change of
size, `hitJoint` is `SetPRout`, which starts every interruption. `moveJointAt` is the movement for the other values of `$0E`
that run his routine, and `sizeJoint` is that routine while his size changes. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Sim.Reader (nxt upd upd_same upd_other nz_4)

/-! ## Writes that the memory condition allows -/

/-- The cells of `l` can take the values given: the condition's sets have them, and no relation reads the cells. -/
def Area.puts (A : Area) (l : Cells) : Bool :=
  l.all fun d => d.2.sub (gAt A.G d.1) && !K.contains d.1 && A.rels.all fun r => !r.cells.contains d.1

theorem Area.Mem.put {A : Area} (hl : A.limitsOk = true) {l : Cells} (hf : A.puts l = true) {r r' : Ram} (m : A.Mem r)
    (hv : ∀ d ∈ l, d.2.mem (r' d.1) = true) (h : ∀ a, a ∉ l.map (·.1) → r' a = r a) : A.Mem r' := by
  simp only [Area.puts, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true, List.contains_eq_mem,
    decide_eq_false_iff_not] at hf
  refine ⟨(env hl).keep _ _ (fun a ha => h a fun hm => ?_) m.base, fun a => ?_, fun n hn => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    exact (hf d hd).1.2 ha
  · by_cases ha : a ∈ l.map (·.1)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      exact VS.sub_sound (hf d hd).1.1 (hv d hd)
    · rw [h a ha]; exact m.glob a
  · refine relOk_congr (fun a ha => h a fun hm => ?_) (m.rel n hn)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    have := (hf d hd).2 n hn
    rw [getElem!_pos A.rels n hn] at ha
    exact this ha

/-- One write. -/
theorem Area.Mem.put1 {A : Area} (hl : A.limitsOk = true) {l : Cells} (hf : A.puts l = true) {r : Ram} (m : A.Mem r) {a : UInt16} {v : VS}
    (ha : (a, v) ∈ l) {u : UInt8} (hu : v.mem u = true) : A.Mem (upd r a u) := by
  have h1 : A.puts [(a, v)] = true := by
    simp only [Area.puts, List.all_eq_true] at hf ⊢
    intro d hd; rw [List.mem_singleton.1 hd]; exact hf _ ha
  refine m.put hl h1 (fun d hd => ?_) fun i hi => upd_other _ _ _ _ (by simpa using hi)
  rw [List.mem_singleton.1 hd]; show v.mem (upd r a u a) = true; rw [upd_same]; exact hu

theorem put_cells {l : Cells} {a : UInt16} {v : VS} {r r' : Ram} (h : ∀ d ∈ l, d.1 ≠ a → d.2.mem (r d.1) = true)
    (hs : ∀ i ∈ l.map (·.1), i ≠ a → r' i = r i) (hv : v.mem (r' a) = true) : ∀ d ∈ putC l a v, d.2.mem (r' d.1) = true := by
  intro d hd
  rcases mem_set hd with rfl | hd
  · exact hv
  · obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
    have hn : d.1 ≠ a := by simpa using hn
    rw [hs _ (List.mem_map.2 ⟨d, hd, rfl⟩) hn]; exact h d hd hn

theorem mapVS_mem {g : Global} {b : Box} {a : UInt16} {f : UInt8 → UInt8} {u : UInt8} (h : (known g b a).mem u = true) :
    (mapVS g b a f).mem (f u) = true := by
  unfold mapVS
  revert h
  cases known g b a with
  | top => intro _; rfl
  | set l => intro h; simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at h ⊢; exact List.mem_map.2 ⟨u, h, rfl⟩

/-- The start of such a stretch, for `Scroll.one`. -/
theorem is_at {A : Area} {x : Box} {c : Plan.Core} (f : A.Fit x c) {pc : UInt16} (h : x.pc = pc) :
    Scroll.Is c.p.prg ⟨pc, c.p.regs.a, c.p.regs.x, c.p.regs.y, c.p.regs.s, c.p.regs.p⟩ c.p.ram c := by
  refine ⟨?_, rfl, rfl, f.hold.bad, f.ctrl⟩
  have e1 : c.p.regs.pc = pc := f.hold.pc.trans h
  generalize c.p.regs = g at e1
  obtain ⟨_, _, _, _, _, _⟩ := g
  simp only at e1; subst e1; rfl

def stageCode : List (UInt16 × UInt8) :=
  [(0x80F6, 0xAD), (0x80F7, 0x47), (0x80F8, 7), (0x80F9, 0xF0), (0x80FA, 5), (0x80FB, 0xCE), (0x80FC, 0x47), (0x80FD, 7),
   (0x80FE, 0xD0), (0x80FF, 0x19), (0x8119, 0xE6), (0x811A, 9),
   (0xF0B0, 0xAC), (0xF0B1, 0x0D), (0xF0B2, 7), (0xF0B3, 0xA5), (0xF0B4, 9), (0xF0B5, 0x29), (0xF0B6, 3), (0xF0B7, 0xD0), (0xF0B8, 0x0D),
   (0xF0B9, 0xC8), (0xF0BA, 0xC0), (0xF0BB, 0x0A), (0xF0BC, 0x90), (0xF0BD, 5), (0xF0BE, 0xA0), (0xF0BF, 0), (0xF0C0, 0x8C),
   (0xF0C1, 0x0B), (0xF0C2, 7), (0xF0C3, 0x8C), (0xF0C4, 0x0D), (0xF0C5, 7),
   (0xD948, 0x85), (0xD949, 0x0E), (0xD94A, 0x84), (0xD94B, 0x1D), (0xD94C, 0xA0), (0xD94D, 0xFF), (0xD94E, 0x8C), (0xD94F, 0x47), (0xD950, 7),
   (0xD951, 0xC8), (0xD952, 0x8C), (0xD953, 0x75), (0xD954, 7)]

theorem rom_stageCode : stageCode.all (fun q => Slice.rom q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide

theorem stage_byte {s : Plain} (hc : Code Slice.rom s) {a : UInt16} {v : UInt8} (h : stageCode.contains (a, v) = true) :
    s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 rom_stageCode _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

theorem rom_at (a : UInt16) (h : 0x8000 ≤ a ∧ a ≤ 0xFFF0 ∧ a ≠ 0x90CC) : Ins.Rom a := ⟨h.1, h.2.1, h.2.2⟩

/-! ## The pause test -/

/-- Nothing happens; there is one box for each value of the flag. -/
def pauseJoint (A : Area) (hl : A.limitsOk = true) : Joint A where
  cut := pauseCut A.G
  eff r r' := r' = r
  sound := by
    intro x c _ hpre f _
    refine Thru.here f.hold.bad (f.mem.quiet hl) ⟨?_, rfl, fun _ _ => rfl⟩
    have k := known_mem f.hold 0x776
    simp only [pauseCut] at hpre ⊢
    revert hpre k
    cases known A.G x 0x776 with
    | top => intro h; cases h
    | set l =>
      intro _ k
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at k
      refine ⟨_, List.mem_map.2 ⟨_, k, rfl⟩, f.code, f.ctrl, { f.hold with cells := ?_ }, f.mem⟩
      exact put_cells (fun d hd _ => f.hold.cells d hd) (fun _ _ _ => rfl) (by simp [VS.mem])

/-! ## The timers -/

/-- `$747` goes down and the frame counter up. -/
def Tocked (r r' : Ram) : Prop :=
  2 ≤ r 0x747 ∧ r' 0x747 = r 0x747 - 1 ∧ r' 0x09 = r 0x09 + 1 ∧ ∀ a, a ≠ 0x747 → a ≠ 0x09 → r' a = r a

/-- The frame counter goes up. -/
def Counted (r r' : Ram) : Prop := r' 0x09 = r 0x09 + 1 ∧ ∀ a, a ≠ 0x09 → r' a = r a

def tockCells : Cells := [(0x747, .top), (0x09, .top)]

open Ins Scroll in
def tickJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts tockCells = true) : Joint A where
  cut := tickCut A.G
  eff := Tocked
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [tickCut, Bool.and_eq_true] at hpre
    obtain ⟨⟨hpf, hlow⟩, h2⟩ := hpre
    have two : 2 ≤ c.p.ram 0x747 := by
      have k := known_mem hh 0x747
      revert h2 k
      cases known A.G x 0x747 with
      | top => intro h; cases h
      | set l => intro h k; simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at k; exact of_decide_eq_true (List.all_eq_true.1 h _ k)
    have B {a v} (h : stageCode.contains (a, v) = true) := stage_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpf hh.p)
    have q0 := f.mem.quiet hl
    have is0 := is_at f hpc
    simp only [tickCut] at is0
    revert is0
    generalize c.p.regs.a = a0
    generalize c.p.regs.p = p0 at fl
    intro is0
    refine one (lda_abs (b := 0x47) (c := 7) (n := 0x80F9) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (B (by decide)) (by decide)
      (by decide)) q0 (at_ok (a := 0x80F6) rfl) ?_ c is0
    rw [show base 0x47 7 = 0x747 by decide]
    have f1 := (nz_3C p0 (c.p.ram 0x747)).trans fl
    have n0 : c.p.ram 0x747 ≠ 0 := by revert two; generalize c.p.ram 0x747 = u; intro h; bv_decide
    have n1 : c.p.ram 0x747 - 1 ≠ 0 := by revert two; generalize c.p.ram 0x747 = u; intro h; bv_decide
    refine one (beq (b := 5) (n := 0x80FB) (t := 0x8100) (rom_at _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) q0 (at_ok (a := 0x80F9) rfl) ?_
    rw [ite_eq_right fun h => h ((nz_2 _ _).2 n0)]
    refine one (dec_abs (b := 0x47) (c := 7) (n := 0x80FE) (rom_at _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (B (by decide)) (by decide)
      (by decide)) q0 (at_ok (a := 0x80FB) rfl) ?_
    rw [show base 0x47 7 = 0x747 by decide]
    have f2 := (nz_3C (nz p0 (c.p.ram 0x747)) (c.p.ram 0x747 - 1)).trans f1
    have m1 : A.Mem (upd c.p.ram 0x747 (c.p.ram 0x747 - 1)) := f.mem.put1 hl hf (v := .top) (by simp [tockCells]) rfl
    have o1 {i : UInt16} (h : i ≠ 0x747) : upd c.p.ram 0x747 (c.p.ram 0x747 - 1) i = c.p.ram i := upd_other _ _ _ _ h
    have s1 : upd c.p.ram 0x747 (c.p.ram 0x747 - 1) 0x747 = c.p.ram 0x747 - 1 := upd_same _ _ _
    generalize upd c.p.ram 0x747 (c.p.ram 0x747 - 1) = r1 at m1 o1 s1
    refine one (bne (b := 0x19) (n := 0x8100) (t := 0x8119) (rom_at _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) (m1.quiet hl) (at_ok (a := 0x80FE) rfl) ?_
    rw [ite_eq_left ((nz_2 _ _).2 n1)]
    refine one (inc_zp (b := 9) (n := 0x811B) (rom_at _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide))
      (m1.quiet hl) (at_ok (a := 0x8119) rfl) ?_
    rw [show (9 : UInt8).toUInt16 = 9 by decide]
    have f3 := (nz_3C (nz (nz p0 (c.p.ram 0x747)) (c.p.ram 0x747 - 1)) (r1 9 + 1)).trans f2
    have m2 : A.Mem (upd r1 9 (r1 9 + 1)) := m1.put1 hl hf (v := .top) (by simp [tockCells]) rfl
    have o2 {i : UInt16} (h : i ≠ 9) : upd r1 9 (r1 9 + 1) i = r1 i := upd_other _ _ _ _ h
    have s2 : upd r1 9 (r1 9 + 1) 9 = r1 9 + 1 := upd_same _ _ _
    generalize upd r1 9 (r1 9 + 1) = r2 at m2 o2 s2
    intro c' J
    have e9 : c'.p.ram 9 = c.p.ram 9 + 1 := by rw [J.ram, s2, o1 (by decide)]
    have e7 : c'.p.ram 0x747 = c.p.ram 0x747 - 1 := by rw [J.ram, o2 (by decide), s1]
    have eo {i : UInt16} (h : i ≠ 0x747) (h' : i ≠ 9) : c'.p.ram i = c.p.ram i := by rw [J.ram, o2 h', o1 h]
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m2
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
      ⟨two, e7, e9, fun a h h' => eo h h'⟩, fun a ha => eo (by revert a; decide) (by revert a; decide)⟩
    refine ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, rfl, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
      by rw [J.regs]; exact flags_mem _ f3, by rw [J.regs]; exact irq f3, J.bad, ?_, m'.glob, fun _ _ => rfl⟩
    refine put_cells (r := fun i => if i = 9 then c.p.ram 9 else c'.p.ram i) (fun d hd hn => ?_) (fun i _ hn => (ite_eq_right hn).symm)
      (by rw [e9]; exact mapVS_mem (f := (· + 1)) (known_mem hh 9))
    show d.2.mem (if d.1 = 9 then _ else _) = true
    rw [ite_eq_right hn]
    rcases mem_set hd with rfl | hd
    · show (mapVS A.G x 0x747 (· - 1)).mem (c'.p.ram 0x747) = true
      rw [e7]; exact mapVS_mem (f := (· - 1)) (known_mem hh 0x747)
    · obtain ⟨hd, h⟩ := List.mem_filter.1 hd
      rw [eo (by simpa using h) hn]; exact hh.cells d hd

open Ins Scroll in
def incJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts tockCells = true) : Joint A where
  cut := incCut A.G
  eff := Counted
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [incCut, Bool.and_eq_true] at hpre
    have B {a v} (h : stageCode.contains (a, v) = true) := stage_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpre.1 hh.p)
    have is0 := is_at f hpc
    simp only [incCut] at is0
    refine one (inc_zp (b := 9) (n := 0x811B) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (by decide))
      (f.mem.quiet hl) (at_ok (a := 0x8119) rfl) ?_ c is0
    rw [show (9 : UInt8).toUInt16 = 9 by decide]
    have f3 := (nz_3C c.p.regs.p (c.p.ram 9 + 1)).trans fl
    have m2 : A.Mem (upd c.p.ram 9 (c.p.ram 9 + 1)) := f.mem.put1 hl hf (v := .top) (by simp [tockCells]) rfl
    intro c' J
    have e9 : c'.p.ram 9 = c.p.ram 9 + 1 := by rw [J.ram, upd_same]
    have eo {i : UInt16} (h' : i ≠ 9) : c'.p.ram i = c.p.ram i := by rw [J.ram, upd_other _ _ _ _ h']
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m2
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
      ⟨e9, fun a h' => eo h'⟩, fun a ha => eo (by revert a; decide)⟩
    exact ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, by rw [J.regs]; exact hh.a, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
      by rw [J.regs]; exact flags_mem _ f3, by rw [J.regs]; exact irq f3, J.bad,
      put_cells (fun d hd _ => hh.cells d hd) (fun i _ hn => eo hn) (by rw [e9]; exact mapVS_mem (f := (· + 1)) (known_mem hh 9)),
      m'.glob, fun _ _ => rfl⟩

/-- Nothing happens at `pc`; the mode changes. -/
def markJointAt (A : Area) (hl : A.limitsOk = true) (pc : UInt16) : Joint A where
  cut := markAt pc
  eff r r' := r' = r
  sound := fun {x _} _ _ f _ => Thru.here f.hold.bad (f.mem.quiet hl) ⟨⟨x, List.mem_singleton.2 rfl, f⟩, rfl, fun _ _ => rfl⟩

/-! ## A step of the change of size -/

/-- The count goes up, or at 10 the change of size ends. -/
def Grown (r r' : Ram) : Prop :=
  r 0x09 &&& 3 = 0 ∧ r 0x70B = 1 ∧ (r 0x70D < 9 ∧ r' 0x70D = r 0x70D + 1 ∧ r' 0x70B = 1 ∨ r 0x70D = 9 ∧ r' 0x70D = 0 ∧ r' 0x70B = 0) ∧
    ∀ a, a ≠ 0x70B → a ≠ 0x70D → r' a = r a

def animCells : Cells := [(0x70B, .set [0, 1]), (0x70D, .set ((List.range 10).map Nat.toUInt8))]

theorem small_mem {n : Nat} (_ : n ≤ 256) {u : UInt8} : (VS.set ((List.range n).map Nat.toUInt8)).mem u = true ↔ u.toNat < n := by
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    show (UInt8.ofNat i).toNat < n
    rw [UInt8.toNat_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  · exact fun h => ⟨u.toNat, h, UInt8.ofNat_toNat⟩

open Ins Scroll in
def animJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts animCells = true) : Joint A where
  cut := animCut A.G
  eff := Grown
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [animCut, Bool.and_eq_true] at hpre
    obtain ⟨⟨⟨⟨hpf, hlow⟩, hB⟩, hD⟩, h9⟩ := hpre
    have b1 : c.p.ram 0x70B = 1 := by simpa [VS.mem] using VS.sub_sound hB (known_mem hh 0x70B)
    have d10 : (c.p.ram 0x70D).toNat < 10 := (small_mem (by decide)).1 (VS.sub_sound hD (known_mem hh 0x70D))
    have four : c.p.ram 9 &&& 3 = 0 := by
      have k := known_mem hh 9
      revert h9 k
      cases known A.G x 9 with
      | top => intro h; cases h
      | set l =>
        intro h k
        simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at k
        exact beq_iff_eq.1 (List.all_eq_true.1 h _ k)
    have B {a v} (h : stageCode.contains (a, v) = true) := stage_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpf hh.p)
    have q0 := f.mem.quiet hl
    have is0 := is_at f hpc
    simp only [animCut] at is0
    -- the end, from the store of the count
    have fin {a p y z : UInt8} {m : Ram} (hp : p &&& 0x3C = 0x24) (hm : A.Mem m) (hz : m 0x70B = z) (ho : ∀ i, i ≠ 0x70B → m i = c.p.ram i)
        (hy : c.p.ram 0x70D < 9 ∧ y = c.p.ram 0x70D + 1 ∧ z = 1 ∨ c.p.ram 0x70D = 9 ∧ y = 0 ∧ z = 0) (c1 : Plan.Core)
        (J : Is c.p.prg ⟨0xF0C3, a, c.p.regs.x, y, c.p.regs.s, p⟩ m c1) :
        Thru A.spec V c1 fun c' => (∃ b ∈ (animCut A.G).after x, A.Fit b c') ∧ Grown c.p.ram c'.p.ram ∧ ∀ i ∈ saved, c'.p.ram i = c.p.ram i := by
      have y10 : y.toNat < 10 := by
        rcases hy with ⟨h, rfl, _⟩ | ⟨_, rfl, _⟩
        · have := UInt8.lt_iff_toNat_lt.1 h
          rw [UInt8.toNat_add]
          have e9 : (9 : UInt8).toNat = 9 := rfl
          have e1 : (1 : UInt8).toNat = 1 := rfl
          omega
        · decide
      refine one (sty_abs (b := 0x0D) (c := 7) (n := 0xF0C6) (rom_at _ (by decide)) (irq hp) (B (by decide)) (B (by decide)) (B (by decide)) (by decide)
        (by decide)) (hm.quiet hl) (at_ok (a := 0xF0C3) rfl) ?_ c1 J
      rw [show base 0x0D 7 = 0x70D by decide]
      intro c' J
      have m' : A.Mem c'.p.ram := by
        rw [J.ram]; exact hm.put1 hl hf (v := .set ((List.range 10).map Nat.toUInt8)) (by simp [animCells]) ((small_mem (by decide)).2 y10)
      have eD : c'.p.ram 0x70D = y := by rw [J.ram, upd_same]
      have eB : c'.p.ram 0x70B = z := by rw [J.ram, upd_other _ _ _ _ (by decide), hz]
      have eo {i : UInt16} (h : i ≠ 0x70B) (h' : i ≠ 0x70D) : c'.p.ram i = c.p.ram i := by rw [J.ram, upd_other _ _ _ _ h', ho i h]
      have box (Y : List UInt8) (hY : y ∈ Y) : A.Fit { x with
          pc := 0xF0C6, a := .top, y := .set Y, p := .set flags, cells := putC (putC x.cells 0x70B (.set [z])) 0x70D (.set Y) } c' := by
        refine ⟨fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩
        have ym : (VS.set Y).mem y = true := by simp [VS.mem, hY]
        refine ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, rfl, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact ym,
          by rw [J.regs]; exact flags_mem _ hp, by rw [J.regs]; exact irq hp, J.bad, ?_, m'.glob, fun _ _ => rfl⟩
        refine put_cells (r := c'.p.ram) (fun d hd hn => ?_) (fun _ _ _ => rfl) (by rw [eD]; exact ym)
        rcases mem_set hd with rfl | hd
        · show (VS.set [z]).mem (c'.p.ram 0x70B) = true
          rw [eB]; simp [VS.mem]
        · obtain ⟨hd, h⟩ := List.mem_filter.1 hd
          rw [eo (by simpa using h) hn]; exact hh.cells d hd
      refine Thru.done J.bad (m'.quiet hl) ⟨?_, ⟨four, b1, ?_, fun a h h' => eo h h'⟩, fun a ha => eo (by revert a; decide) (by revert a; decide)⟩
      · rcases hy with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
        · refine ⟨_, List.mem_cons_self, box _ (List.mem_map.2 ⟨(c.p.ram 0x70D).toNat, List.mem_range.2 (UInt8.lt_iff_toNat_lt.1 h), ?_⟩)⟩
          apply UInt8.toNat_inj.1
          show (UInt8.ofNat _).toNat = _
          rw [UInt8.toNat_ofNat', UInt8.toNat_add]; rfl
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, box [0] (by simp)⟩
      · rcases hy with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
        · exact .inl ⟨h, eD, eB⟩
        · exact .inr ⟨h, eD, eB⟩
    revert is0
    generalize c.p.regs.a = a0
    generalize c.p.regs.y = y0
    generalize c.p.regs.p = p0 at fl
    intro is0
    refine one (ldy_abs (b := 0x0D) (c := 7) (n := 0xF0B3) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (B (by decide)) (by decide)
      (by decide)) q0 (at_ok (a := 0xF0B0) rfl) ?_ c is0
    rw [show base 0x0D 7 = 0x70D by decide]
    obtain ⟨p1, e1⟩ : ∃ p, nz p0 (c.p.ram 0x70D) = p := ⟨_, rfl⟩
    have f1 : p1 &&& 0x3C = 0x24 := e1 ▸ (nz_3C _ _).trans fl
    rw [e1]
    refine one (lda_zp (b := 9) (n := 0xF0B5) (rom_at _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xF0B3) rfl) ?_
    rw [show (9 : UInt8).toUInt16 = 9 by decide]
    obtain ⟨p2, e2⟩ : ∃ p, nz p1 (c.p.ram 9) = p := ⟨_, rfl⟩
    have f2 : p2 &&& 0x3C = 0x24 := e2 ▸ (nz_3C _ _).trans f1
    rw [e2]
    refine one (and_imm (b := 3) (n := 0xF0B7) (rom_at _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xF0B5) rfl) ?_
    rw [four]
    have f3 : nz p2 0 &&& 0x3C = 0x24 := (nz_3C _ _).trans f2
    refine one (bne (b := 0x0D) (n := 0xF0B9) (t := 0xF0C6) (rom_at _ (by decide)) (irq f3) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) q0 (at_ok (a := 0xF0B7) rfl) ?_
    rw [ite_eq_right fun h => (nz_2 _ _).1 h rfl]
    refine one (iny (n := 0xF0BA) (rom_at _ (by decide)) (irq f3) (B (by decide)) (by decide)) q0 (at_ok (a := 0xF0B9) rfl) ?_
    obtain ⟨p4, e4⟩ : ∃ p, nz (nz p2 0) (c.p.ram 0x70D + 1) = p := ⟨_, rfl⟩
    have f4 : p4 &&& 0x3C = 0x24 := e4 ▸ (nz_3C _ _).trans f3
    rw [e4]
    refine one (cpy_imm (b := 0x0A) (n := 0xF0BC) (rom_at _ (by decide)) (irq f4) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xF0BA) rfl) ?_
    have ec := cmp_c (c.p.ram 0x70D + 1) 0x0A p4
    obtain ⟨p5, e5⟩ : ∃ p, (aluFn 6 (c.p.ram 0x70D + 1) 0x0A p4).2 = p := ⟨_, rfl⟩
    have f5 : p5 &&& 0x3C = 0x24 := e5 ▸ (cmp_3C _ _ _).trans f4
    rw [e5] at ec ⊢
    refine one (bcc (b := 5) (n := 0xF0BE) (t := 0xF0C3) (rom_at _ (by decide)) (irq f5) (B (by decide)) (B (by decide)) (by decide) (by decide)
      (by decide)) q0 (at_ok (a := 0xF0BC) rfl) ?_
    have cases9 : c.p.ram 0x70D < 9 ∧ ¬ 0x0A ≤ c.p.ram 0x70D + 1 ∨ c.p.ram 0x70D = 9 := by
      have : c.p.ram 0x70D < 10 := UInt8.lt_iff_toNat_lt.2 d10
      revert this; generalize c.p.ram 0x70D = u; intro h; bv_decide
    rcases cases9 with ⟨h, h'⟩ | h
    · rw [ite_eq_right h'] at ec
      rw [ite_eq_left ec]
      exact fin f5 f.mem b1 (fun _ _ => rfl) (.inl ⟨h, rfl, rfl⟩)
    · rw [h, ite_eq_left (by decide)] at ec
      rw [ite_eq_right (by rw [ec]; decide)]
      refine one (ldy_imm (b := 0) (n := 0xF0C0) (rom_at _ (by decide)) (irq f5) (B (by decide)) (B (by decide)) (by decide)) q0 (at_ok (a := 0xF0BE) rfl) ?_
      have f6 : nz p5 0 &&& 0x3C = 0x24 := (nz_3C _ _).trans f5
      refine one (sty_abs (b := 0x0B) (c := 7) (n := 0xF0C3) (rom_at _ (by decide)) (irq f6) (B (by decide)) (B (by decide)) (B (by decide)) (by decide)
        (by decide)) q0 (at_ok (a := 0xF0C0) rfl) ?_
      rw [show base 0x0B 7 = 0x70B by decide]
      exact fin f6 (f.mem.put1 hl hf (v := .set [0, 1]) (by simp [animCells]) (by decide)) (upd_same _ _ _) (fun i hi => upd_other _ _ _ _ hi)
        (.inr ⟨h, rfl, rfl⟩)

/-! ## An injury, or a power-up -/

/-- `$0E` gets one of the values `vs`, and all motion stops for `$FF` frames of the timer `$747`. He dies, $B, only
small. -/
def Struck (vs : List UInt8) (r r' : Ram) : Prop :=
  r' 0x0E ∈ vs ∧ r' 0x747 = 0xFF ∧ (r' 0x1D = 0 ∨ r' 0x1D = 1) ∧ r' 0x775 = 0 ∧
    (∀ a, a ≠ 0x0E → a ≠ 0x1D → a ≠ 0x747 → a ≠ 0x775 → r' a = r a) ∧ (r' 0x0E = 0xB → r' 0x756 = 0)

def hitCells (vs : List UInt8) : Cells := [(0x0E, .set vs), (0x1D, .set [0, 1]), (0x747, .set [0xFF]), (0x775, .set [0])]

open Ins Scroll in
def hitJoint (A : Area) (hl : A.limitsOk = true) (vs : List UInt8) (hf : A.puts (hitCells vs) = true) : Joint A where
  cut := hitCut A.G vs
  eff := Struck vs
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [hitCut, Bool.and_eq_true] at hpre
    obtain ⟨⟨⟨⟨hpf, hlow⟩, hA⟩, hY⟩, hS⟩ := hpre
    have small : c.p.regs.a = 0xB → c.p.ram 0x756 = 0 := fun e => by
      rcases Bool.or_eq_true _ _ ▸ hS with h | h
      · rw [← e, hh.a] at h; cases h
      · simpa [VS.mem] using VS.sub_sound h (known_mem hh 0x756)
    have B {a v} (h : stageCode.contains (a, v) = true) := stage_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpf hh.p)
    have ma := VS.sub_sound hA hh.a
    have my := VS.sub_sound hY hh.y
    have is0 := is_at f hpc
    simp only [hitCut] at is0
    revert is0
    generalize c.p.regs.a = a0 at ma small
    generalize c.p.regs.y = y0 at my
    generalize c.p.regs.p = p0 at fl
    intro is0
    refine one (sta_zp (b := 0x0E) (n := 0xD94A) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (by decide)) (f.mem.quiet hl)
      (at_ok (a := 0xD948) rfl) ?_ c is0
    rw [show (0x0E : UInt8).toUInt16 = 0x0E by decide]
    have m1 : A.Mem (upd c.p.ram 0x0E a0) := f.mem.put1 hl hf (v := .set vs) (by simp [hitCells]) ma
    have s1 : upd c.p.ram 0x0E a0 0x0E = a0 := upd_same _ _ _
    have o1 {i : UInt16} (h : i ≠ 0x0E) : upd c.p.ram 0x0E a0 i = c.p.ram i := upd_other _ _ _ _ h
    generalize upd c.p.ram 0x0E a0 = r1 at m1 s1 o1
    refine one (sty_zp (b := 0x1D) (n := 0xD94C) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (by decide)) (m1.quiet hl)
      (at_ok (a := 0xD94A) rfl) ?_
    rw [show (0x1D : UInt8).toUInt16 = 0x1D by decide]
    have m2 : A.Mem (upd r1 0x1D y0) := m1.put1 hl hf (v := .set [0, 1]) (by simp [hitCells]) my
    have s2 : upd r1 0x1D y0 0x1D = y0 := upd_same _ _ _
    have o2 {i : UInt16} (h : i ≠ 0x1D) : upd r1 0x1D y0 i = r1 i := upd_other _ _ _ _ h
    generalize upd r1 0x1D y0 = r2 at m2 s2 o2
    refine one (ldy_imm (b := 0xFF) (n := 0xD94E) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (by decide)) (m2.quiet hl)
      (at_ok (a := 0xD94C) rfl) ?_
    have f1 : nz p0 0xFF &&& 0x3C = 0x24 := (nz_3C _ _).trans fl
    refine one (sty_abs (b := 0x47) (c := 7) (n := 0xD951) (rom_at _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (B (by decide)) (by decide)
      (by decide)) (m2.quiet hl) (at_ok (a := 0xD94E) rfl) ?_
    rw [show base 0x47 7 = 0x747 by decide]
    have m3 : A.Mem (upd r2 0x747 0xFF) := m2.put1 hl hf (v := .set [0xFF]) (by simp [hitCells]) (by decide)
    have s3 : upd r2 0x747 0xFF 0x747 = 0xFF := upd_same _ _ _
    have o3 {i : UInt16} (h : i ≠ 0x747) : upd r2 0x747 0xFF i = r2 i := upd_other _ _ _ _ h
    generalize upd r2 0x747 0xFF = r3 at m3 s3 o3
    refine one (iny (n := 0xD952) (rom_at _ (by decide)) (irq f1) (B (by decide)) (by decide)) (m3.quiet hl) (at_ok (a := 0xD951) rfl) ?_
    rw [show (0xFF + 1 : UInt8) = 0 by decide]
    have f2 : nz (nz p0 0xFF) 0 &&& 0x3C = 0x24 := (nz_3C _ _).trans f1
    refine one (sty_abs (b := 0x75) (c := 7) (n := 0xD955) (rom_at _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (B (by decide)) (by decide)
      (by decide)) (m3.quiet hl) (at_ok (a := 0xD952) rfl) ?_
    rw [show base 0x75 7 = 0x775 by decide]
    have m4 : A.Mem (upd r3 0x775 0) := m3.put1 hl hf (v := .set [0]) (by simp [hitCells]) (by decide)
    have s4 : upd r3 0x775 0 0x775 = 0 := upd_same _ _ _
    have o4 {i : UInt16} (h : i ≠ 0x775) : upd r3 0x775 0 i = r3 i := upd_other _ _ _ _ h
    generalize upd r3 0x775 0 = r4 at m4 s4 o4
    intro c' J
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m4
    have eE : c'.p.ram 0x0E = a0 := by rw [J.ram, o4 (by decide), o3 (by decide), o2 (by decide), s1]
    have eD : c'.p.ram 0x1D = y0 := by rw [J.ram, o4 (by decide), o3 (by decide), s2]
    have e7 : c'.p.ram 0x747 = 0xFF := by rw [J.ram, o4 (by decide), s3]
    have e5 : c'.p.ram 0x775 = 0 := by rw [J.ram, s4]
    have eo {i : UInt16} (h1 : i ≠ 0x0E) (h2 : i ≠ 0x1D) (h3 : i ≠ 0x747) (h4 : i ≠ 0x775) : c'.p.ram i = c.p.ram i := by
      rw [J.ram, o4 h4, o3 h3, o2 h2, o1 h1]
    have ha : a0 ∈ vs := by simpa [VS.mem] using ma
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_map.2 ⟨a0, ha, rfl⟩, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
      ⟨by rw [eE]; exact ha, e7, by rw [eD]; simpa [VS.mem] using my, e5, fun a h1 h2 h3 h4 => eo h1 h2 h3 h4,
        fun e => (eo (by decide) (by decide) (by decide) (by decide)).trans (small (eE ▸ e))⟩,
      fun a ha => eo (by revert a; decide) (by revert a; decide) (by revert a; decide) (by revert a; decide)⟩
    refine ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, by rw [J.regs]; simp [VS.mem], by rw [J.regs]; exact hh.x, by rw [J.regs]; simp [VS.mem],
      by rw [J.regs]; exact flags_mem _ f2, by rw [J.regs]; exact irq f2, J.bad, ?_, m'.glob, fun _ _ => rfl⟩
    refine put_cells (r := c'.p.ram) (fun d hd h4 => ?_) (fun _ _ _ => rfl) (by rw [e5]; decide)
    rcases mem_set hd with rfl | hd
    · show (VS.set [0xFF]).mem (c'.p.ram 0x747) = true
      rw [e7]; decide
    obtain ⟨hd, h3⟩ := List.mem_filter.1 hd
    rcases mem_set hd with rfl | hd
    · show (VS.set [0, 1]).mem (c'.p.ram 0x1D) = true
      rw [eD]; exact my
    obtain ⟨hd, h2⟩ := List.mem_filter.1 hd
    rcases mem_set hd with rfl | hd
    · show (VS.set [a0]).mem (c'.p.ram 0x0E) = true
      rw [eE]; simp [VS.mem]
    obtain ⟨hd, h1⟩ := List.mem_filter.1 hd
    rw [eo (by simpa using h1) (by simpa using h2) (by simpa using h3) h4]; exact hh.cells d hd

/-! ## His routine, in the other states and while his size changes -/

/-- A table of the area for the stretch `$B0E9` to `$B15A`, where `$0E` is in `es` and `more` holds. -/
def Area.stretchAt (A : Area) (hints : String) (es : List UInt8) (more : Cells) : Bool :=
  A.stretchOk hints 0xB0E9 0xB15A 0xF7 ((0x0E, .set es) :: more) moveRanges && (gAt A.G 0x778).sub S778 &&
    isZero (gAt A.G 0x704) && isZero (gAt A.G 0x70E) &&
    (List.range A.rels.size).any fun n => A.rels[n]!.buf

/-- While his size changes: his routine is `sizeRam`, and he does not move. -/
structure Sizing (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges moveRanges a = false → r' a = r a
  dry : Fall.Dry r
  size : r 0x70B = 1
  agree : (r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) → AgreeM r' (sizeRam r)

theorem Area.moveAt {A : Area} {hints : String} {es : List UInt8} {more : Cells} (hp : A.stretchAt hints es more = true)
    {c : Plan.Core} (h : At 0xB0E9 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h8 : c.p.ram 0x0E ∈ es)
    (hm : ∀ d ∈ more, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) {P : Prop} {f : Ram → Ram}
    (val : ∀ ks, stillRows ks = true → Inv ks c.p.ram → P → Thru A.spec playerAvoid c (Stage (Inv ks) (f c.p.ram) 0xB15A 0xF7)) :
    Thru A.spec V c fun c' => A.Across 0xB15A 0xF7 moveRanges c.p.ram c' ∧ Fall.Dry c.p.ram ∧ (P → AgreeM c'.p.ram (f c.p.ram)) := by
  simp only [Area.stretchAt, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hp
  obtain ⟨⟨⟨⟨hst, h778⟩, h704⟩, h70E⟩, n, hn, hb⟩ := hp
  have dry : Fall.Dry c.p.ram := ⟨zero_mem h704 (m.glob _), zero_mem h70E (m.glob _)⟩
  have table := Area.stretch hst h hf (fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · simpa [VS.mem] using h8
    · exact hm d hd) m
  by_cases w : P
  · have val := val moveRows moveRows_still ⟨⟨_, List.mem_singleton.2 rfl, fun d hd => by
        rw [List.mem_singleton.1 hd]; exact VS.sub_sound h778 (m.glob 0x778)⟩, (m.rel n hn).2 hb⟩ w
    refine ((table.join (fun _ q => q.here.pc) val (by decide) (fun _ q => q.here.pc) fun δ _ t q ok =>
      jsr_ok t q.here ok).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    exact fun c' ⟨q, v⟩ => ⟨q, dry, fun _ => v.agree⟩
  · exact (table.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun c' q => ⟨q, dry, fun s => absurd s w⟩

/-- The box behind the stretch. -/
theorem across_fit {A : Area} {x : Box} {c c' : Plan.Core} (f : A.Fit x c) (hs : x.s = 0xF7) (hlow : low x = true)
    (q : A.Across 0xB15A 0xF7 moveRanges c.p.ram c') : A.Fit { x with
      pc := 0xB15A, a := .top, x := .top, y := .top, p := .set flags, cells := x.cells.filter fun c => !inRanges moveRanges c.1 } c' := by
  refine ⟨q.here.code, q.here.nmiOff, ⟨q.here.pc, q.here.sp.trans hs.symm, rfl, rfl, rfl, flags_mem _ q.flags, q.here.i, q.here.bad, ?_, q.mem.glob, fun _ _ => rfl⟩, q.mem⟩
  intro d hd
  obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
  rw [q.same _ (by simpa using List.all_eq_true.1 hlow d hd) (by simpa using hn)]; exact f.hold.cells d hd

theorem stack_ok {A : Area} {x : Box} {c : Plan.Core} (f : A.Fit x c) (h : ∀ d ∈ moveStack, (known A.G x d.1).sub d.2 = true) :
    FrameOk 0xF7 c.p.ram := by
  have val {a : UInt16} {u : UInt8} (h' : (a, VS.set [u]) ∈ moveStack) : c.p.ram a = u := by
    simpa [VS.mem] using VS.sub_sound (h _ h') (known_mem f.hold a)
  intro e he
  have he : e ∈ ([(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] : List (UInt16 × UInt8)) := he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact val (by simp [moveStack])

def moveJointAt (A : Area) (hl : A.limitsOk = true) {hints : String} (es : List UInt8) (hp : A.stretchAt hints es [] = true) : Joint A where
  cut := moveCutAt A.G es
  eff := Stepped
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [moveCutAt, Bool.and_eq_true, beq_iff_eq, List.all_cons] at hpre
    obtain ⟨⟨⟨hs, hpf⟩, h8, hc⟩, hlow⟩ := hpre
    have h8 : c.p.ram 0x0E ∈ es := by simpa [VS.mem] using VS.sub_sound h8 (known_mem hh 0x0E)
    refine (A.moveAt hp (P := Steady c.p.ram) (f := moveRam) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩
      (mem_flags _ (VS.sub_sound hpf hh.p)) h8 (fun d hd => absurd hd List.not_mem_nil) f.mem fun ks still inv w => ?_).mono ?_
    · exact Thru.move w.walks w.state (watch_spec A) still (f.mem.quiet hl)
        ⟨⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩, fun _ _ => rfl, inv, stack_ok f (List.all_eq_true.1 hc)⟩
    · rintro c' ⟨q, dry, st⟩
      exact ⟨⟨_, List.mem_singleton.2 rfl, across_fit f hs hlow q⟩, ⟨q.same, dry, st⟩, fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩

def sizeJoint (A : Area) (hl : A.limitsOk = true) {hints : String} (es : List UInt8) (hp : A.stretchAt hints es [(0x70B, .set [1])] = true) : Joint A where
  cut := sizeCut A.G es
  eff := Sizing
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [sizeCut, Bool.and_eq_true, beq_iff_eq, List.all_cons] at hpre
    obtain ⟨⟨⟨hs, hpf⟩, h8, hB, hc⟩, hlow⟩ := hpre
    have h8 : c.p.ram 0x0E ∈ es := by simpa [VS.mem] using VS.sub_sound h8 (known_mem hh 0x0E)
    have hB : c.p.ram 0x70B = 1 := by simpa [VS.mem] using VS.sub_sound hB (known_mem hh 0x70B)
    refine (A.moveAt hp (P := c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (f := sizeRam)
      ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩
      (mem_flags _ (VS.sub_sound hpf hh.p)) h8 (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, hB]) f.mem fun ks still inv w => ?_).mono ?_
    · exact Thru.size w (by rw [hB]; decide) (watch_spec A) still (f.mem.quiet hl)
        ⟨⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩, fun _ _ => rfl, inv, stack_ok f (List.all_eq_true.1 hc)⟩
    · rintro c' ⟨q, dry, st⟩
      exact ⟨⟨_, List.mem_singleton.2 rfl, across_fit f hs hlow q⟩, ⟨q.same, dry, hB, st⟩, fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩

#print axioms sizeJoint
end Smb.Level.Play
