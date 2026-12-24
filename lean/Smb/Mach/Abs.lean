import Smb.Mach.Transfer
import Smb.Routine.AbsIO

/-!
# The box checker is sound on `Mach δ`, for every device

`checkN` (`Smb.Abs.CheckIO`) accepts, besides ordinary plain-machine boxes (`checkBox`), boxes at hardware stores
(`ioBox`: `sta/stx/sty abs`, `sta abs,X` to `$2000..$7FFF`, RAM untouched) and at loads that may read anywhere
(`loadBox`: the value read is arbitrary). `Smb.Routine.AbsIO` proves it sound on the full NES.

On `Mach δ` the same rules are sound, except that `Mach` keeps four CPU-side guards that `checkN` does not look at:
a read of `$4015` (also as the dummy read of an indexed instruction), a store to `$4015` with bit 4 set, and a
store of `$40` to `$4014`. `checkM` is `checkN` with one extra, cheap pass over the boxes that use the I/O rules
(`ioOkBox`, `loadOkBox`). `minv_step` is the soundness theorem: a state some box allows steps to a state some box
allows, unless it sits at an exit, and its `Plain` component is never `bad`.

The proof follows `AbsIO`: the plain boxes go through the transfer lemma (`Smb.Mach.step_p`), and the I/O boxes
through `io_box_next` / `load_holds` (which are statements about `Plain` and are reused as they are), with the
`Mach` side of one store or load done here (`io_step`, `load_step`).
-/
namespace Smb.Mach
open Smb.Plan Smb.Abs CPU

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-! ## The extra checks -/

/-- A store of `v` at `a` trips none of `Mach`'s guards. -/
def storeOk (a : UInt16) (v : UInt8) : Bool := (a != 0x4015 || v &&& 0x10 == 0) && (a != 0x4014 || v != 0x40)

/-- The address of an indexed instruction's dummy read. -/
def dummyOf (bse a : UInt16) : UInt16 := (bse &&& 0xFF00) ||| (a &&& 0xFF)

/-- An indexed access from base `bse` with index `i` reads neither its target nor its dummy at `$4015`. -/
def idxOk (bse : UInt16) (i : UInt8) : Bool :=
  bse + i.toUInt16 != 0x4015 && dummyOf bse (bse + i.toUInt16) != 0x4015

/-- Every state of a hardware-store box trips no `Mach` guard. -/
def ioOkBox (rom : UInt16 → UInt8) (b : Box) : Bool :=
  let bse := base (rom (b.pc + 1)) (rom (b.pc + 2))
  match decode (rom b.pc) with
  | .store .a .abs => b.a.elems.all (storeOk bse)
  | .store .x .abs => b.x.elems.all (storeOk bse)
  | .store .y .abs => b.y.elems.all (storeOk bse)
  | .store .a .absx => b.x.elems.all fun x =>
      dummyOf bse (bse + x.toUInt16) != 0x4015 && b.a.elems.all (storeOk (bse + x.toUInt16))
  | _ => false

/-- Every state of an any-value load box reads nothing at `$4015`. For `lda (zp),Y`, a pointer whose high byte is
not `$3F` or `$40` cannot reach `$4015` whatever its low byte and `Y`. -/
def loadOkBox (rom : UInt16 → UInt8) (g : Global) (b : Box) : Bool :=
  let b1 := rom (b.pc + 1)
  let bse := base b1 (rom (b.pc + 2))
  match decode (rom b.pc) with
  | .load _ .abs => bse != 0x4015
  | .load _ .absx => b.x.elems.all (idxOk bse)
  | .load _ .absy => b.y.elems.all (idxOk bse)
  | .load .a .indy => (readVS rom g b (b1 + 1).toUInt16).elems.all fun hi => hi != 0x3F && hi != 0x40
  | _ => false

/-- One box, on `Mach`. -/
def boxM (rom : UInt16 → UInt8) (prot : UInt16 → Bool) (g : Global) (T : Table) (b : Box) : Bool :=
  (loadBox rom g T b && loadOkBox rom g b) || checkBox rom prot g T b || (ioBox rom g T b && ioOkBox rom b)

/-- `checkN` for `Mach δ`. -/
def checkM (rom : UInt16 → UInt8) (exit prot : UInt16 → Bool) (g : Global) (T : Table) : Bool :=
  (List.range 0x8000).all fun n =>
    (T.getD n []).all fun b =>
      (b.pc &&& 0x7FFF).toNat == n && 0x8000 ≤ b.pc &&
      (b.p.elems.all (fun p => p &&& 4 != 0)) &&
      (exit b.pc || boxM rom prot g T b)

/-! ## `Mach` against `Plain`, through one hardware access -/

variable {δ : Type} [Device δ] {c0 : UInt8}

/-- The `Plain` component of `t` agrees with `u` on everything a box looks at, and is not `bad`; and `ctrl` is still
`c0` or has NMIs off. -/
structure RelM (c0 : UInt8) (t : Plan.Mach δ) (u : Plain) : Prop where
  regs : t.p.regs = u.regs
  ram : t.p.ram = u.ram
  prg : t.p.prg = u.prg
  bad : t.p.bad = false
  ctrl : t.ctrl = c0 ∨ t.ctrl &&& 0x80 = 0

namespace RelM

theorem read {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (a : UInt16) (ha : a ≠ 0x4015) :
    RelM c0 (Plan.Mach.read t a).2 u := by
  have : (a == 0x4015) = false := by simpa using ha
  exact ⟨h.regs, h.ram, h.prg, by simp [Plan.Mach.read, h.bad, this], h.ctrl⟩

theorem read_val {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (a : UInt16) (ha : Plain.readable a = true) :
    (Plan.Mach.read t a).1 = Plain.memRead u.ram u.prg a := by
  simp [Plan.Mach.read, ha, h.ram, h.prg]

theorem write {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (a : UInt16) (b : UInt8) (ha : ¬ a < 0x2000)
    (hok : storeOk a b = true) (hc : Plan.Mach.isCtrl a = true → b &&& 0x80 = 0) : RelM c0 (Plan.Mach.write t a b) u := by
  have hr : Plain.inRam a = false := by simpa [Plain.inRam] using ha
  refine ⟨h.regs, ?_, h.prg, ?_, ?_⟩
  · show (fun i => bif Plain.inRam a && i == a &&& 0x7FF then b else t.p.ram i) = u.ram
    simp only [hr, Bool.false_and, cond_false]
    exact h.ram
  · simp only [storeOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok
    show (t.p.bad || (a == 0x4015 && b &&& 0x10 != 0) || (a == 0x4014 && b == 0x40)) = false
    rw [h.bad]
    rcases hok with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2]
  · show (bif Plan.Mach.isCtrl a then b else t.ctrl) = c0 ∨ (bif Plan.Mach.isCtrl a then b else t.ctrl) &&& 0x80 = 0
    cases hi : Plan.Mach.isCtrl a
    · simpa using h.ctrl
    · right; simpa using hc hi

theorem modRegs {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (f : Regs → Regs) :
    RelM c0 (CPU.modRegs f |>.run t).2 { u with regs := f u.regs } :=
  ⟨by show f t.p.regs = f u.regs; rw [h.regs], h.ram, h.prg, h.bad, h.ctrl⟩

theorem congr {t : Plan.Mach δ} {u u' : Plain} (h : RelM c0 t u) (hr : u.regs = u'.regs) (hram : u.ram = u'.ram)
    (hprg : u.prg = u'.prg) : RelM c0 t u' :=
  ⟨h.regs.trans hr, h.ram.trans hram, h.prg.trans hprg, h.bad, h.ctrl⟩

theorem fetch {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (h0 : 0x8000 ≤ u.regs.pc) :
    (CPU.fetch.run t).1 = u.prg (u.regs.pc &&& 0x7FFF) ∧
    RelM c0 (CPU.fetch.run t).2 { u with regs := { u.regs with pc := u.regs.pc + 1 } } := by
  have hpc : t.p.regs.pc = u.regs.pc := congrArg Regs.pc h.regs
  have h1 := h.modRegs (fun r => { r with pc := t.p.regs.pc + 1 })
  have hr : (CPU.fetch.run t) = Plan.Mach.read (CPU.modRegs (σ := Plan.Mach δ) (fun r => { r with pc := t.p.regs.pc + 1 }) |>.run t).2 t.p.regs.pc := rfl
  rw [hr, hpc] at *
  have hrd : Plain.readable u.regs.pc = true := by simp [Plain.readable, h0]
  have hne : u.regs.pc ≠ 0x4015 := by intro e; rw [e] at h0; revert h0; decide
  refine ⟨?_, h1.read _ hne⟩
  rw [h1.read_val _ hrd]
  have hn : Plain.inRam u.regs.pc = false := by
    simp only [Plain.inRam, decide_eq_false_iff_not]; revert h0; bv_decide (config := { enums := false })
  simp [Plain.memRead, hn]

theorem fetch16 {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (h0 : 0x8000 ≤ u.regs.pc) (h2 : u.regs.pc ≤ 0xFFF1) :
    (CPU.fetch16.run t).1 = Abs.base (u.prg (u.regs.pc &&& 0x7FFF)) (u.prg (u.regs.pc + 1 &&& 0x7FFF)) ∧
    RelM c0 (CPU.fetch16.run t).2 { u with regs := { u.regs with pc := u.regs.pc + 2 } } := by
  have hf := h.fetch h0
  have hf2 := hf.2.fetch (by dsimp only; revert h0 h2; bv_decide (config := { enums := false }))
  refine ⟨?_, hf2.2.congr ?_ rfl rfl⟩
  · show (CPU.fetch.run t).1.toUInt16 ||| ((CPU.fetch.run (CPU.fetch.run t).2).1.toUInt16 <<< 8) = _
    rw [hf.1, hf2.1]; rfl
  · have : u.regs.pc + 1 + 1 = u.regs.pc + 2 := by bv_decide (config := { enums := false })
    simp [this]

theorem dummy {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (c : Bool) (a : UInt16) (ha : c = true → a ≠ 0x4015) :
    RelM c0 (CPU.dummyRdIf c a |>.run t).2 u := by
  unfold CPU.dummyRdIf
  cases c
  · exact h
  · exact h.read a (ha rfl)

theorem setA {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (v : UInt8) :
    RelM c0 ((CPU.setA v).run t).2 { u with regs := { u.regs with a := v, p := Abs.nz u.regs.p v } } :=
  (((h.modRegs (fun r => { r with a := v })).modRegs (fun r => { r with p := (r.p &&& ~~~(FN ||| FZ)) ||| (v &&& FN) ||| (if v == 0 then FZ else 0) }))).congr rfl rfl rfl

theorem setX {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (v : UInt8) :
    RelM c0 ((CPU.setX v).run t).2 { u with regs := { u.regs with x := v, p := Abs.nz u.regs.p v } } :=
  (((h.modRegs (fun r => { r with x := v })).modRegs (fun r => { r with p := (r.p &&& ~~~(FN ||| FZ)) ||| (v &&& FN) ||| (if v == 0 then FZ else 0) }))).congr rfl rfl rfl

theorem setY {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (v : UInt8) :
    RelM c0 ((CPU.setY v).run t).2 { u with regs := { u.regs with y := v, p := Abs.nz u.regs.p v } } :=
  (((h.modRegs (fun r => { r with y := v })).modRegs (fun r => { r with p := (r.p &&& ~~~(FN ||| FZ)) ||| (v &&& FN) ||| (if v == 0 then FZ else 0) }))).congr rfl rfl rfl

end RelM

theorem checks_id {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (hi : u.regs.p &&& 4 ≠ 0) : (checks.run t).2 = t := by
  have hp : t.p.regs.p = u.regs.p := congrArg Regs.p h.regs
  have : (t.p.regs.p &&& FI == 0) = false := by
    rw [hp]; simpa [FI] using hi
  simp [checks, bind, StateT.bind, getRegs, nmiPolled, Bus.nmiPolled, Bus.regs, this, pure, StateT.pure, StateT.run]

theorem step_split (t : Plan.Mach δ) : (CPU.step.run t).2 = ((CPU.stepTail (CPU.fetch.run t).1).run (CPU.fetch.run t).2).2 := rfl

/-! ### Addressing modes -/

/-- An addressing mode on `Mach`: two operand bytes, an address depending on them and the registers, and a dummy read
that is not at `$4015` when `ok` holds. -/
def AddrOk (A : Plan.Mach δ → UInt16 × Plan.Mach δ) (ea : UInt8 → UInt8 → Regs → UInt16)
    (ok : UInt8 → UInt8 → Regs → Prop) : Prop :=
  ∀ c0 t u, RelM c0 t u → 0x8000 ≤ u.regs.pc → u.regs.pc ≤ 0xFFF1 →
    ok (u.prg (u.regs.pc &&& 0x7FFF)) (u.prg (u.regs.pc + 1 &&& 0x7FFF)) u.regs →
    (A t).1 = ea (u.prg (u.regs.pc &&& 0x7FFF)) (u.prg (u.regs.pc + 1 &&& 0x7FFF)) u.regs ∧
    RelM c0 (A t).2 { u with regs := { u.regs with pc := u.regs.pc + 2 } }

theorem addr_abs : AddrOk (δ := δ) CPU.fetch16.run (fun b1 b2 _ => Abs.base b1 b2) (fun _ _ _ => True) :=
  fun _ _ _ h h0 h2 _ => h.fetch16 h0 h2

theorem dummy_ne (bse a : UInt16) (c : Bool) (h : dummyOf bse a ≠ 0x4015) :
    c = true → ((bse &&& 0xFF00) ||| (a &&& 0xFF)) ≠ 0x4015 := fun _ => h

theorem addr_absx (w : Bool) : AddrOk (δ := δ) (CPU.aAbsX w).run (fun b1 b2 r => Abs.base b1 b2 + r.x.toUInt16)
    (fun b1 b2 r => dummyOf (Abs.base b1 b2) (Abs.base b1 b2 + r.x.toUInt16) ≠ 0x4015) := by
  intro c0 t u h h0 h2 hok
  have hf := h.fetch16 h0 h2
  have hx : (Bus.regs t).x = u.regs.x := congrArg Regs.x h.regs
  have he : (CPU.aAbsX w).run t = (let a := (CPU.fetch16.run t).1 + (Bus.regs t).x.toUInt16
      (a, (CPU.dummyRdIf (w || (a ^^^ (CPU.fetch16.run t).1) &&& 0xFF00 != 0) (((CPU.fetch16.run t).1 &&& 0xFF00) ||| (a &&& 0xFF))).run (CPU.fetch16.run t).2 |>.2)) := rfl
  rw [he, hx]
  dsimp only
  rw [hf.1]
  exact ⟨rfl, by rw [← hf.1]; exact hf.2.dummy _ _ (by rw [hf.1]; exact dummy_ne _ _ _ hok)⟩

theorem addr_absy (w : Bool) : AddrOk (δ := δ) (CPU.aAbsY w).run (fun b1 b2 r => Abs.base b1 b2 + r.y.toUInt16)
    (fun b1 b2 r => dummyOf (Abs.base b1 b2) (Abs.base b1 b2 + r.y.toUInt16) ≠ 0x4015) := by
  intro c0 t u h h0 h2 hok
  have hf := h.fetch16 h0 h2
  have hx : (Bus.regs t).y = u.regs.y := congrArg Regs.y h.regs
  have he : (CPU.aAbsY w).run t = (let a := (CPU.fetch16.run t).1 + (Bus.regs t).y.toUInt16
      (a, (CPU.dummyRdIf (w || (a ^^^ (CPU.fetch16.run t).1) &&& 0xFF00 != 0) (((CPU.fetch16.run t).1 &&& 0xFF00) ||| (a &&& 0xFF))).run (CPU.fetch16.run t).2 |>.2)) := rfl
  rw [he, hx]
  dsimp only
  rw [hf.1]
  exact ⟨rfl, by rw [← hf.1]; exact hf.2.dummy _ _ (by rw [hf.1]; exact dummy_ne _ _ _ hok)⟩

/-- `lda (zp),Y` with a pointer whose high byte is not `$3F` or `$40` reads nothing at `$4015`. -/
theorem indy_far (lo hi y : UInt8) (h : hi ≠ 0x3F ∧ hi ≠ 0x40) :
    (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16 ≠ (0x4015 : UInt16) ∧
    ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) &&& (0xFF00 : UInt16)) ||| (((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16) &&& (0xFF : UInt16)) ≠ (0x4015 : UInt16) := by
  obtain ⟨h1, h2⟩ := h
  revert h1 h2
  bv_decide

/-- A load's addressing mode on `Mach`: it consumes `sz` bytes, and when `ok` holds the address it computes is not
`$4015` and no dummy read was there either. -/
def AddrAny (A : Plan.Mach δ → UInt16 × Plan.Mach δ) (sz : UInt16) (ok : Plain → Prop) : Prop :=
  ∀ c0 t u, RelM c0 t u → 0x8000 ≤ u.regs.pc → u.regs.pc ≤ 0xFFF1 → ok u →
    (A t).1 ≠ 0x4015 ∧ RelM c0 (A t).2 { u with regs := { u.regs with pc := u.regs.pc + sz } }

/-- The operand bytes after the opcode fetch. -/
def op1 (u : Plain) : UInt8 := u.prg (u.regs.pc &&& 0x7FFF)
def op2 (u : Plain) : UInt8 := u.prg (u.regs.pc + 1 &&& 0x7FFF)

theorem any_abs : AddrAny (δ := δ) CPU.fetch16.run 2 (fun u => Abs.base (op1 u) (op2 u) ≠ 0x4015) := by
  intro c0 t u h h0 h2 hok
  have hf := h.fetch16 h0 h2
  exact ⟨by rw [hf.1]; exact hok, hf.2⟩

theorem any_absx (w : Bool) : AddrAny (δ := δ) (CPU.aAbsX w).run 2
    (fun u => idxOk (Abs.base (op1 u) (op2 u)) u.regs.x = true) := by
  intro c0 t u h h0 h2 hok
  simp only [idxOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
  have := addr_absx (δ := δ) w c0 t u h h0 h2 hok.2
  exact ⟨by rw [this.1]; exact hok.1, this.2⟩

theorem any_absy (w : Bool) : AddrAny (δ := δ) (CPU.aAbsY w).run 2
    (fun u => idxOk (Abs.base (op1 u) (op2 u)) u.regs.y = true) := by
  intro c0 t u h h0 h2 hok
  simp only [idxOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
  have := addr_absy (δ := δ) w c0 t u h h0 h2 hok.2
  exact ⟨by rw [this.1]; exact hok.1, this.2⟩

theorem zp_readable (z : UInt8) : Plain.readable z.toUInt16 = true ∧ z.toUInt16 ≠ 0x4015 := by
  constructor
  · simp only [Plain.readable, Bool.or_eq_true, decide_eq_true_eq]; left; bv_decide
  · bv_decide

theorem any_indy : AddrAny (δ := δ) (CPU.aIndY false).run 1
    (fun u => let hi := Plain.memRead u.ram u.prg (op1 u + 1).toUInt16; hi ≠ 0x3F ∧ hi ≠ 0x40) := by
  intro c0 t u h h0 _ hok
  have hf := h.fetch h0
  have he : (CPU.aIndY false).run t = (let f := CPU.fetch.run t
      let l := Plan.Mach.read f.2 f.1.toUInt16
      let v := Plan.Mach.read l.2 (f.1 + 1).toUInt16
      let b := l.1.toUInt16 ||| (v.1.toUInt16 <<< 8)
      let a := b + (Bus.regs v.2).y.toUInt16
      (a, (CPU.dummyRdIf (false || (a ^^^ b) &&& 0xFF00 != 0) ((b &&& 0xFF00) ||| (a &&& 0xFF))).run v.2 |>.2)) := rfl
  rw [he]
  dsimp only
  rw [hf.1]
  simp only [op1] at hok
  generalize u.prg (u.regs.pc &&& 0x7FFF) = z at hok ⊢
  have hl := hf.2.read _ (zp_readable z).2
  have hv := hl.read _ (zp_readable (z + 1)).2
  have hy : (Bus.regs (Plan.Mach.read (Plan.Mach.read (CPU.fetch.run t).2 z.toUInt16).2 (z + 1).toUInt16).2).y = u.regs.y := by
    have := congrArg Regs.y hv.regs
    exact this
  have hhi : (Plan.Mach.read (Plan.Mach.read (CPU.fetch.run t).2 z.toUInt16).2 (z + 1).toUInt16).1 =
      Plain.memRead u.ram u.prg (z + 1).toUInt16 := hl.read_val _ (zp_readable _).1
  rw [hy, hhi]
  obtain ⟨k1, k2⟩ := indy_far (Plan.Mach.read (CPU.fetch.run t).2 z.toUInt16).1 _ u.regs.y hok
  exact ⟨k1, hv.dummy _ _ (fun _ => k2)⟩

/-! ### One store, one load -/

theorem step_store {t : Plan.Mach δ} {u : Plain} {op : UInt8} {A} {ea ok} {sel : Regs → UInt8}
    (hA : AddrOk A ea ok)
    (htail : ∀ t : Plan.Mach δ, ((CPU.stepTail op).run t).2 = (checks.run (Plan.Mach.write (A t).2 (A t).1 (sel (Bus.regs (A t).2)))).2)
    (hsel : ∀ r : Regs, sel { r with pc := r.pc + 3 } = sel r)
    (h : RelM c0 t u) (h0 : 0x8000 ≤ u.regs.pc) (h2 : u.regs.pc ≤ 0xFFF0) (hop : u.prg (u.regs.pc &&& 0x7FFF) = op)
    (hi : u.regs.p &&& 4 ≠ 0)
    (hok : ok (u.prg (u.regs.pc + 1 &&& 0x7FFF)) (u.prg (u.regs.pc + 2 &&& 0x7FFF)) { u.regs with pc := u.regs.pc + 1 })
    (ha : ¬ ea (u.prg (u.regs.pc + 1 &&& 0x7FFF)) (u.prg (u.regs.pc + 2 &&& 0x7FFF)) { u.regs with pc := u.regs.pc + 1 } < 0x2000)
    (hw : storeOk (ea (u.prg (u.regs.pc + 1 &&& 0x7FFF)) (u.prg (u.regs.pc + 2 &&& 0x7FFF)) { u.regs with pc := u.regs.pc + 1 })
      (sel u.regs) = true)
    (hcw : Plan.Mach.isCtrl (ea (u.prg (u.regs.pc + 1 &&& 0x7FFF)) (u.prg (u.regs.pc + 2 &&& 0x7FFF)) { u.regs with pc := u.regs.pc + 1 }) = true →
      sel u.regs &&& 0x80 = 0) :
    RelM c0 (CPU.step.run t).2 { u with regs := { u.regs with pc := u.regs.pc + 3 } } := by
  have hf := h.fetch h0
  rw [step_split, hf.1, hop, htail]
  generalize (CPU.fetch.run t).2 = t1 at hf
  have e1 : u.regs.pc + 1 + 1 = u.regs.pc + 2 := by bv_decide (config := { enums := false })
  have hA1 := hA c0 t1 _ hf.2 (by dsimp only; revert h0 h2; bv_decide (config := { enums := false }))
    (by dsimp only; revert h0 h2; bv_decide (config := { enums := false })) (by simpa only [e1] using hok)
  have e : u.regs.pc + 1 + 2 = u.regs.pc + 3 := by bv_decide (config := { enums := false })
  simp only [e, e1] at hA1
  have hreg : Bus.regs (A t1).2 = { u.regs with pc := u.regs.pc + 3 } := hA1.2.regs
  rw [hA1.1, hreg, hsel]
  have hw' := hA1.2.write _ _ ha hw hcw
  rw [checks_id hw' hi]
  exact hw'

theorem step_load {t : Plan.Mach δ} {u : Plain} {op : UInt8} {A} {sz : UInt16} {ok} {set : UInt8 → StateM (Plan.Mach δ) Unit}
    {f : Regs → UInt8 → Regs}
    (hA : AddrAny A sz ok)
    (htail : ∀ t : Plan.Mach δ, ((CPU.stepTail op).run t).2 =
      (checks.run ((set (Plan.Mach.read (A t).2 (A t).1).1).run (Plan.Mach.read (A t).2 (A t).1).2).2).2)
    (hset : ∀ x y v, RelM c0 x y → RelM c0 ((set v).run x).2 { y with regs := f y.regs v })
    (h : RelM c0 t u) (h0 : 0x8000 ≤ u.regs.pc) (h2 : u.regs.pc ≤ 0xFFF0) (hop : u.prg (u.regs.pc &&& 0x7FFF) = op)
    (hok : ok { u with regs := { u.regs with pc := u.regs.pc + 1 } })
    (hi : ∀ v, (f { u.regs with pc := u.regs.pc + (1 + sz) } v).p &&& 4 ≠ 0) :
    ∃ v, RelM c0 (CPU.step.run t).2 { u with regs := f { u.regs with pc := u.regs.pc + (1 + sz) } v } := by
  have hf := h.fetch h0
  rw [step_split, hf.1, hop, htail]
  generalize (CPU.fetch.run t).2 = t1 at hf
  have hA1 := hA c0 t1 _ hf.2 (by dsimp only; revert h0 h2; bv_decide (config := { enums := false }))
    (by dsimp only; revert h0 h2; bv_decide (config := { enums := false })) hok
  have hr := hA1.2.read (A t1).1 hA1.1
  refine ⟨(Plan.Mach.read (A t1).2 (A t1).1).1, ?_⟩
  generalize Plan.Mach.read (A t1).2 (A t1).1 = q at hr
  have hset' := hset _ _ q.1 hr
  have e : u.regs.pc + 1 + sz = u.regs.pc + (1 + sz) := by bv_decide (config := { enums := false })
  simp only [e] at hset'
  rw [checks_id hset' (hi q.1)]
  exact hset'

section tails
variable (t : Plan.Mach δ)
theorem tail_ad : ((CPU.stepTail 0xAD).run t).2 =
    (checks.run ((CPU.setA (Plan.Mach.read (CPU.fetch16.run t).2 (CPU.fetch16.run t).1).1).run (Plan.Mach.read (CPU.fetch16.run t).2 (CPU.fetch16.run t).1).2).2).2 := rfl
theorem tail_ae : ((CPU.stepTail 0xAE).run t).2 =
    (checks.run ((CPU.setX (Plan.Mach.read (CPU.fetch16.run t).2 (CPU.fetch16.run t).1).1).run (Plan.Mach.read (CPU.fetch16.run t).2 (CPU.fetch16.run t).1).2).2).2 := rfl
theorem tail_ac : ((CPU.stepTail 0xAC).run t).2 =
    (checks.run ((CPU.setY (Plan.Mach.read (CPU.fetch16.run t).2 (CPU.fetch16.run t).1).1).run (Plan.Mach.read (CPU.fetch16.run t).2 (CPU.fetch16.run t).1).2).2).2 := rfl
theorem tail_bd : ((CPU.stepTail 0xBD).run t).2 =
    (checks.run ((CPU.setA (Plan.Mach.read ((CPU.aAbsX false).run t).2 ((CPU.aAbsX false).run t).1).1).run (Plan.Mach.read ((CPU.aAbsX false).run t).2 ((CPU.aAbsX false).run t).1).2).2).2 := rfl
theorem tail_b9 : ((CPU.stepTail 0xB9).run t).2 =
    (checks.run ((CPU.setA (Plan.Mach.read ((CPU.aAbsY false).run t).2 ((CPU.aAbsY false).run t).1).1).run (Plan.Mach.read ((CPU.aAbsY false).run t).2 ((CPU.aAbsY false).run t).1).2).2).2 := rfl
theorem tail_be : ((CPU.stepTail 0xBE).run t).2 =
    (checks.run ((CPU.setX (Plan.Mach.read ((CPU.aAbsY false).run t).2 ((CPU.aAbsY false).run t).1).1).run (Plan.Mach.read ((CPU.aAbsY false).run t).2 ((CPU.aAbsY false).run t).1).2).2).2 := rfl
theorem tail_bc : ((CPU.stepTail 0xBC).run t).2 =
    (checks.run ((CPU.setY (Plan.Mach.read ((CPU.aAbsX false).run t).2 ((CPU.aAbsX false).run t).1).1).run (Plan.Mach.read ((CPU.aAbsX false).run t).2 ((CPU.aAbsX false).run t).1).2).2).2 := rfl
theorem tail_8d : ((CPU.stepTail 0x8D).run t).2 =
    (checks.run (Plan.Mach.write (CPU.fetch16.run t).2 (CPU.fetch16.run t).1 (Bus.regs (CPU.fetch16.run t).2).a)).2 := rfl
theorem tail_8e : ((CPU.stepTail 0x8E).run t).2 =
    (checks.run (Plan.Mach.write (CPU.fetch16.run t).2 (CPU.fetch16.run t).1 (Bus.regs (CPU.fetch16.run t).2).x)).2 := rfl
theorem tail_8c : ((CPU.stepTail 0x8C).run t).2 =
    (checks.run (Plan.Mach.write (CPU.fetch16.run t).2 (CPU.fetch16.run t).1 (Bus.regs (CPU.fetch16.run t).2).y)).2 := rfl
theorem tail_9d : ((CPU.stepTail 0x9D).run t).2 =
    (checks.run (Plan.Mach.write ((CPU.aAbsX true).run t).2 ((CPU.aAbsX true).run t).1 (Bus.regs ((CPU.aAbsX true).run t).2).a)).2 := rfl
attribute [local irreducible] CPU.aIndY in
theorem tail_b1 : ((CPU.stepTail 0xB1).run t).2 =
    (checks.run ((CPU.setA (Plan.Mach.read ((CPU.aIndY false).run t).2 ((CPU.aIndY false).run t).1).1).run (Plan.Mach.read ((CPU.aIndY false).run t).2 ((CPU.aIndY false).run t).1).2).2).2 := rfl
end tails

/-! ### The per-state conditions -/

def ioOkState (k : Kind) (b1 b2 : UInt8) (r : Regs) : Bool :=
  let bse := base b1 b2
  match k with
  | .store .a .abs => storeOk bse r.a
  | .store .x .abs => storeOk bse r.x
  | .store .y .abs => storeOk bse r.y
  | .store .a .absx => dummyOf bse (bse + r.x.toUInt16) != 0x4015 && storeOk (bse + r.x.toUInt16) r.a
  | _ => false

def loadOkState (k : Kind) (b1 b2 : UInt8) (r : Regs) (hi : UInt8) : Bool :=
  let bse := base b1 b2
  match k with
  | .load _ .abs => bse != 0x4015
  | .load _ .absx => idxOk bse r.x
  | .load _ .absy => idxOk bse r.y
  | .load .a .indy => hi != 0x3F && hi != 0x40
  | _ => false

theorem pc_ops {u : Plain} (h0 : 0x8000 ≤ u.regs.pc) (h2 : u.regs.pc ≤ 0xFFF0) :
    u.regs.pc + 1 + 1 = u.regs.pc + 2 := by bv_decide (config := { enums := false })

theorem ctrl_of_ok {A : UInt16} {v : UInt8} (h : (decide (16384 ≤ A) = true ∨ ¬A &&& 7 = 0) ∨ v &&& 128 = 0) :
    Plan.Mach.isCtrl A = true → v &&& 0x80 = 0 := by
  intro hc
  simp only [Plan.Mach.isCtrl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases h with (h | h) | h
  · have : 16384 ≤ A := by simpa using h
    obtain ⟨⟨_, h2⟩, _⟩ := hc
    exact absurd (UInt16.lt_of_lt_of_le h2 this) (UInt16.lt_irrefl _)
  · exact absurd hc.2 h
  · exact h

/-- One hardware store on `Mach`: RAM is kept, the registers go as `eval` says, no guard trips. -/
theorem io_step {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (h0 : 0x8000 ≤ u.regs.pc) (h2 : u.regs.pc ≤ 0xFFF0)
    (hk : ioKind (decode (u.prg (u.regs.pc &&& 0x7FFF))) = true)
    (hok : ioAddrOk (decode (u.prg (u.regs.pc &&& 0x7FFF))) (u.prg (u.regs.pc + 1 &&& 0x7FFF)) (u.prg (u.regs.pc + 2 &&& 0x7FFF)) u.regs = true)
    (hm : ioOkState (decode (u.prg (u.regs.pc &&& 0x7FFF))) (u.prg (u.regs.pc + 1 &&& 0x7FFF)) (u.prg (u.regs.pc + 2 &&& 0x7FFF)) u.regs = true)
    (hi : u.regs.p &&& 4 ≠ 0) :
    RelM c0 (CPU.step.run t).2
      { u with regs := (eval (decode (u.prg (u.regs.pc &&& 0x7FFF))) (u.prg (u.regs.pc + 1 &&& 0x7FFF)) (u.prg (u.regs.pc + 2 &&& 0x7FFF)) u.regs 0 0 0).regs } := by
  have e1 := pc_ops h0 h2
  generalize hop : u.prg (u.regs.pc &&& 0x7FFF) = op at *
  generalize hb1 : u.prg (u.regs.pc + 1 &&& 0x7FFF) = b1 at *
  generalize hb2 : u.prg (u.regs.pc + 2 &&& 0x7FFF) = b2 at *
  have hb1' : u.prg ({ u.regs with pc := u.regs.pc + 1 }.pc &&& 0x7FFF) = b1 := hb1
  have hb2' : u.prg ({ u.regs with pc := u.regs.pc + 1 }.pc + 1 &&& 0x7FFF) = b2 := by
    show u.prg (u.regs.pc + 1 + 1 &&& 0x7FFF) = b2; rw [e1]; exact hb2
  rcases io_ops op hk with rfl | rfl | rfl | rfl
  · have hd : decode 0x8D = .store .a .abs := by decide
    simp only [hd] at hok hm ⊢
    simp only [ioAddrOk, operandAddr, ea, regOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq] at hok
    have ha : ¬ base b1 b2 < 0x2000 := by have := hok.1.1; revert this; bv_decide (config := { enums := false })
    have hv := step_store (sel := Regs.a) (addr_abs (δ := δ)) tail_8d (fun _ => rfl) h h0 h2 hop hi trivial
      (by rw [hb1, hb2]; exact ha) (by rw [hb1, hb2]; exact hm) (by rw [hb1, hb2]; exact ctrl_of_ok hok.2)
    exact hv.congr rfl rfl rfl
  · have hd : decode 0x8E = .store .x .abs := by decide
    simp only [hd] at hok hm ⊢
    simp only [ioAddrOk, operandAddr, ea, regOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq] at hok
    have ha : ¬ base b1 b2 < 0x2000 := by have := hok.1.1; revert this; bv_decide (config := { enums := false })
    have hv := step_store (sel := Regs.x) (addr_abs (δ := δ)) tail_8e (fun _ => rfl) h h0 h2 hop hi trivial
      (by rw [hb1, hb2]; exact ha) (by rw [hb1, hb2]; exact hm) (by rw [hb1, hb2]; exact ctrl_of_ok hok.2)
    exact hv.congr rfl rfl rfl
  · have hd : decode 0x8C = .store .y .abs := by decide
    simp only [hd] at hok hm ⊢
    simp only [ioAddrOk, operandAddr, ea, regOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq] at hok
    have ha : ¬ base b1 b2 < 0x2000 := by have := hok.1.1; revert this; bv_decide (config := { enums := false })
    have hv := step_store (sel := Regs.y) (addr_abs (δ := δ)) tail_8c (fun _ => rfl) h h0 h2 hop hi trivial
      (by rw [hb1, hb2]; exact ha) (by rw [hb1, hb2]; exact hm) (by rw [hb1, hb2]; exact ctrl_of_ok hok.2)
    exact hv.congr rfl rfl rfl
  · have hd : decode 0x9D = .store .a .absx := by decide
    simp only [hd] at hok hm ⊢
    simp only [ioAddrOk, operandAddr, ea, regOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq] at hok
    simp only [ioOkState, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
    have ha : ¬ base b1 b2 + u.regs.x.toUInt16 < 0x2000 := by have := hok.1.1; revert this; bv_decide (config := { enums := false })
    have hv := step_store (sel := Regs.a) (addr_absx (δ := δ) true) tail_9d (fun _ => rfl) h h0 h2 hop hi
      (by show dummyOf (base _ _) _ ≠ _; first | (rw [hb1', hb2']; exact hm.1) | (rw [hb2]; exact hm.1) | simpa [e1, hb1, hb2] using hm.1)
      (by rw [hb1, hb2]; exact ha) (by rw [hb1, hb2]; exact hm.2) (by rw [hb1, hb2]; exact ctrl_of_ok hok.2)
    exact hv.congr rfl rfl rfl

theorem op1_next (u : Plain) : op1 { u with regs := { u.regs with pc := u.regs.pc + 1 } } = u.prg (u.regs.pc + 1 &&& 0x7FFF) := rfl
theorem op2_next (u : Plain) (h0 : 0x8000 ≤ u.regs.pc) (h2 : u.regs.pc ≤ 0xFFF0) :
    op2 { u with regs := { u.regs with pc := u.regs.pc + 1 } } = u.prg (u.regs.pc + 2 &&& 0x7FFF) := by
  show u.prg (u.regs.pc + 1 + 1 &&& 0x7FFF) = _
  rw [pc_ops h0 h2]

/-- A load that may read anywhere but `$4015`, on `Mach`: some value was read, the registers go as `eval` says, RAM
is kept, no guard trips. -/
theorem load_step {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (h0 : 0x8000 ≤ u.regs.pc) (h2 : u.regs.pc ≤ 0xFFF0)
    (hk : anyLoad (decode (u.prg (u.regs.pc &&& 0x7FFF))) = true)
    (hm : loadOkState (decode (u.prg (u.regs.pc &&& 0x7FFF))) (u.prg (u.regs.pc + 1 &&& 0x7FFF)) (u.prg (u.regs.pc + 2 &&& 0x7FFF))
      u.regs (Plain.memRead u.ram u.prg (u.prg (u.regs.pc + 1 &&& 0x7FFF) + 1).toUInt16) = true)
    (hi : ∀ v : UInt8, nz u.regs.p v &&& 4 ≠ 0) :
    ∃ v, RelM c0 (CPU.step.run t).2
      { u with regs := (eval (decode (u.prg (u.regs.pc &&& 0x7FFF))) 0 0 u.regs 0 0 v).regs } := by
  have o1 := op1_next u
  have o2 := op2_next u h0 h2
  generalize hop : u.prg (u.regs.pc &&& 0x7FFF) = op at *
  rcases load_ops op hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd : decode 0xAD = .load .a .abs := by decide
    simp only [hd, loadOkState, bne_iff_ne, ne_eq] at hm ⊢
    obtain ⟨v, hv⟩ := step_load (f := fun r v => { r with a := v, p := nz r.p v }) (any_abs (δ := δ)) tail_ad
      (fun _ _ v h => h.setA v) h h0 h2 hop (by show base _ _ ≠ _; rw [o1, o2]; exact hm) (fun v => hi v)
    exact ⟨v, hv.congr rfl rfl rfl⟩
  · have hd : decode 0xAE = .load .x .abs := by decide
    simp only [hd, loadOkState, bne_iff_ne, ne_eq] at hm ⊢
    obtain ⟨v, hv⟩ := step_load (f := fun r v => { r with x := v, p := nz r.p v }) (any_abs (δ := δ)) tail_ae
      (fun _ _ v h => h.setX v) h h0 h2 hop (by show base _ _ ≠ _; rw [o1, o2]; exact hm) (fun v => hi v)
    exact ⟨v, hv.congr rfl rfl rfl⟩
  · have hd : decode 0xAC = .load .y .abs := by decide
    simp only [hd, loadOkState, bne_iff_ne, ne_eq] at hm ⊢
    obtain ⟨v, hv⟩ := step_load (f := fun r v => { r with y := v, p := nz r.p v }) (any_abs (δ := δ)) tail_ac
      (fun _ _ v h => h.setY v) h h0 h2 hop (by show base _ _ ≠ _; rw [o1, o2]; exact hm) (fun v => hi v)
    exact ⟨v, hv.congr rfl rfl rfl⟩
  · have hd : decode 0xBD = .load .a .absx := by decide
    simp only [hd, loadOkState] at hm ⊢
    obtain ⟨v, hv⟩ := step_load (f := fun r v => { r with a := v, p := nz r.p v }) (any_absx (δ := δ) false) tail_bd
      (fun _ _ v h => h.setA v) h h0 h2 hop (by show idxOk (base _ _) _ = true; rw [o1, o2]; exact hm) (fun v => hi v)
    exact ⟨v, hv.congr rfl rfl rfl⟩
  · have hd : decode 0xB1 = .load .a .indy := by decide
    simp only [hd, loadOkState, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm ⊢
    obtain ⟨v, hv⟩ := step_load (f := fun r v => { r with a := v, p := nz r.p v }) (any_indy (δ := δ)) tail_b1
      (fun _ _ v h => h.setA v) h h0 h2 hop (by show _ ∧ _; rw [o1]; exact hm) (fun v => hi v)
    exact ⟨v, hv.congr rfl rfl rfl⟩
  · have hd : decode 0xB9 = .load .a .absy := by decide
    simp only [hd, loadOkState] at hm ⊢
    obtain ⟨v, hv⟩ := step_load (f := fun r v => { r with a := v, p := nz r.p v }) (any_absy (δ := δ) false) tail_b9
      (fun _ _ v h => h.setA v) h h0 h2 hop (by show idxOk (base _ _) _ = true; rw [o1, o2]; exact hm) (fun v => hi v)
    exact ⟨v, hv.congr rfl rfl rfl⟩
  · have hd : decode 0xBE = .load .x .absy := by decide
    simp only [hd, loadOkState] at hm ⊢
    obtain ⟨v, hv⟩ := step_load (f := fun r v => { r with x := v, p := nz r.p v }) (any_absy (δ := δ) false) tail_be
      (fun _ _ v h => h.setX v) h h0 h2 hop (by show idxOk (base _ _) _ = true; rw [o1, o2]; exact hm) (fun v => hi v)
    exact ⟨v, hv.congr rfl rfl rfl⟩
  · have hd : decode 0xBC = .load .y .absx := by decide
    simp only [hd, loadOkState] at hm ⊢
    obtain ⟨v, hv⟩ := step_load (f := fun r v => { r with y := v, p := nz r.p v }) (any_absx (δ := δ) false) tail_bc
      (fun _ _ v h => h.setY v) h h0 h2 hop (by show idxOk (base _ _) _ = true; rw [o1, o2]; exact hm) (fun v => hi v)
    exact ⟨v, hv.congr rfl rfl rfl⟩

/-! ## From the box checks to the per-state conditions -/

set_option maxHeartbeats 1000000 in
theorem ioOk_of_box {rom : UInt16 → UInt8} {prot : UInt16 → Bool} {g : Global} {ram0 : UInt16 → UInt8} {b : Box} {u : Plain}
    (hb : Holds prot g ram0 b u) (h : ioOkBox rom b = true) :
    ioOkState (decode (rom u.regs.pc)) (rom (u.regs.pc + 1)) (rom (u.regs.pc + 2)) u.regs = true := by
  have ha := VS.mem_elems hb.a
  have hx := VS.mem_elems hb.x
  have hy := VS.mem_elems hb.y
  rw [hb.pc]
  unfold ioOkBox at h
  unfold ioOkState
  generalize decode (rom b.pc) = k at h ⊢
  generalize base (rom (b.pc + 1)) (rom (b.pc + 2)) = bse at h ⊢
  cases k with
  | store r m =>
    cases r <;> cases m <;> simp only [List.all_eq_true, Bool.and_eq_true, Bool.false_eq_true] at h ⊢ <;>
      first
      | exact h _ ha
      | exact h _ hx
      | exact h _ hy
      | exact ⟨(h _ hx).1, (h _ hx).2 _ ha⟩
  | _ => simp at h

set_option maxHeartbeats 1000000 in
theorem loadOk_of_box {rom : UInt16 → UInt8} {prot : UInt16 → Bool} {g : Global} {ram0 : UInt16 → UInt8} {b : Box} {u : Plain}
    (hc : Code rom u) (hb : Holds prot g ram0 b u) (h : loadOkBox rom g b = true) :
    loadOkState (decode (rom u.regs.pc)) (rom (u.regs.pc + 1)) (rom (u.regs.pc + 2)) u.regs
      (Plain.memRead u.ram u.prg (rom (u.regs.pc + 1) + 1).toUInt16) = true := by
  have hx := VS.mem_elems hb.x
  have hy := VS.mem_elems hb.y
  have hr := VS.mem_elems (readVS_sound hc hb (rom (u.regs.pc + 1) + 1).toUInt16)
  rw [hb.pc] at hr ⊢
  unfold loadOkBox at h
  unfold loadOkState
  generalize decode (rom b.pc) = k at h ⊢
  generalize Plain.memRead u.ram u.prg (rom (b.pc + 1) + 1).toUInt16 = hi at hr ⊢
  cases k with
  | load r m =>
    cases r <;> cases m <;> simp only [List.all_eq_true, Bool.false_eq_true] at h ⊢ <;>
      first
      | exact h
      | exact h _ hx
      | exact h _ hy
      | exact h _ hr
  | _ => simp at h

/-! ## The invariant on `Mach δ` -/

/-- A `Mach` state whose `Plain` component some box of `T` allows. Nothing is said about the device or `ctrl`. -/
def MInv (rom : UInt16 → UInt8) (prot : UInt16 → Bool) (g : Global) (ram0 : UInt16 → UInt8) (T : Table)
    (t : Plan.Mach δ) : Prop :=
  Code rom t.p ∧ Inv prot g ram0 T t.p

theorem inv_of_rel {prot : UInt16 → Bool} {g : Global} {ram0 : UInt16 → UInt8} {T : Table} {t : Plan.Mach δ} {u : Plain}
    (h : RelM c0 t u) (hi : Inv prot g ram0 T u) : Inv prot g ram0 T t.p := by
  obtain ⟨b, hbm, hb⟩ := hi
  have hr := h.regs
  refine ⟨b, by rw [hr]; exact hbm, ?_⟩
  exact { pc := by rw [hr]; exact hb.pc
          sp := by rw [hr]; exact hb.sp
          a := by rw [hr]; exact hb.a
          x := by rw [hr]; exact hb.x
          y := by rw [hr]; exact hb.y
          p := by rw [hr]; exact hb.p
          i := by rw [hr]; exact hb.i
          bad := h.bad
          cells := by rw [h.ram]; exact hb.cells
          glob := by rw [h.ram]; exact hb.glob
          frame := by rw [h.ram]; exact hb.frame }

theorem code_of_rel {rom : UInt16 → UInt8} {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (hc : Code rom u) : Code rom t.p := by
  intro a ha; rw [h.prg]; exact hc a ha

theorem relM_self (t : Plan.Mach δ) (hb : t.p.bad = false) : RelM t.ctrl t t.p := ⟨rfl, rfl, rfl, hb, Or.inl rfl⟩

private theorem nz_i (p v : UInt8) (h : p &&& 4 ≠ 0) : nz p v &&& 4 ≠ 0 := by
  simp only [nz, CPU.FN, CPU.FZ]
  revert h
  bv_decide (config := { enums := false })

/-- **Soundness of `checkM` on `Mach δ`.** One instruction: a table `checkM` accepts keeps the invariant, unless the
state sits at an exit. In particular the `Plain` component is never `bad`. Any device. -/
theorem minv_step {rom : UInt16 → UInt8} {exit prot : UInt16 → Bool} {g : Global} {T : Table} {ram0 : UInt16 → UInt8}
    {t : Plan.Mach δ} (hchk : checkM rom exit prot g T = true) (h : MInv rom prot g ram0 T t)
    (hx : exit t.p.regs.pc = false) (hA : AssumedOk g (CPU.step.run t).2.p.ram) :
    MInv rom prot g ram0 T (CPU.step.run t).2 ∧
      ((CPU.step.run t).2.ctrl = t.ctrl ∨ (CPU.step.run t).2.ctrl &&& 0x80 = 0) := by
  obtain ⟨hc, b, hbm, hb⟩ := h
  have hbox := by
    simp only [checkM, boxM, List.all_eq_true, List.mem_range] at hchk
    exact hchk _ (table_at_lt t.p.regs.pc) b hbm
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hbox
  obtain ⟨_, hstep⟩ := hbox
  rw [← hb.pc] at hstep
  have hrel := relM_self t hb.bad
  rcases hstep with h1 | ((⟨h1, h1'⟩ | h1) | ⟨h1, h1'⟩)
  · rw [hx] at h1; simp at h1
  · -- a load that may read anywhere
    have hpcb := hb.pc
    have hok := loadOk_of_box hc hb h1'
    unfold loadBox at h1
    simp only [← hpcb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at h1
    obtain ⟨⟨⟨⟨h0, h2⟩, hk⟩, _⟩, cand, hcm, hcov⟩ := h1
    have hprg : t.p.prg (t.p.regs.pc &&& 0x7FFF) = rom t.p.regs.pc := hc _ h0
    have hb1 : t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) = rom (t.p.regs.pc + 1) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hb2 : t.p.prg (t.p.regs.pc + 2 &&& 0x7FFF) = rom (t.p.regs.pc + 2) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    obtain ⟨v, hv⟩ := load_step hrel h0 h2 (by rw [hprg]; exact hk) (by rw [hprg, hb1, hb2]; exact hok)
      (fun v => nz_i _ v hb.i)
    rw [hprg] at hv
    generalize hkk : decode (rom t.p.regs.pc) = k at *
    have hnext : (eval k 0 0 t.p.regs 0 0 v).regs.pc = (match (generalizing := false) k with | .load _ m => t.p.regs.pc + m.size | _ => t.p.regs.pc) := by
      cases k with
      | load r m => cases r <;> cases m <;> simp [anyLoad] at hk <;> rfl
      | _ => simp [anyLoad] at hk
    refine ⟨⟨code_of_rel hv hc, inv_of_rel hv ⟨cand, ?_, ?_⟩⟩, hv.ctrl⟩
    · show cand ∈ T.at (eval k 0 0 t.p.regs 0 0 v).regs.pc
      rw [hnext]; exact hcm
    · refine load_holds (v := v) hcov hb hnext ?_ ?_ ?_ ?_ ?_ <;>
        (cases k with
         | load r m => cases r <;> cases m <;> simp [anyLoad] at hk <;> first | rfl | (intro h; first | rfl | simp [writesA, writesX, writesY] at h)
         | _ => simp [anyLoad] at hk)
  · -- an ordinary box: the `Plain` step, through the transfer lemma
    obtain ⟨hcode, c, hcm, hcb⟩ := inv_step_box h1 hc hb
    have e := step_p t hcb.bad
    rw [e] at hA
    show (Code rom (CPU.step.run t).2.p ∧ Inv prot g ram0 T (CPU.step.run t).2.p) ∧ _
    rw [e]
    exact ⟨⟨hcode, c, hcm, hcb.holds hA⟩, Or.inl (step_ctrl t hcb.bad)⟩
  · -- a hardware store
    have hok := ioOk_of_box hb h1'
    obtain ⟨h0, h2, hk, hio, hinv⟩ := io_box_next hc hb h1
    have hprg : t.p.prg (t.p.regs.pc &&& 0x7FFF) = rom t.p.regs.pc := hc _ h0
    have hb1 : t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) = rom (t.p.regs.pc + 1) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hb2 : t.p.prg (t.p.regs.pc + 2 &&& 0x7FFF) = rom (t.p.regs.pc + 2) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hv := io_step hrel h0 h2 hk hio (by rw [hprg, hb1, hb2]; exact hok) hb.i
    exact ⟨⟨code_of_rel hv hc, inv_of_rel hv hinv⟩, hv.ctrl⟩

end Smb.Mach
