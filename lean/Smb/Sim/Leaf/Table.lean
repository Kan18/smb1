import Smb.Sim.Leaf
import Smb.Slice.Frame41
import Smb.Abs.Config

/-!
# A leaf contract from one box table

A plumbing leaf is a `jsr` at `site` with `S = s`. Its **spec** is a region config (entry at `site`, one exit at
`site + 3`, every RAM byte outside the footprint `prot`), the entry cell sets `pre`, the stack depth, and the list
`dom` of program counters the leaf may run at. `Spec.check` runs `checkM` (box-checker soundness on `Mach δ`, for
every device: `Smb.Mach.minv_step`) on the table the fixpoint computes, plus the facts the contract needs:

* the entry box is in the table, there is no box at `$90CC`, every box passes `rmwOkBox`;
* every box is at a PC of `dom` or at `site + 3`, and `site + 3` is not in `dom`;
* every box at `site + 3` has `S = s` and puts each `pre` cell back inside its entry set.

`leafOk_of_check` turns a passing check into `LeafOk site s depth Dom P F Q` of `Smb.Sim.Leaf` with
`P` = the `pre` cells are in their sets, `F` = not `prot` and not in the stack area, `Q old new` = `P new`.
-/
namespace Smb.Sim.Leaf
open Smb.Abs Smb.Mach Smb.Slice Smb.Plan Smb.Hardware

variable {δ : Type} [Device δ]

/-- Values of P with the I flag set. -/
def PI : VS := .set (((List.range 256).map Nat.toUInt8).filter fun v => v &&& 4 != 0)

theorem pi_all : (List.range 256).all (fun n => PI.mem n.toUInt8 == (n.toUInt8 &&& 4 != 0)) = true := by
  native_decide

theorem pi_mem (v : UInt8) (h : v &&& 4 ≠ 0) : PI.mem v = true := by
  have := pi_all
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  have e := this v.toNat (UInt8.toNat_lt v)
  have ex : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  rw [ex] at e
  rw [e]; simpa using h

/-- `stackArea`, as a `Bool`. -/
def stackB (s : UInt8) (d : Nat) (a : UInt16) : Bool :=
  decide (0x100 + s.toNat + 1 ≤ a.toNat + d) && decide (a.toNat ≤ 0x100 + s.toNat)

theorem stackB_iff (s : UInt8) (d : Nat) (a : UInt16) : stackB s d a = true ↔ stackArea s d a := by
  simp [stackB, stackArea]

/-- A plumbing leaf: where it is called, its stack, its entry condition, its config and its domain. -/
structure Spec where
  site : UInt16
  s : UInt8
  depth : Nat
  pre : List (UInt16 × VS)
  text : String
  dom : List UInt16
  /-- Alternative entry cells (one entry box each, on top of `pre`); `[]` means one entry with `pre` only. -/
  cases : List (List (UInt16 × VS)) := []
  /-- Alternatives for the post-condition `Q`, if not the entry's (cases used only to split the entry). -/
  post : Option (List (List (UInt16 × VS))) := none
  /-- Where the segment stops: the return address for a leaf. -/
  stop : UInt16 := site + 3
  /-- Entry register sets (all values for a leaf). -/
  a : VS := .top
  x : VS := .top
  y : VS := .top
  /-- The stack pointer at `stop` (`s` for a leaf; different for a segment that ends after a return). -/
  sOut : UInt8 := s

namespace Spec

def cfg (L : Spec) : Config.C := Config.parse L.text
def T (L : Spec) : Table := L.cfg.tableWith G0 Smb.prg

/-- The alternatives: the cases, or one empty case. -/
def alts (L : Spec) : List (List (UInt16 × VS)) := if L.cases.isEmpty then [[]] else L.cases
/-- The precondition: for some alternative, each `pre` cell and each cell of the alternative holds a value of its set. -/
def P (L : Spec) (ram : UInt16 → UInt8) : Prop := ∃ cs ∈ L.alts, ∀ c ∈ L.pre ++ cs, c.2.mem (ram c.1) = true
/-- The footprint: not protected, and not in the stack area (which `LeafOk` allows separately). -/
def F (L : Spec) (a : UInt16) : Bool := !L.cfg.protFn a && !stackB L.s (L.depth + 2) a
/-- The post alternatives: `post`, or the entry's. -/
def qalts (L : Spec) : List (List (UInt16 × VS)) := L.post.getD L.alts
/-- The postcondition: the precondition again (or the `post` alternatives). -/
def Q (L : Spec) (_old new : UInt16 → UInt8) : Prop := ∃ cs ∈ L.qalts, ∀ c ∈ L.pre ++ cs, c.2.mem (new c.1) = true
def Dom (L : Spec) (a : UInt16) : Bool := L.dom.contains a
/-- The entry registers are in their sets. -/
def R (L : Spec) (r : Regs) : Prop := L.a.mem r.a = true ∧ L.x.mem r.x = true ∧ L.y.mem r.y = true

def entry (L : Spec) (cs : List (UInt16 × VS)) : Box :=
  { pc := L.site, s := L.s, a := L.a, x := L.x, y := L.y, p := PI, cells := L.pre ++ cs }

/-- The exit boxes: `S` = `sOut`, the cells of `pre` and of some alternative back in their sets. -/
def exitOk (L : Spec) (b : Box) : Bool :=
  b.s == L.sOut && L.qalts.any fun cs => (L.pre ++ cs).all fun c => (readVS Smb.Slice.rom G0 b c.1).sub c.2

def check (L : Spec) : Bool :=
  checkM Smb.Slice.rom L.cfg.exitFn L.cfg.protFn G0 L.T && L.cfg.exit == [L.stop] &&
  L.alts.all (fun cs => entryIn G0 L.T (L.entry cs)) && (L.T.at 0x90CC).isEmpty && allBoxes L.T rmwOkBox &&
  allBoxes L.T (fun b => b.pc == L.stop || L.dom.contains b.pc) && !L.dom.contains L.stop &&
  (L.T.at L.stop).all L.exitOk &&
  L.qalts.all (fun cs => (L.pre ++ cs).all (fun c => decide (c.1 < 0x800))) &&
  decide (L.depth + 2 ≤ L.s.toNat)

end Spec

theorem entry_holds (L : Spec) {cs : List (UInt16 × VS)} {c : Plan.Core} (hat : At L.site L.s c)
    (hr : L.R c.p.regs) (hp : ∀ d ∈ L.pre ++ cs, d.2.mem (c.p.ram d.1) = true) {prot : UInt16 → Bool} :
    Holds prot G0 c.p.ram (L.entry cs) c.p where
  pc := hat.pc
  sp := hat.sp
  a := hr.1
  x := hr.2.1
  y := hr.2.2
  p := pi_mem _ hat.i
  i := hat.i
  bad := hat.bad
  cells := fun d hd => hp d hd
  glob := fun _ => rfl
  frame := fun _ _ => rfl

/-- NMIs stay off along the region. -/
theorem nmi_off {t : Plan.Mach δ} (h0 : t.ctrl &&& 0x80 = 0) :
    ∀ j, (∀ i, i < j → ((Plan.Mach.run (i + 1) t).ctrl = (Plan.Mach.run i t).ctrl ∨
      (Plan.Mach.run (i + 1) t).ctrl &&& 0x80 = 0)) → (Plan.Mach.run j t).ctrl &&& 0x80 = 0
  | 0, _ => h0
  | j + 1, h => by
    have ih := nmi_off h0 j (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rcases h j (Nat.lt_succ_self j) with e | e
    · rw [e]; exact ih
    · exact e

/-- **A passing check gives the segment contract**: from `At site s` with the entry registers and `P`, every
prefix before `stop` is `Good` and in `Dom`; at `stop`, `At stop sOut`, `Q`, and RAM is unchanged outside `F` and the
stack area. -/
theorem segOk_of_check (L : Spec) (h : L.check = true) :
    SegOk (fun c => At L.site L.s c ∧ L.R c.p.regs ∧ L.P c.p.ram) L.Dom L.stop (fun c c' => At L.stop L.sOut c' ∧
      L.Q c.p.ram c'.p.ram ∧ ∀ a < 0x800, L.F a = false → ¬ stackArea L.s (L.depth + 2) a → c'.p.ram a = c.p.ram a) := by
  simp only [Spec.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, hex⟩, hent⟩, h90⟩, hrmw⟩, hdomT⟩, hstop⟩, hexits⟩, hpre⟩, -⟩ := h
  rintro δ _ t ⟨hat, hr, ⟨cs, hcs, hp⟩⟩ k hk
  have hexF : ∀ a, L.cfg.exitFn a = (a == L.stop) := by
    intro a; simp only [Config.C.exitFn, hex, List.contains_cons, List.contains_nil, Bool.or_false]
  have hm0 : MInv Smb.Slice.rom L.cfg.protFn G0 t.p.ram L.T t := ⟨hat.code, inv_of_entry (List.all_eq_true.mp hent cs hcs) (entry_holds L hat hr hp)⟩
  have hreg := minv_run hchk rfl rfl t hm0
  have hnx : ∀ j, j ≤ k → ∀ i, i < j → L.cfg.exitFn (Plan.Mach.run i t).p.regs.pc = false := by
    intro j hj i hi
    rw [hexF]; have := hk i (by omega); simp only [pcAt] at this; simpa using this
  have hinv : ∀ j, j ≤ k → MInv Smb.Slice.rom L.cfg.protFn G0 t.p.ram L.T (Plan.Mach.run j t) :=
    fun j hj => (hreg j (hnx j hj)).1
  have hctrl : ∀ j, j ≤ k → (Plan.Mach.run j t).ctrl &&& 0x80 = 0 :=
    fun j hj => nmi_off hat.nmiOff j (hreg j (hnx j hj)).2
  -- a state of the region is in some box; facts per box
  have hbox : ∀ j, j ≤ k → ∃ b ∈ L.T.at (Plan.Mach.run j t).p.regs.pc,
      Holds L.cfg.protFn G0 t.p.ram b (Plan.Mach.run j t).p := fun j hj => (hinv j hj).2
  refine ⟨minv_bad (hinv k (Nat.le_refl _)), fun j hj => ?_, fun hs => ?_⟩
  · obtain ⟨b, hb, hh⟩ := hbox j (Nat.le_of_lt hj)
    have hcode := (hinv j (Nat.le_of_lt hj)).1
    have hok := allBoxes_at hrmw hb
    have hd := allBoxes_at hdomT hb
    have hpc : pcAt t j = b.pc := hh.pc
    refine ⟨⟨by rw [hpc, ← hh.pc]; exact pc_of_box hh hok, ?_, not_rmw_of_box hcode hh hok, ?_⟩, ?_⟩
    · intro e
      have : (Plan.Mach.run j t).p.regs.pc ≠ 0x90CC :=
        minv_pc_ne (hinv j (Nat.le_of_lt hj)) (by simpa using h90)
      exact this e
    · simp only [nmiOn, hctrl (j + 1) hj]; rfl
    · simp only [Spec.Dom]
      simp only [Bool.or_eq_true, beq_iff_eq] at hd
      rcases hd with e | e
      · exact absurd (hpc.trans (e.trans rfl)) (hk j hj)
      · rw [hpc]; exact e
  · -- at the return
    obtain ⟨b, hb, hh⟩ := hbox k (Nat.le_refl _)
    have hcode := (hinv k (Nat.le_refl _)).1
    have hpk : (Plan.Mach.run k t).p.regs.pc = L.stop := hs
    rw [hpk] at hb
    have he := List.all_eq_true.mp hexits b hb
    simp only [Spec.exitOk, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at he
    obtain ⟨hsb, cs', hcs', hcells⟩ := he
    refine ⟨⟨hpk, hcode, hh.bad, hh.i, hctrl k (Nat.le_refl _), hh.sp.trans hsb⟩, ⟨cs', hcs', ?_⟩, ?_⟩
    · intro c hc
      have hlt := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hpre cs' hcs') c hc)
      exact cell_mem hcode hh hlt (hcells c hc)
    · intro a _ hF hst
      have hprot : L.cfg.protFn a = true := by
        simp only [Spec.F, Bool.and_eq_false_iff, Bool.not_eq_false'] at hF
        rcases hF with e | e
        · exact e
        · exact absurd ((stackB_iff _ _ _).mp (by simpa using e)) hst
      exact hh.frame a hprot

/-- **A passing check gives the leaf contract**, for a spec that stops at the return address and takes any
registers. -/
theorem leafOk_of_check (L : Spec) (h : L.check = true) (hstop : L.stop = L.site + 3) (hso : L.sOut = L.s)
    (ha : L.a = .top) (hx : L.x = .top) (hy : L.y = .top) : LeafOk L.site L.s L.depth L.Dom L.P L.F L.Q := by
  intro δ _ t ⟨hat, _, hp⟩ k hk
  have := segOk_of_check L h δ t ⟨hat, by simp [Spec.R, ha, hx, hy, VS.mem], hp⟩ k (by rw [hstop]; exact hk)
  rw [hstop, hso] at this
  exact this

end Smb.Sim.Leaf
