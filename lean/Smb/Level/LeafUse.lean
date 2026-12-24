import Smb.Level.Region
import Smb.Sim.LeafS
import Smb.Sim.Reader.LevelFrame

/-!
# The leaves as segments

`Smb.Sim.Leaf.Spec` is a routine of the handler with a checked box table, its entry conditions and its
footprint. Those tables hold for every device and carry no level data, so one check serves every
level. `Thru.of_leaf` turns a checked leaf into a segment. The sound engine, the pads, the sprite
shuffle, the empty enemy loop, the drawing routines and the idle parser come from here.

`quiet` asks that the cells the event reads are protected. For 1-1 that is one `native_decide` on the
leaf's text, not on its table.
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sim.Leaf

variable {S : Spec} {V : List UInt16} {c : Plan.Core}

/-- The leaf keeps away from the program counters a segment may not visit. -/
def leafAway (V : List UInt16) (L : Leaf.Spec) : Bool :=
  L.dom.all fun a => a != 0x90CC && a != 0x8178 && a != Plan.idlePC && a != L.stop && !V.contains a

/-- What a leaf leaves behind. -/
structure LeafOut (L : Leaf.Spec) (s' : UInt8) (c c' : Plan.Core) : Prop where
  here : At L.stop s' c'
  post : L.Q c.p.ram c'.p.ram
  frame : ∀ a < 0x800, L.F a = false → ¬ stackArea L.s (L.depth + 2) a → c'.p.ram a = c.p.ram a

private theorem region_of_leaf {L : Leaf.Spec} (hchk : checkM Slice.rom L.cfg.exitFn L.cfg.protFn Slice.G0 L.T = true)
    (hex : L.cfg.exit = [L.stop]) (hrmw : Slice.allBoxes L.T Slice.rmwOkBox = true)
    (hdom : Slice.allBoxes L.T (fun b => b.pc == L.stop || L.dom.contains b.pc) = true)
    (away : leafAway V L = true) : regionOk (L.stop :: V) L.cfg.exitFn L.cfg.protFn Slice.G0 L.T = true := by
  simp only [regionOk, Bool.and_eq_true]
  refine ⟨hchk, ?_⟩
  simp only [Slice.allBoxes, List.all_eq_true, List.mem_range] at hrmw hdom ⊢
  intro n hn b hb
  have h1 := hrmw n hn b hb
  have h2 := hdom n hn b hb
  simp only [Config.C.exitFn, hex, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    List.contains_eq_mem, decide_eq_true_eq] at h2 ⊢
  rcases h2 with h2 | h2
  · exact Or.inl (List.mem_singleton.2 h2)
  · have := List.all_eq_true.mp away _ h2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := this
    right
    simp [stepBoxOk, h1, a1, a2, a3, a4, a5]

/-- A segment from a leaf's check, with its values from the leaf's contract `seg`. -/
private theorem of_parts {L : Leaf.Spec} {s' : UInt8} (hchk : checkM Slice.rom L.cfg.exitFn L.cfg.protFn Slice.G0 L.T = true)
    (hex : L.cfg.exit = [L.stop]) (hent : L.alts.all (fun cs => entryIn Slice.G0 L.T (L.entry cs)) = true)
    (hrmw : Slice.allBoxes L.T Slice.rmwOkBox = true)
    (hdom : Slice.allBoxes L.T (fun b => b.pc == L.stop || L.dom.contains b.pc) = true)
    (seg : SegOk (fun c => At L.site L.s c ∧ L.R c.p.regs ∧ L.P c.p.ram) L.Dom L.stop (fun c c' => At L.stop s' c' ∧
      L.Q c.p.ram c'.p.ram ∧ ∀ a < 0x800, L.F a = false → ¬ stackArea L.s (L.depth + 2) a → c'.p.ram a = c.p.ram a))
    (away : leafAway V L = true) (hat : At L.site L.s c) (hr : L.R c.p.regs) (hp : L.P c.p.ram)
    (quiet : ∀ r : Ram, (∀ i, L.cfg.protFn i = true → r i = c.p.ram i) → S.out r = false) :
    Thru S (L.stop :: V) c (LeafOut L s' c) := by
  obtain ⟨cs, hcs, hcells⟩ := hp
  have h := Thru.of_table (S := S) (region_of_leaf hchk hex hrmw hdom away) (List.all_eq_true.mp hent cs hcs) hat.code hat.nmiOff
    (entry_holds L hat hr hcells) (fun _ _ _ => assumedOk_of_top rfl rfl _) quiet
  refine (h.segOk seg ⟨hat, hr, ⟨cs, hcs, hcells⟩⟩ List.mem_cons_self fun c' x => ?_).mono
    fun c' x => ⟨x.2.1, x.2.2.1, x.2.2.2⟩
  simpa [Config.C.exitFn, hex] using x.pc

/-- **A leaf is a segment.** -/
theorem Thru.of_leaf {L : Leaf.Spec} (h : L.check = true) (away : leafAway V L = true) (hat : At L.site L.s c)
    (hr : L.R c.p.regs) (hp : L.P c.p.ram)
    (quiet : ∀ r : Ram, (∀ i, L.cfg.protFn i = true → r i = c.p.ram i) → S.out r = false) :
    Thru S (L.stop :: V) c (LeafOut L L.sOut c) := by
  have seg := segOk_of_check L h
  simp only [Leaf.Spec.check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, hex⟩, hent⟩, -⟩, hrmw⟩, hdomT⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact of_parts hchk hex hent hrmw hdomT seg away hat hr hp quiet

/-- The same for a leaf that ends with another stack pointer. -/
theorem Thru.of_leafS {L : Leaf.Spec} {s' : UInt8} (h : L.checkS s' = true) (away : leafAway V L = true) (hat : At L.site L.s c)
    (hr : L.R c.p.regs) (hp : L.P c.p.ram)
    (quiet : ∀ r : Ram, (∀ i, L.cfg.protFn i = true → r i = c.p.ram i) → S.out r = false) :
    Thru S (L.stop :: V) c (LeafOut L s' c) := by
  have seg := segOk_of_checkS L s' h
  simp only [Leaf.Spec.checkS, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, hex⟩, hent⟩, -⟩, hrmw⟩, hdomT⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact of_parts hchk hex hent hrmw hdomT seg away hat hr hp quiet

#print axioms Thru.of_leaf
end Smb.Level
