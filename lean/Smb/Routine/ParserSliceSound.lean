import Smb.Routine.ParserSliceGraph

/-!
# `parserGraph_sound`: checked parser edges on the plain machine

`edge_sound`: take an edge case of a graph that `checkParserGraph` accepts, and a plain state at
`AreaParserCore` (`$93FC`, stack pointer `$F5`, entry status in `entryPs`) whose RAM holds the
edge's node values on the parser cells and its assumed environment values. Then:
* running to `$9503` takes exactly `e.n1` instructions and stores the edge's 13 metatiles into
  the block buffer column `e.base + 16 r` (`$0500..$069F`);
* the parser cells then hold one list `mid` (the same for both entry statuses);
* any plain state entering `IncrementColumnPos` (`$92DB`, `$F5`, status in `entryPs`) with `mid`
  in the parser cells reaches `$92F6` in `e.n2` instructions with the successor node's parser
  cells.

Nothing is assumed about the rest of RAM or about `A`, `X`, `Y`.
-/

namespace Smb.Routine.ParserSlice
open Smb Smb.Abs
set_option Elab.async false

theorem ramOfL_size : ∀ l : List (UInt16 × UInt8), (ramOfL l).size = 2048
  | [] => by simp [ramOfL]
  | (a, d) :: l => by simp [ramOfL, ramOfL_size l]

theorem knOfL_size : ∀ l : List (UInt16 × UInt8), (knOfL l).size = 2048
  | [] => by simp [knOfL]
  | (a, d) :: l => by simp [knOfL, knOfL_size l]

theorem ramOfL_spec : ∀ (l : List (UInt16 × UInt8)) (i : UInt16),
    (knOfL l).getD (i &&& 0x7FF).toNat false = true →
    ∃ a d, (a, d) ∈ l ∧ a &&& 0x7FF = i &&& 0x7FF ∧ (ramOfL l).getD (i &&& 0x7FF).toNat 0 = d
  | [], i, h => by
    simp only [knOfL, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split at h <;> simp at h
  | (a, d) :: l, i, h => by
    by_cases e : i &&& 0x7FF = a &&& 0x7FF
    · refine ⟨a, d, List.mem_cons_self, e.symm, ?_⟩
      simp only [ramOfL]; rw [e]
      exact getD_set_same _ _ _ _ (by rw [ramOfL_size]; exact idx_lt a)
    · have ne : (a &&& 0x7FF).toNat ≠ (i &&& 0x7FF).toNat := fun c => e (idx_eq c).symm
      simp only [knOfL] at h
      rw [getD_set_ne _ _ _ _ _ ne] at h
      obtain ⟨b, c, m, eb, ec⟩ := ramOfL_spec l i h
      refine ⟨b, c, List.mem_cons_of_mem _ m, eb, ?_⟩
      simp only [ramOfL]; rw [getD_set_ne _ _ _ _ _ ne]; exact ec

/-- A plain state holding the listed values is described by the entry machine. -/
theorem entry_KM {rom : UInt16 → UInt8} {pc : UInt16} {p : UInt8} {cells : List UInt16}
    {vals : List UInt8} {t : Plain} (hpc : t.regs.pc = pc) (hs : t.regs.s = entryS)
    (hp : t.regs.p = p) (code : Code rom t) (bad : t.bad = false)
    (hv : ∀ a d, (a, d) ∈ cells.zip vals → t.ram (a &&& 0x7FF) = d) :
    KM rom (entryKS pc p cells vals) t where
  pc := hpc
  s := hs
  p := hp
  a := fun h => absurd h (by simp [entryKS])
  x := fun h => absurd h (by simp [entryKS])
  y := fun h => absurd h (by simp [entryKS])
  ram := by
    intro i ki
    obtain ⟨a, d, m, ea, ed⟩ := ramOfL_spec _ i ki
    show t.ram (i &&& 0x7FF) = (ramOfL (cells.zip vals)).getD (i &&& 0x7FF).toNat 0
    rw [ed, ← ea]; exact hv a d m
  code := code
  bad := bad

theorem mem_zip_map {α β : Type} (f : α → β) : ∀ (l : List α) (a : α) (d : β),
    (a, d) ∈ l.zip (l.map f) → a ∈ l ∧ d = f a
  | [], _, _, h => by simp at h
  | x :: l, a, d, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨m, e⟩ := mem_zip_map f l a d h
      exact ⟨List.mem_cons_of_mem _ m, e⟩

/-- A projection read off a machine holds on every plain state it describes. -/
theorem proj_agree {rom : UInt16 → UInt8} {m : KS} {t : Plain} (h : KM rom m t) {cells : List UInt16}
    {vals : List UInt8} (hp : m.proj cells = some vals) :
    ∀ a d, (a, d) ∈ cells.zip vals → t.ram (a &&& 0x7FF) = d := by
  intro a d mem
  unfold KS.proj at hp
  split at hp
  · rename_i all
    injection hp with hp
    subst hp
    obtain ⟨ma, rfl⟩ := mem_zip_map _ _ _ _ mem
    exact h.ram a (List.all_eq_true.mp all a ma)
  · exact absurd hp (by simp)

theorem col_agree {rom : UInt16 → UInt8} {m : KS} {t : Plain} (h : KM rom m t) {col : List UInt8}
    (hc : m.col = some col) : ∀ a d, (a, d) ∈ (colAddrs (colBase m)).zip col → t.ram (a &&& 0x7FF) = d := by
  unfold KS.col at hc
  split at hc
  · exact proj_agree h hc
  · exact absurd hc (by simp)

/-- The checks of one edge case, unpacked. -/
theorem checkEdge_spec {rom : UInt16 → UInt8} {G : Graph} {e : Edge} (h : checkEdge rom G e = true) :
    ∃ v, G.nodes[e.node]? = some v ∧ (∀ p ∈ entryPs, coreOK rom v e p = true) ∧
      ∃ mid, (∀ p ∈ entryPs, (coreM rom v e p).proj parserCells = some mid) ∧
        ∀ p ∈ entryPs, incOK rom G e mid p = true := by
  unfold checkEdge at h
  split at h
  · exact absurd h (by simp)
  · rename_i v hv
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨-, -⟩, -⟩, core⟩, rest⟩ := h
    refine ⟨v, hv, fun p mp => List.all_eq_true.mp core p mp, ?_⟩
    split at rest
    · exact absurd rest (by simp)
    · rename_i mid _
      simp only [Bool.and_eq_true] at rest
      obtain ⟨same, inc⟩ := rest
      exact ⟨mid, fun p mp => by simpa using List.all_eq_true.mp same p mp,
        fun p mp => List.all_eq_true.mp inc p mp⟩

theorem checkParserGraph_edge {rom : UInt16 → UInt8} {G : Graph} (hG : checkParserGraph rom G = true)
    {e : Edge} (he : e ∈ G.edges.toList) : checkEdge rom G e = true := by
  unfold checkParserGraph at hG
  simp only [Bool.and_eq_true] at hG
  exact (Array.all_eq_true_iff_forall_mem.mp hG.1) e (by simpa using he)

/-- **Soundness of a checked parser edge** on the plain machine (see the module docstring). -/
theorem edge_sound {rom : UInt16 → UInt8} {G : Graph} (hG : checkParserGraph rom G = true)
    {e : Edge} (he : e ∈ G.edges.toList) {v : List UInt8} (hv : G.nodes[e.node]? = some v)
    {t : Plain} (hpc : t.regs.pc = coreEntry) (hs : t.regs.s = entryS) (hp : t.regs.p ∈ entryPs)
    (code : Code rom t) (bad : t.bad = false)
    (cells : ∀ a d, (a, d) ∈ e.cells.zip (e.vals v) → t.ram (a &&& 0x7FF) = d) :
    (((CPU.runTo (σ := Plain) coreExit e.n1).run t).2).regs.pc = coreExit ∧
    (∀ a d, (a, d) ∈ (colAddrs e.base).zip e.col →
      (((CPU.runTo (σ := Plain) coreExit e.n1).run t).2).ram (a &&& 0x7FF) = d) ∧
    ∃ mid : List UInt8,
      (∀ a d, (a, d) ∈ parserCells.zip mid →
        (((CPU.runTo (σ := Plain) coreExit e.n1).run t).2).ram (a &&& 0x7FF) = d) ∧
      ∀ u : Plain, u.regs.pc = incEntry → u.regs.s = entryS → u.regs.p ∈ entryPs → Code rom u →
        u.bad = false → (∀ a d, (a, d) ∈ parserCells.zip mid → u.ram (a &&& 0x7FF) = d) →
        (((CPU.runTo (σ := Plain) incExit e.n2).run u).2).regs.pc = incExit ∧
        ∀ j w, e.next = some j → G.nodes[j]? = some w → ∀ a d, (a, d) ∈ parserCells.zip w →
          (((CPU.runTo (σ := Plain) incExit e.n2).run u).2).ram (a &&& 0x7FF) = d := by
  obtain ⟨v', hv', core, mid, same, inc⟩ := checkEdge_spec (checkParserGraph_edge hG he)
  rw [hv] at hv'
  injection hv' with hv'
  subst hv'
  have cOK := core _ hp
  simp only [coreOK, Bool.and_eq_true, beq_iff_eq] at cOK
  obtain ⟨⟨chk, base⟩, col⟩ := cOK
  have km := entry_KM (rom := rom) (p := t.regs.p) hpc hs rfl code bad cells
  obtain ⟨km1, pc1⟩ := kSim_runTo rom coreExit e.n1 _ t km chk
  refine ⟨km1.pc.trans pc1, ?_, mid, proj_agree km1 (same _ hp), ?_⟩
  · have := col_agree km1 col
    rw [← base]; exact this
  · intro u upc us up ucode ubad uv
    have iOK := inc _ up
    unfold incOK at iOK
    simp only [Bool.and_eq_true] at iOK
    obtain ⟨ichk, inext⟩ := iOK
    have kmu := entry_KM (rom := rom) (p := u.regs.p) upc us rfl ucode ubad uv
    obtain ⟨kmu1, upc1⟩ := kSim_runTo rom incExit e.n2 _ u kmu ichk
    refine ⟨kmu1.pc.trans upc1, ?_⟩
    intro j w hj hw
    rw [hj] at inext
    simp only [hw, beq_iff_eq] at inext
    exact proj_agree kmu1 inext

end Smb.Routine.ParserSlice
