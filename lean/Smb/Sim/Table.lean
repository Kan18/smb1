import Smb.Slice.Frame41
import Smb.Sim.Leaf

/-!
# A functional segment on `Mach δ`: box-table safety plus a `Plain` call theorem

`seg_of_table`: a box table that `checkM` accepts, entered from `At pc s` (every register, flag and RAM
byte unconstrained), with exit `stop` and every box `segBoxOk` (`rmwOkBox`: in ROM, no RMW of `$2000`;
not `$90CC`), gives the safety half of `SegOk` for every device: no `bad`, every instruction `Good`, PCs in
the table's domain. The `Post` half is supplied per segment; `post_of_call` turns a `Plain` call theorem
(`runTo stop` from the entry state ends at `stop`, not `bad`) into the `Mach` state at the first visit to
`stop`, through the transfer lemma `run_p_le`.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware

variable {δ : Type} [Device δ]

/-- The stack bytes above `S = s` are unchanged from `r` to `r'` (the callers' return addresses). -/
def Above (s : UInt8) (r r' : UInt16 → UInt8) : Prop :=
  ∀ i : UInt16, 0x100 + s.toUInt16 < i → i < 0x200 → r' i = r i

theorem Above.trans {s : UInt8} {r r' r'' : UInt16 → UInt8} (h : Above s r r') (h' : Above s r' r'') :
    Above s r r'' := fun i h1 h2 => (h' i h1 h2).trans (h i h1 h2)

/-- Every flag byte with I set (a segment config's `p` line: `4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff`). -/
def pI : VS := .set (((List.range 256).filter fun n => n &&& 4 != 0).map Nat.toUInt8)

theorem pI_all : (List.range 256).all (fun n => !(n.toUInt8 &&& 4 != 0) || pI.mem n.toUInt8) = true := by
  native_decide

theorem pI_mem (v : UInt8) (h : v &&& 4 ≠ 0) : pI.mem v = true := by
  have := pI_all
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this v.toNat (UInt8.toNat_lt _) with h' | h'
  · simp only [UInt8.ofNat_toNat, bne_eq_false_iff_eq] at h'; exact absurd h' h
  · simpa using h'

/-- The entry box of a segment: everything unconstrained but the I flag. -/
def topBox (pc : UInt16) (s : UInt8) : Box := { pc, s, a := .top, x := .top, y := .top, p := pI, cells := [] }

/-- What every box of a segment's table must satisfy. -/
def segBoxOk (b : Box) : Bool := rmwOkBox b && b.pc != 0x90CC

theorem topBox_holds {prot : UInt16 → Bool} {pc : UInt16} {s : UInt8} {c : Plan.Core} (h : At pc s c)
    (hp : ∀ i, prot i = false) : Holds prot G0 c.p.ram (topBox pc s) c.p where
  pc := h.pc
  sp := h.sp
  a := rfl
  x := rfl
  y := rfl
  p := pI_mem _ h.i
  i := h.i
  bad := h.bad
  cells := fun _ hd => absurd hd (by simp [topBox])
  glob := fun _ => rfl
  frame := fun i hi => by rw [hp i] at hi

/-- NMIs stay off along a run whose every step keeps `ctrl` or leaves NMIs off. -/
theorem nmi_off_run {t : Plan.Mach δ} (h0 : t.ctrl &&& 0x80 = 0) {k : Nat}
    (hc : ∀ i, i < k → ((Plan.Mach.run (i + 1) t).ctrl = (Plan.Mach.run i t).ctrl ∨
      (Plan.Mach.run (i + 1) t).ctrl &&& 0x80 = 0)) : ∀ j, j ≤ k → nmiOn t j = false
  | 0, _ => by simp only [nmiOn, Plan.Mach.run, h0]; rfl
  | j + 1, hj => by
    have ih := nmi_off_run h0 hc j (Nat.le_of_succ_le hj)
    simp only [nmiOn] at ih ⊢
    exact not_on (hc j (Nat.lt_of_succ_le hj)) ih

/-- **A segment from a checked table**, entered from any class `Pre` whose states some entry box allows. -/
theorem seg_of_box {T : Table} {exitF prot : UInt16 → Bool} {stop : UInt16} {e : Box}
    {Pre : Plan.Core → Prop} {Post : Plan.Core → Plan.Core → Prop}
    (hchk : checkM Slice.rom exitF prot G0 T = true) (hex : ∀ a, a ≠ stop → exitF a = false)
    (hent : entryIn G0 T e = true) (hall : allBoxes T segBoxOk = true)
    (hpre : ∀ c, Pre c → Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧ Holds prot G0 c.p.ram e c.p)
    (hpost : ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), Pre t.core → ∀ k, (∀ j, j < k → pcAt t j ≠ stop) →
      pcAt t k = stop → (Plan.Mach.run k t).p.bad = false → Code Slice.rom (Plan.Mach.run k t).p →
      (Plan.Mach.run k t).ctrl &&& 0x80 = 0 → Post t.core (Plan.Mach.run k t).core) :
    SegOk Pre (fun a => !(T.at a).isEmpty) stop Post := by
  intro δ _ t hp k hk
  obtain ⟨hc0, hn0, hh0⟩ := hpre t.core hp
  have h0 : MInv Slice.rom prot G0 t.p.ram T t := ⟨hc0, inv_of_entry hent hh0⟩
  have hrun := minv_run hchk rfl rfl t h0
  obtain ⟨hm, hc⟩ := hrun k (fun i hi => hex _ (hk i hi))
  have hnmi := nmi_off_run hn0 hc
  refine ⟨minv_bad hm, fun j hj => ?_, fun hs => hpost δ t hp k hk hs (minv_bad hm) hm.1 ?_⟩
  · obtain ⟨hmj, _⟩ := hrun j (fun i hi => hex _ (hk i (Nat.lt_trans hi hj)))
    obtain ⟨hcode, b, hb, hh⟩ := hmj
    have hok := allBoxes_at hall hb
    simp only [segBoxOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    refine ⟨⟨pc_of_box hh hok.1, ?_, not_rmw_of_box hcode hh hok.1, hnmi (j + 1) hj⟩, ?_⟩
    · show (Plan.Mach.run j t).p.regs.pc ≠ 0x90CC
      rw [hh.pc]; exact hok.2
    · show (!(T.at (Plan.Mach.run j t).p.regs.pc).isEmpty) = true
      cases e : T.at (Plan.Mach.run j t).p.regs.pc with
      | nil => rw [e] at hb; cases hb
      | cons _ _ => rfl
  · have := hnmi k (Nat.le_refl _)
    simp only [nmiOn, bne_eq_false_iff_eq] at this
    exact this

theorem seg_of_table {T : Table} {exitF prot : UInt16 → Bool} {pc stop : UInt16} {s : UInt8}
    {Post : Plan.Core → Plan.Core → Prop}
    (hchk : checkM Slice.rom exitF prot G0 T = true) (hex : ∀ a, a ≠ stop → exitF a = false)
    (hprot : ∀ i, prot i = false) (hent : entryIn G0 T (topBox pc s) = true)
    (hall : allBoxes T segBoxOk = true)
    (hpost : ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), At pc s t.core → ∀ k, (∀ j, j < k → pcAt t j ≠ stop) →
      pcAt t k = stop → (Plan.Mach.run k t).p.bad = false → Code Slice.rom (Plan.Mach.run k t).p →
      (Plan.Mach.run k t).ctrl &&& 0x80 = 0 → Post t.core (Plan.Mach.run k t).core) :
    SegOk (At pc s) (fun a => !(T.at a).isEmpty) stop Post :=
  seg_of_box hchk hex hent hall (fun _ h => ⟨h.code, h.nmiOff, topBox_holds h hprot⟩) hpost

/-- **The post-state from a `Plain` call theorem.** If `runTo stop` from `t`'s CPU state ends in `s'` at `stop`,
not `bad`, then the `Mach` run is in `s'` at its first visit to `stop`. -/
theorem post_of_call (t : Plan.Mach δ) {stop : UInt16} {F : Nat} {s' : Plain}
    (hrun : ((CPU.runTo (σ := Plain) stop F).run t.p).2 = s') (hpc : s'.regs.pc = stop) (hbad : s'.bad = false)
    {k : Nat} (hk : ∀ j, j < k → pcAt t j ≠ stop) (hkk : pcAt t k = stop) : (Plan.Mach.run k t).p = s' := by
  obtain ⟨r, -, he, hne⟩ := runTo_eq_run stop F t.p
  rw [hrun] at he
  have hb : (Plain.run r t.p).bad = false := by rw [← he]; exact hbad
  have hle := fun j (hj : j ≤ r) => (run_p_le t hb hj).1
  rcases Nat.lt_trichotomy k r with h | h | h
  · exact absurd (by rw [← (hle k (Nat.le_of_lt h))]; exact hkk) (hne k h)
  · subst h; rw [hle k (Nat.le_refl _), ← he]
  · exact absurd (by simp only [pcAt]; rw [hle r (Nat.le_refl _), ← he]; exact hpc) (hk r h)

end Smb.Sim
