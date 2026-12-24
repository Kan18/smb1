import Smb.Sim.Table

/-!
# Tables with several exits, and a detour through a separately proved piece

`SegE Pre Dom E Post`: like `SegOk`, but the run is followed until its first visit to *any* PC in the
exit set `E`. `seg_of_boxes` gets one from a checked box table whose exit function is `E` (any number of
exits); its `Post` is the table invariant at the exit (code in ROM, NMIs off, some box of the table holds).

`seg_detour`: a segment to `stop` whose table `T₁` also exits at `c` (a branch whose code the table
cannot follow), continued by a piece `H` from `c` to `d` and a second piece from `d` to `stop`. The
`Post` at `stop` is asked for from the run alone (first visit to `stop`, not `bad`, code in ROM, NMIs
off), as a `Plain` call theorem gives it through `post_of_call`, whatever path the run took.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware

variable {δ : Type} [Device δ]

/-- A segment followed to its first visit to any PC of `E`. -/
def SegE (Pre : Plan.Core → Prop) (Dom : UInt16 → Bool) (E : UInt16 → Bool)
    (Post : Plan.Core → Plan.Core → Prop) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Mach δ), Pre t.core → ∀ k, (∀ j, j < k → E (pcAt t j) = false) →
    (Mach.run k t).p.bad = false ∧ (∀ j, j < k → Good t j ∧ Dom (pcAt t j) = true) ∧
    (E (pcAt t k) = true → Post t.core (Mach.run k t).core)

/-- The table invariant at an exit. -/
def TabAt (T : Table) (prot : UInt16 → Bool) (c c' : Plan.Core) : Prop :=
  Code Slice.rom c'.p ∧ c'.ctrl &&& 0x80 = 0 ∧ Inv prot G0 c.p.ram T c'.p

/-- **A table with any number of exits.** -/
theorem seg_of_boxes {T : Table} {exitF prot : UInt16 → Bool} {e : Box} {Pre : Plan.Core → Prop}
    (hchk : checkM Slice.rom exitF prot G0 T = true)
    (hent : entryIn G0 T e = true) (hall : allBoxes T segBoxOk = true)
    (hpre : ∀ c, Pre c → Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧ Holds prot G0 c.p.ram e c.p) :
    SegE Pre (fun a => !(T.at a).isEmpty) exitF (TabAt T prot) := by
  intro δ _ t hp k hk
  obtain ⟨hc0, hn0, hh0⟩ := hpre t.core hp
  have h0 : MInv Slice.rom prot G0 t.p.ram T t := ⟨hc0, inv_of_entry hent hh0⟩
  have hrun := minv_run hchk rfl rfl t h0
  obtain ⟨hm, hc⟩ := hrun k hk
  have hnmi := nmi_off_run hn0 hc
  refine ⟨minv_bad hm, fun j hj => ?_, fun _ => ⟨hm.1, ?_, hm.2⟩⟩
  · obtain ⟨hmj, _⟩ := hrun j (fun i hi => hk i (Nat.lt_trans hi hj))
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

/-- What the run alone gives at the end of a segment, for a `Plain` call theorem to finish `Post`. -/
def EndOk (c' : Plan.Core) : Prop := c'.p.bad = false ∧ Code Slice.rom c'.p ∧ c'.ctrl &&& 0x80 = 0

/-- **A detour.** `h₁`: from `Pre`, safe until the first visit to `stop` or `c` (`E`); `hH`: from `c` to
`d`, never at `stop`; `h₂`: from `d` to `stop`. `hpost` gives `Post` at the first visit to `stop` from the
start state and `EndOk`. -/
theorem seg_detour {Pre PH P₂ : Plan.Core → Prop} {D₁ DH D₂ E : UInt16 → Bool} {stop c d : UInt16}
    {Q₁ QH : Plan.Core → Plan.Core → Prop} {Post : Plan.Core → Plan.Core → Prop}
    (h₁ : SegE Pre D₁ E Q₁) (hE : ∀ a, E a = true → a = stop ∨ a = c) (hEs : E stop = true)
    (hEc : E c = true)
    (hQs : ∀ x y, Pre x → Q₁ x y → y.p.regs.pc = stop → EndOk y)
    (hH : SegOk PH DH d QH) (hlH : ∀ x y, Pre x → Q₁ x y → y.p.regs.pc = c → PH y)
    (hHs : DH stop = false)
    (h₂ : SegOk P₂ D₂ stop (fun _ z => EndOk z)) (hl₂ : ∀ y z, PH y → QH y z → P₂ z)
    (hpost : ∀ (δ : Type) [Device δ] (t : Mach δ), Pre t.core → ∀ k, (∀ j, j < k → pcAt t j ≠ stop) →
      pcAt t k = stop → EndOk (Mach.run k t).core → Post t.core (Mach.run k t).core) :
    SegOk Pre (fun a => D₁ a || a == c || DH a || a == d || D₂ a) stop Post := by
  classical
  intro δ _ t hp k hk
  by_cases hhit : ∃ j, j ≤ k ∧ pcAt t j = c
  · obtain ⟨j₁, hj₁k, hj₁, hmin⟩ := Smb.Slice.first_hit k hhit
    have hE₁ : ∀ j, j < j₁ → E (pcAt t j) = false := by
      intro j hj
      cases he : E (pcAt t j) with
      | false => rfl
      | true =>
        rcases hE _ he with h | h
        · exact absurd h (hk j (by omega))
        · exact absurd h (hmin j hj)
    obtain ⟨b₁, g₁, q₁⟩ := h₁ δ t hp j₁ hE₁
    have hq₁ := q₁ (by rw [hj₁]; exact hEc)
    have hpH : PH (Mach.run j₁ t).core := hlH _ _ hp hq₁ hj₁
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj₁k
    by_cases hhit2 : ∃ j, j ≤ n ∧ pcAt (Mach.run j₁ t) j = d
    · obtain ⟨j₂, hj₂n, hj₂, hmin2⟩ := Smb.Slice.first_hit n hhit2
      obtain ⟨bH, gH, qH⟩ := hH δ (Mach.run j₁ t) hpH j₂ (fun j hj => hmin2 j hj)
      have hp₂ : P₂ (Mach.run j₂ (Mach.run j₁ t)).core := hl₂ _ _ hpH (qH hj₂)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj₂n
      have hk₂ : ∀ j, j < m → pcAt (Mach.run j₂ (Mach.run j₁ t)) j ≠ stop := fun j hj => by
        rw [← pcAt_add, ← pcAt_add]; exact hk _ (by omega)
      obtain ⟨b₂, g₂, q₂⟩ := h₂ δ _ hp₂ m hk₂
      have hrun : Mach.run (j₁ + (j₂ + m)) t = Mach.run m (Mach.run j₂ (Mach.run j₁ t)) := by
        rw [Smb.Mach.mach_run_add, Smb.Mach.mach_run_add]
      refine ⟨by rw [hrun]; exact b₂, fun j hj => ?_, fun hs => ?_⟩
      · rcases Nat.lt_or_ge j j₁ with hlt | hge
        · obtain ⟨g, dm⟩ := g₁ j hlt
          exact ⟨g, by simp [dm]⟩
        obtain ⟨e₁, rfl⟩ := Nat.exists_eq_add_of_le hge
        rcases Nat.lt_or_ge e₁ j₂ with hlt2 | hge2
        · obtain ⟨g, dm⟩ := gH e₁ hlt2
          refine ⟨(good_add t j₁ e₁).2 g, ?_⟩
          rw [pcAt_add]; simp [dm]
        obtain ⟨e₂, rfl⟩ := Nat.exists_eq_add_of_le hge2
        obtain ⟨g, dm⟩ := g₂ e₂ (by omega)
        refine ⟨(good_add t j₁ (j₂ + e₂)).2 ((good_add _ j₂ e₂).2 g), ?_⟩
        rw [pcAt_add, pcAt_add]; simp [dm]
      · refine hpost δ t hp _ hk hs ?_
        rw [hrun]
        rw [pcAt_add, pcAt_add] at hs
        exact q₂ hs
    · -- the detour has not ended by `k`: then `k` is not at `stop`
      have hkH : ∀ j, j < n → pcAt (Mach.run j₁ t) j ≠ d := fun j hj h => hhit2 ⟨j, by omega, h⟩
      obtain ⟨bH, gH, -⟩ := hH δ (Mach.run j₁ t) hpH n hkH
      refine ⟨by rw [Smb.Mach.mach_run_add]; exact bH, fun j hj => ?_, fun hs => ?_⟩
      · rcases Nat.lt_or_ge j j₁ with hlt | hge
        · obtain ⟨g, dm⟩ := g₁ j hlt
          exact ⟨g, by simp [dm]⟩
        obtain ⟨e₁, rfl⟩ := Nat.exists_eq_add_of_le hge
        obtain ⟨g, dm⟩ := gH e₁ (by omega)
        refine ⟨(good_add t j₁ e₁).2 g, ?_⟩
        rw [pcAt_add]; simp [dm]
      · exfalso
        rw [pcAt_add] at hs
        have hnd : pcAt (Mach.run j₁ t) n ≠ d := fun h => hhit2 ⟨n, Nat.le_refl _, h⟩
        obtain ⟨-, gH', -⟩ := hH δ (Mach.run j₁ t) hpH (n + 1) (fun j hj => by
          rcases Nat.lt_or_ge j n with h | h
          · exact hkH j h
          · have : j = n := by omega
            subst this; exact hnd)
        have := (gH' n (by omega)).2
        rw [hs, hHs] at this; cases this
  · -- `c` is not reached by `k`: the table covers everything
    have hE₁ : ∀ j, j < k → E (pcAt t j) = false := by
      intro j hj
      cases he : E (pcAt t j) with
      | false => rfl
      | true =>
        rcases hE _ he with h | h
        · exact absurd h (hk j hj)
        · exact absurd ⟨j, by omega, h⟩ hhit
    obtain ⟨b₁, g₁, q₁⟩ := h₁ δ t hp k hE₁
    refine ⟨b₁, fun j hj => ⟨(g₁ j hj).1, by simp [(g₁ j hj).2]⟩, fun hs => ?_⟩
    exact hpost δ t hp k hk hs (hQs _ _ hp (q₁ (by rw [hs]; exact hEs)) hs)

end Smb.Sim
