import Smb.Sim.Leaf
import Smb.Sim.Move
import Smb.Sim.Table

/-!
# Staged segments: the run's state relative to the model

A run of the handler is a chain of segments. At each boundary the state is `Stage Inv r pc s c`: at `pc` with
`S = s` (`At`), RAM equal to the **model's RAM `r` on the model cells** (`AgreeM`, `Mcell`), and the
invariant `Inv` (about cells outside the model). A segment hypothesis or theorem in staged form is
`StSeg Inv r a s r' b s'`: from `Stage … r a s` the run reaches `b` in `Stage … r' b s'`, visiting no other
boundary of the run (`Bnd`) on the way. `st_comp` chains them; the domains make every side condition a
`decide` on the boundary list.

`fn_stage` turns a functional segment (RAM agrees with `f` of RAM outside `Junk`) into staged form, from
`f`'s read set (`RespM`) and write set (`WritesM`); `leaf_stage` does the same for a leaf whose
footprint avoids the model cells.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play

/-- The model's cells: those tracked in play, plus the cells the functions read
outside it (`$47D`, `$6FC`, `$6FD`), and the flag's `Y` `$D4` and sub-step `$41C` (`T_FLAG`: the slide's length). -/
def Mcell (i : UInt16) : Bool :=
  i == 0x09 || (0x0A ≤ i && i ≤ 0x0E) || i == 0x1B || i == 0x1D || i == 0x33 || i == 0x45 || i == 0x57 ||
  i == 0x6D || i == 0x86 || i == 0x9F || i == 0xB5 || i == 0xCE || i == 0xD4 || i == 0x10F || i == 0x3A1 || i == 0x3AD ||
  i == 0x400 || i == 0x416 || i == 0x41C || i == 0x433 || i == 0x450 || i == 0x456 || i == 0x47D || i == 0x490 ||
  (0x500 ≤ i && i ≤ 0x6A0) || i == 0x6D6 || i == 0x6D7 || i == 0x6DE || i == 0x6FC || i == 0x6FD || i == 0x6FF ||
  (0x700 ≤ i && i ≤ 0x710) || i == 0x712 || (0x714 ≤ i && i ≤ 0x716) ||
  (0x71A ≤ i && i ≤ 0x71F) || i == 0x723 || i == 0x725 || i == 0x726 || i == 0x733 || i == 0x73C ||
  i == 0x73D || i == 0x73F || i == 0x743 || i == 0x746 || i == 0x747 || i == 0x74E || i == 0x74F ||
  (0x750 ≤ i && i ≤ 0x764) || i == 0x766 || i == 0x767 || (0x769 ≤ i && i ≤ 0x76B) || i == 0x770 ||
  i == 0x772 || i == 0x775 || i == 0x776 || i == 0x777 || i == 0x77A || i == 0x77F || i == 0x780 || (0x781 ≤ i && i ≤ 0x785) ||
  i == 0x787 || i == 0x789 || i == 0x78F || i == 0x795 || i == 0x79E || i == 0x79F || i == 0x7A0 || i == 0x7A2 ||
  (0x7F8 ≤ i && i ≤ 0x7FA) || i == 0x7FC || i == 0x7FD

theorem Mcell_lt {i : UInt16} (h : Mcell i = true) : i < 0x800 := by
  revert h; simp only [Mcell]; bv_decide

theorem junk_not_M {i : UInt16} (h : Junk i) : Mcell i = false := by
  simp only [Junk] at h; revert h; simp only [Mcell]; bv_decide

/-- Equal on the model cells. -/
def AgreeM (r r' : Ram) : Prop := ∀ i, Mcell i = true → r i = r' i

theorem AgreeM.trans {r r' r'' : Ram} (h : AgreeM r r') (h' : AgreeM r' r'') : AgreeM r r'' :=
  fun i hi => (h i hi).trans (h' i hi)

theorem agreeM_of_agree {r r' : Ram} (h : Agree Junk r r') : AgreeM r r' :=
  fun i hi => h i (fun hj => by rw [junk_not_M hj] at hi; cases hi)

/-- `f`'s result on the model cells depends only on its argument there. -/
def RespM (f : Ram → Ram) : Prop := ∀ r r', AgreeM r r' → AgreeM (f r) (f r')

/-- Cells outside the model that a modelled routine may write and the run invariant must not mention:
`$EB` (the collision box's adder offset, scratch of `PlayerBGCollision`) and the square-wave sound queues
`$FE`/`$FF` (`SoundEngine` consumes them; its precondition does not mention them). -/
def Free (i : UInt16) : Bool := i == 0xEB || i == 0xFE || i == 0xFF

/-- `f` writes only model cells, `Free` cells, and bit 0 (the nametable bit) of the PPU control mirror `$778`
(`ScrollHandler` sets its nametable bit). -/
def WritesM (f : Ram → Ram) : Prop :=
  (∀ r i, Mcell i = false → Free i = false → i ≠ 0x778 → f r i = r i) ∧
  ∀ r, f r 0x778 &&& 0xFE = r 0x778 &&& 0xFE

/-- `Inv` depends only on the cells below `$800` outside the model, `Free` and `Junk`, and on `$778` only
through its bits other than bit 0 (NMI enable, and the bits `Ok` reads). -/
def InvFrame (Inv : Ram → Prop) : Prop :=
  ∀ r r', (∀ i, i < 0x800 → Mcell i = false → Free i = false → ¬ Junk i → i ≠ 0x778 → r' i = r i) →
    r' 0x778 &&& 0xFE = r 0x778 &&& 0xFE → Inv r → Inv r'

/-- The callers' return addresses on the stack at call level `S = s` of the play run:
`$8175` `jsr OperModeExecutionTree` (`$1FB`/`$1FA` = `$8177`), `$AEF3` `jsr GameRoutines`
(`$1F9`/`$1F8` = `$AEF5`), `$B12B` `jsr PlayerMovementSubs` (`$1F7`/`$1F6` = `$B12D`). Every boundary at
one `S` is in the same call chain, so the frame depends on `S` only. -/
def frameS (s : UInt8) : List (UInt16 × UInt8) :=
  if s = 0xF5 then [(0x1F6, 0x2D), (0x1F7, 0xB1), (0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)]
  else if s = 0xF7 then [(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)]
  else if s = 0xF9 then [(0x1FA, 0x77), (0x1FB, 0x81)]
  else []

def FrameOk (s : UInt8) (r : Ram) : Prop := ∀ e ∈ frameS s, r e.1 = e.2

/-- The frame lies above `S`. -/
theorem frameS_above (s : UInt8) : ∀ e ∈ frameS s, 0x100 + s.toUInt16 < e.1 ∧ e.1 < 0x200 ∧
    0x100 + s.toNat < e.1.toNat := by
  unfold frameS
  split
  · subst_vars; decide
  split
  · subst_vars; decide
  split
  · subst_vars; decide
  · simp

theorem frame_keep {s : UInt8} {r r' : Ram} (h : FrameOk s r) (ha : Above s r r') : FrameOk s r' := by
  intro e he
  obtain ⟨h1, h2, -⟩ := frameS_above s e he
  rw [ha _ h1 h2]; exact h e he

structure Stage (Inv : Ram → Prop) (r : Ram) (pc : UInt16) (s : UInt8) (c : Plan.Core) : Prop where
  here : At pc s c
  agree : AgreeM c.p.ram r
  inv : Inv c.p.ram
  frm : FrameOk s c.p.ram

/-! ## Boundaries and domains -/

/-- Every boundary PC of the normal-play run (call sites, return addresses, dispatch targets). -/
def bndList : List UInt16 :=
  [0x8082, 0x80AB, 0x80AE, 0x80C3, 0x80C6, 0x80E4, 0x80E7, 0x80EA, 0x80ED, 0x80F0, 0x8138, 0x8175, 0x8178,
   0xB0E9, 0xB12B, 0xB33E, 0xB35A, 0xB36C, 0xB36D, 0xB376, 0xB12E, 0xB14C, 0xB14F, 0xB152, 0xB155,
   0xB15A, 0xB15D, 0xAEF6, 0xAEFE, 0xAF01, 0xAF10, 0xAF13, 0xAF16, 0xAF19, 0xAF1C, 0xAF29, 0xAF2C, 0xAF2F,
   0xAF32, 0xAF35, 0xAF38, 0xAF3B, 0xAF67, 0xAF92]

def Bnd (a : UInt16) : Bool := bndList.contains a

/-- PCs off the boundaries, or in `V`. -/
def dV (V : List UInt16) (a : UInt16) : Bool := !Bnd a || V.contains a

/-- A run piece: from `P` to the first visit of `b`, PCs in `dV V`, ending in `Q`. -/
def Run (P : Plan.Core → Prop) (V : List UInt16) (b : UInt16) (Q : Plan.Core → Prop) : Prop :=
  SegOk P (dV V) b (fun _ c' => Q c')

/-- **A staged segment**: from `r` at `a` (S = `s`) to `r'` at `b` (S = `s'`), touching no other boundary. -/
def StSeg (Inv : Ram → Prop) (r : Ram) (a : UInt16) (s : UInt8) (r' : Ram) (b : UInt16) (s' : UInt8) : Prop :=
  Run (Stage Inv r a s) [a, b] b (Stage Inv r' b s')

/-- **Chaining** two run pieces. -/
theorem run_link {P Q₁ Q₂ : Plan.Core → Prop} {V W : List UInt16} {b c : UInt16}
    (h₁ : Run P V b Q₁) (h₂ : Run Q₁ W c Q₂) (hb : (Bnd c && !V.contains c && b != c) = true) :
    Run P (W ++ b :: V) c Q₂ := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hb
  obtain ⟨⟨hc, hv⟩, hne⟩ := hb
  refine seg_mono (seg_comp h₁ h₂ (fun _ _ _ h => h) ?_ hne) ?_ ?_
  · simp only [dV, hc, hv, Bool.not_true, Bool.false_or]
  · intro a ha
    simp only [dV, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, List.mem_append, List.mem_cons,
      beq_iff_eq] at ha ⊢
    rcases ha with ((h | h) | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro _ _ _ ⟨_, _, h⟩; exact h

/-- `run_link` with the side condition decided. -/
theorem Run.then {P Q₁ Q₂ : Plan.Core → Prop} {V W : List UInt16} {b c : UInt16}
    (h₁ : Run P V b Q₁) (h₂ : Run Q₁ W c Q₂)
    (hb : (Bnd c && !V.contains c && b != c) = true := by decide) : Run P (W ++ b :: V) c Q₂ :=
  run_link h₁ h₂ hb

/-- A family of run pieces, one per joypad pair, as one piece. -/
theorem run_ex {Q₁ Q₂ : UInt8 → UInt8 → Plan.Core → Prop} {W : List UInt16} {c : UInt16}
    (h : ∀ j₁ j₂, Run (Q₁ j₁ j₂) W c (Q₂ j₁ j₂)) :
    Run (fun c => ∃ j₁ j₂, Q₁ j₁ j₂ c) W c (fun c => ∃ j₁ j₂, Q₂ j₁ j₂ c) := by
  intro δ _ t ⟨j₁, j₂, hp⟩ k hk
  obtain ⟨hb, hg, hq⟩ := h j₁ j₂ δ t hp k hk
  exact ⟨hb, hg, fun e => ⟨j₁, j₂, hq e⟩⟩

/-- Weakening the domain of a run piece (to merge the branches of a case split). -/
theorem run_dom {P Q : Plan.Core → Prop} {V W : List UInt16} {b : UInt16}
    (h : Run P V b Q) (hVW : (V.all fun a => W.contains a) = true) : Run P W b Q :=
  seg_mono h (fun a ha => by
    simp only [List.all_eq_true] at hVW
    simp only [dV, Bool.or_eq_true, Bool.not_eq_true'] at ha ⊢
    rcases ha with h | h
    · exact Or.inl h
    · exact Or.inr (hVW a (List.contains_iff_mem.mp h))) (fun _ _ _ h => h)

theorem run_post {P Q Q' : Plan.Core → Prop} {V : List UInt16} {b : UInt16} (h : Run P V b Q)
    (hQ : ∀ c, Q c → Q' c) : Run P V b Q' :=
  seg_mono h (fun _ h => h) (fun _ _ _ h => hQ _ h)

/-! ## Into staged form -/

/-- A staged segment whose invariant changes (`I` before, `I'` after). -/
def StSeg2 (I I' : Ram → Prop) (r : Ram) (a : UInt16) (s : UInt8) (r' : Ram) (b : UInt16) (s' : UInt8) : Prop :=
  Run (Stage I r a s) [a, b] b (Stage I' r' b s')

/-- **The invariant survives the model function `f`**: from `Inv` before, and RAM equal to `f` of it outside
`Junk`, `Inv` after. A RAM-only fact, one per functional segment. -/
def FnKeeps (Inv : Ram → Prop) (f : Ram → Ram) : Prop := ∀ x y, Inv x → Agree Junk y (f x) → Inv y

/-- `InvFrame` and `WritesM` give `FnKeeps` (for an invariant that ignores the model cells). -/
theorem fnKeeps_of_frame {Inv : Ram → Prop} {f : Ram → Ram} (hI : InvFrame Inv) (hw : WritesM f) :
    FnKeeps Inv f := by
  intro x y hx hag
  have h778 : ¬ Junk 0x778 := by simp [Junk]
  refine hI _ _ ?_ ?_ hx
  · intro i _ hm hfr hj h7
    rw [hag i hj, hw.1 _ i hm hfr h7]
  · rw [hag _ h778, hw.2]

/-- A functional segment in staged form, at one call level or returning to a shallower one (the
frame at the end is part of the frame at the start); the segment leaves the stack above the final `S`
alone. -/
theorem fn_stage {Inv : Ram → Prop} {a b : UInt16} {s s' : UInt8} {C : Ram → Prop} {f : Ram → Ram}
    {D : UInt16 → Bool} {r : Ram}
    (h : SegOk (fun c => At a s c ∧ C c.p.ram) D b
      (fun c c' => At b s' c' ∧ Agree Junk c'.p.ram (f c.p.ram) ∧ Above s' c.p.ram c'.p.ram))
    (hD : ∀ x, D x = true → dV [a, b] x = true) (hf : RespM f) (hK : FnKeeps Inv f)
    (hC : ∀ x, AgreeM x r → FrameOk s x → C x) (hsub : ∀ e ∈ frameS s', e ∈ frameS s := by decide) :
    StSeg Inv r a s (f r) b s' := by
  unfold StSeg Run
  refine seg_mono (P := Stage Inv r a s) ?_ hD (fun _ _ _ h => h)
  intro δ _ t hp k hk
  obtain ⟨hb, hg, hq⟩ := h δ t ⟨hp.here, hC _ hp.agree hp.frm⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hag, hab⟩ := hq e
  refine ⟨hat, (agreeM_of_agree hag).trans (hf _ _ hp.agree), hK _ _ hp.inv hag, ?_⟩
  · intro e he
    obtain ⟨h1, h2, -⟩ := frameS_above s' e he
    rw [hab _ h1 h2]; exact hp.frm e (hsub e he)

/-- A leaf in staged form: its footprint and the stack it uses avoid the model cells, its
precondition follows from `Inv`, and its postcondition re-establishes `Inv`. -/
theorem leaf_stage {Inv : Ram → Prop} {site : UInt16} {s : UInt8} {depth : Nat} {P : Ram → Prop}
    {F : UInt16 → Bool} {Q : Ram → Ram → Prop} {r : Ram}
    (h : LeafOk site s depth (dV [site, site + 3]) P F Q) (hd : s.toNat ≥ depth + 2) (hP : ∀ x, Inv x → P x)
    (hF : ∀ a, F a = true → Mcell a = false) (hS : ∀ a, stackArea s (depth + 2) a → Mcell a = false)
    (hQ : ∀ x y, Q x y → Inv y) (hFf : ∀ e ∈ frameS s, F e.1 = false) : StSeg Inv r site s r (site + 3) s := by
  unfold StSeg Run
  intro δ _ t hp k hk
  obtain ⟨hb, hg, hq⟩ := h δ t ⟨hp.here, hd, hP _ hp.inv⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hQ', hfr⟩ := hq e
  refine ⟨hat, fun i hi => ?_, hQ _ _ hQ', ?_⟩
  rotate_left
  · intro e he
    obtain ⟨-, a2, a3⟩ := frameS_above s e he
    have hns : ¬ stackArea s (depth + 2) e.1 := by
      intro ⟨_, h⟩
      omega
    have hlt : e.1 < 0x800 := by
      have : e.1.toNat < 0x200 := a2
      exact UInt16.lt_iff_toNat_lt.mpr (by simp; omega)
    rw [hfr e.1 hlt (hFf e he) hns]
    exact hp.frm e he
  have h1 : F i = false := by
    cases e' : F i
    · rfl
    · rw [hF i e'] at hi; cases hi
  have h2 : ¬ stackArea s (depth + 2) i := fun hs => by rw [hS i hs] at hi; cases hi
  rw [hfr i (Mcell_lt hi) h1 h2]
  exact hp.agree i hi

end Smb.Sim
