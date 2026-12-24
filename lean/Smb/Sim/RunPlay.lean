import Smb.Sim.RunC
import Smb.Exec.Play.Step

/-!
# The normal-play handler run, composed from named segments

`play_run`: for every device and every model RAM `r₀`, a **clean** handler run (`RunC`: the buffer offsets within
their limits at every boundary, the goal's no-overflow assumption) from `$8082` (`S = $FC`) in
`Stage (Inv ∧ E₀) r₀` reaches the tail `$8178` (`S = $FB`) in `Stage Inv (playStep F j₁ j₂ r₀)` for the joypad pair
`j₁ j₂` that `ReadJoypads` stored, never visiting `$90CC`, never `bad`, every instruction `Good`.

It is proved from `Hyps Inv F`: one staged segment per piece of the run (`Smb.Sim.Stage.StSeg`), **every
branch included** (other modes, pause, climbing, `PlayerChangeSizeFlag`, `OperMode_Task < 3`): nothing is
excluded by an entry condition; a branch outside the spike is a hypothesis. `F : Fns` names the model
functions of the segments not yet written; `playStep` is built from them and the proved functions of
`Smb.Model.Play` only. Leaves are identity on the model cells: a `LeafOk` gives its field by
`leaf_stage`. Discharged fields are theorems of `Smb.Sim.RunDone`; the open ones are the progress measure.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play

/-! ## Outcome sets

A segment whose effect on the model cells is not a function of them (the enemy loop: the choice depends on the
stream cursor; a pending block object; the other modes) has a **list of outcomes**, each a RAM and a value of a
derived model type `E` (fields that are not RAM cells: an enemy front, a record). The invariant may depend on it:
`Inv : E → Ram → Prop`. A deterministic segment is the singleton case (`StSeg.toOr`) and keeps `e`. -/

/-- A staged segment with a list of outcomes. -/
def StSegOr {E : Type} (Inv : E → Ram → Prop) (e : E) (r : Ram) (a : UInt16) (s : UInt8) (outs : List (Ram × E))
    (b : UInt16) (s' : UInt8) : Prop :=
  Run (Stage (Inv e) r a s) [a, b] b (fun c => ∃ o ∈ outs, Stage (Inv o.2) o.1 b s' c)

theorem StSeg.toOr {E : Type} {Inv : E → Ram → Prop} {e : E} {r r' : Ram} {a b : UInt16} {s s' : UInt8}
    (h : StSeg (Inv e) r a s r' b s') : StSegOr Inv e r a s [(r', e)] b s' :=
  run_post h fun _ hc => ⟨(r', e), List.mem_singleton.mpr rfl, hc⟩

/-- A family of pieces, one per member of a list, as one piece. -/
theorem RunC.exL {α : Type} {L : List α} {Q R : α → Plan.Core → Prop} {W : List UInt16} {c : UInt16}
    (h : ∀ o ∈ L, RunC (Q o) W c (R o)) :
    RunC (fun x => ∃ o ∈ L, Q o x) W c (fun x => ∃ o ∈ L, R o x) := by
  intro δ _ t ⟨o, ho, hp⟩ k hk hcl
  obtain ⟨b1, g, d, q⟩ := h o ho δ t hp k hk hcl
  exact ⟨b1, g, d, fun e => ⟨o, ho, q e⟩⟩

/-- **The link for outcome sets**: each outcome of the first piece continues by the second. -/
theorem RunC.bind {α β : Type} {P : Plan.Core → Prop} {L : List α} {Q : α → Plan.Core → Prop}
    {g : α → List β} {S : β → Plan.Core → Prop} {V W : List UInt16} {b c : UInt16}
    (h₁ : RunC P V b (fun x => ∃ o ∈ L, Q o x)) (h₂ : ∀ o ∈ L, RunC (Q o) W c (fun x => ∃ o' ∈ g o, S o' x))
    (hb : (Bnd c && !V.contains c && b != c) = true := by decide) :
    RunC P (W ++ b :: V) c (fun x => ∃ o' ∈ L.flatMap g, S o' x) :=
  (h₁.then (RunC.exL h₂) hb).post fun _ ⟨o, ho, o', ho', hs⟩ => ⟨o', List.mem_flatMap.mpr ⟨o, ho, ho'⟩, hs⟩

/-- A piece whose entry invariant implies `p` may assume `p`. -/
theorem RunC.byInv {Inv : Ram → Prop} {r : Ram} {a : UInt16} {s : UInt8} {V : List UInt16} {b : UInt16}
    {Q : Plan.Core → Prop} {p : Prop} (hp : ∀ x, AgreeM x r → Inv x → p)
    (h : p → RunC (Stage Inv r a s) V b Q) : RunC (Stage Inv r a s) V b Q :=
  fun δ _ t hs => h (hp _ hs.agree hs.inv) δ t hs

/-- **The segments of the run.** Leaves are marked (L). -/
structure Hyps (Inv E₀ E₁ E₂ : Ram → Prop) (F : Fns) : Prop where
  sh1 : ∀ r, StSeg (fun x => Inv x ∧ E₀ x) r 0x8082 0xFC r 0x80AB 0xFC
  initScroll : ∀ r, StSeg (fun x => Inv x ∧ E₀ x) r 0x80AB 0xFC r 0x80AE 0xFC   -- (L)
  sh2 : ∀ r, StSeg2 (fun x => Inv x ∧ E₀ x) (fun x => Inv x ∧ E₁ x) r 0x80AE 0xFC r 0x80C3 0xFC
  updateScreen : ∀ r, StSeg2 (fun x => Inv x ∧ E₁ x) (fun x => Inv x ∧ E₂ x) r 0x80C3 0xFC r 0x80C6 0xFC  -- (L)
  sh3 : ∀ r, StSeg (fun x => Inv x ∧ E₂ x) r 0x80C6 0xFC r 0x80E4 0xFC
  sound : ∀ r, StSeg Inv r 0x80E4 0xFC r 0x80E7 0xFC                           -- (L)
  joy : ∀ r, Run (Stage Inv r 0x80E7 0xFC) [0x80E7, 0x80EA] 0x80EA
    (fun c => ∃ j₁ j₂, Stage Inv ((r.set 0x6FC j₁).set 0x6FD j₂) 0x80EA 0xFC c)   -- (L) ReadJoypads
  pause : ∀ r, StSeg Inv r 0x80EA 0xFC (F.pause r) 0x80ED 0xFC                 -- (L) PauseRoutine
  topScore : ∀ r, StSeg Inv r 0x80ED 0xFC r 0x80F0 0xFC                        -- (L)
  timers : ∀ r, StSeg Inv r 0x80F0 0xFC (F.timers r) 0x8138 0xFC
  pausedSkip : ∀ r, paused r = true → StSeg Inv r 0x8138 0xFC r 0x8178 0xFB
  sprites : ∀ r, paused r = false → StSeg Inv r 0x8138 0xFC r 0x8175 0xFB     -- incl. two (L)
  core : ∀ r, inPlay r = true → StSeg Inv r 0x8175 0xFB (F.core r) 0xB04A 0xF7
  disp8 : ∀ r, r 0x0E = 8 → StSeg Inv r 0xB04A 0xF7 r 0xB0E9 0xF7
  ctrlIn : ∀ r, StSeg Inv r 0xB0E9 0xF7 (F.ctrlIn r) 0xB12B 0xF7
  msPre : ∀ r, StSeg Inv r 0xB12B 0xF7 (F.msPre r) 0xB33E 0xF5
  noMove : ∀ r, r 0x70B ≠ 0 → StSeg Inv r 0xB33E 0xF5 (F.noMove r) 0xB12E 0xF7
  disp0 : ∀ r, r 0x70B = 0 → r 0x1D = 0 → StSeg Inv r 0xB33E 0xF5 (r.set 0x789 0x18) 0xB35A 0xF5
  disp1 : ∀ r, r 0x70B = 0 → r 0x1D = 1 → StSeg Inv r 0xB33E 0xF5 (r.set 0x789 0x18) 0xB376 0xF5
  disp2 : ∀ r, r 0x70B = 0 → r 0x1D = 2 → StSeg Inv r 0xB33E 0xF5 (r.set 0x789 0x18) 0xB36D 0xF5
  climb : ∀ r, r 0x70B = 0 → r 0x1D ≠ 0 → r 0x1D ≠ 1 → r 0x1D ≠ 2 →
    StSeg Inv r 0xB33E 0xF5 (F.climb r) 0xB12E 0xF7
  ground : ∀ r, StSeg Inv r 0xB35A 0xF5 (onGroundApply r) 0xB36C 0xF5
  groundRet : ∀ r, StSeg Inv r 0xB36C 0xF5 r 0xB12E 0xF7
  jumpSwim : ∀ r, StSeg Inv r 0xB376 0xF5 (F.jumpSwim r) 0xB12E 0xF7
  falling : ∀ r, StSeg Inv r 0xB36D 0xF5 (F.falling r) 0xB12E 0xF7
  ctrl2 : ∀ r, StSeg Inv r 0xB12E 0xF7 (F.ctrl2 r) 0xB14C 0xF7
  scroll : ∀ r, StSeg Inv r 0xB14C 0xF7 (F.scroll r) 0xB14F 0xF7
  offs : ∀ r, StSeg Inv r 0xB14F 0xF7 (F.offs r) 0xB152 0xF7
  rel : ∀ r, StSeg Inv r 0xB152 0xF7 (F.rel r) 0xB155 0xF7
  bbox : ∀ r, StSeg Inv r 0xB155 0xF7 r 0xB15A 0xF7                            -- (L) ldx + bbox
  bgc : ∀ r, StSegC Inv r 0xB15A 0xF7 (F.bgc r) 0xB15D 0xF7      -- head hit needs `$300 ≤ $34` (`RunC`)
  hole : ∀ r, StSeg Inv r 0xB15D 0xF7 (F.hole r) 0xAEF6 0xF9
  engSkip : ∀ r, r 0x772 < 3 → StSeg Inv r 0xAEF6 0xF9 (F.engSkip r) 0x8178 0xFB
  engPre : ∀ r, 3 ≤ r 0x772 → StSeg Inv r 0xAEF6 0xF9 r 0xAEFE 0xF9
  fireball : ∀ r, StSeg Inv r 0xAEFE 0xF9 r 0xAF01 0xF9                        -- (L)
  offs2 : ∀ r, StSeg Inv r 0xAF10 0xF9 (F.offs r) 0xAF13 0xF9
  rel2 : ∀ r, StSeg Inv r 0xAF13 0xF9 (F.rel r) 0xAF16 0xF9
  gfx : ∀ r, StSeg Inv r 0xAF16 0xF9 (F.gfx r) 0xAF19 0xF9                       -- (L) writes $70B $70D $755
  blockMT : ∀ r, StSeg Inv r 0xAF19 0xF9 r 0xAF1C 0xF9                         -- (L)
  misc : ∀ r, StSeg Inv r 0xAF29 0xF9 r 0xAF2C 0xF9                            -- (L)
  cannons : ∀ r, StSeg Inv r 0xAF2C 0xF9 r 0xAF2F 0xF9                         -- (L)
  whirl : ∀ r, StSeg Inv r 0xAF2F 0xF9 r 0xAF32 0xF9                           -- (L)
  flagpole : ∀ r, StSegC Inv r 0xAF32 0xF9 (F.flag r) 0xAF35 0xF9   -- score path needs the buffer bound (`RunC`)
  gameTimer : ∀ r, StSegC Inv r 0xAF35 0xF9 (F.gameTimer r) 0xAF38 0xF9   -- needs the buffer bound (`RunC`)
  colorRot : ∀ r, StSegC Inv r 0xAF38 0xF9 r 0xAF3B 0xF9   -- W4 appends to buffer 1: needs `$300 ≤ $34` (`RunC`)
  star : ∀ r, StSeg Inv r 0xAF3B 0xF9 (F.star r) 0xAF67 0xF9                   -- (L) music, palette
  engEnd : ∀ r, StSeg Inv r 0xAF67 0xF9 (F.engEnd r) 0xAF92 0xF9
  ret : ∀ r, StSeg Inv r 0xAF92 0xF9 r 0x8178 0xFB

section
variable {Inv E₀ E₁ E₂ : Ram → Prop} {F : Fns} (H : Hyps Inv E₀ E₁ E₂ F)
include H

def VM : List UInt16 := [0xB33E, 0xB35A, 0xB36C, 0xB36D, 0xB376, 0xB12E]

theorem move_run (r : Ram) :
    Run (Stage Inv r 0xB33E 0xF5) VM 0xB12E (Stage Inv (movePart F r) 0xB12E 0xF7) := by
  by_cases h0 : r 0x70B ≠ 0
  · have e : movePart F r = F.noMove r := by simp [movePart, h0]
    rw [e]; exact run_dom (H.noMove r h0) (by decide)
  · have h0' : r 0x70B = 0 := by simpa using h0
    by_cases h1 : r 0x1D = 0
    · have e : movePart F r = onGroundApply (r.set 0x789 0x18) := by simp [movePart, h0', h1]
      rw [e]
      exact run_dom (((H.disp0 r h0' h1).then (H.ground _)).then (H.groundRet _)) (by decide)
    by_cases h2 : r 0x1D = 1
    · have e : movePart F r = F.jumpSwim (r.set 0x789 0x18) := by simp [movePart, h0', h2]
      rw [e]; exact run_dom ((H.disp1 r h0' h2).then (H.jumpSwim _)) (by decide)
    by_cases h3 : r 0x1D = 2
    · have e : movePart F r = F.falling (r.set 0x789 0x18) := by simp [movePart, h0', h3]
      rw [e]; exact run_dom ((H.disp2 r h0' h3).then (H.falling _)) (by decide)
    · have e : movePart F r = F.climb r := by simp [movePart, h0', h1, h2, h3]
      rw [e]; exact run_dom (H.climb r h0' h1 h2 h3) (by decide)

def VC : List UInt16 :=
  [0xB0E9, 0xB12B, 0xB33E, 0xB35A, 0xB36C, 0xB36D, 0xB376, 0xB12E, 0xB14C, 0xB14F, 0xB152, 0xB155,
   0xB15A, 0xB15D, 0xAEF6]

theorem ctrl_run (r : Ram) :
    RunC (Stage Inv r 0xB0E9 0xF7) VC 0xAEF6 (Stage Inv (ctrlPart F r) 0xAEF6 0xF9) := by
  have h := ((((((((H.ctrlIn r).then (H.msPre _)).then (move_run H _)).then (H.ctrl2 _)).then
    (H.scroll _)).then (H.offs _)).then (H.rel _)).then (H.bbox _))
  have h' := ((Run.toC h).then (H.bgc _)).then (Run.toC (H.hole _))
  exact h'.dom (by decide)

def VE : List UInt16 :=
  [0xAEF6, 0xAEFE, 0xAF01, 0xAF10, 0xAF13, 0xAF16, 0xAF19, 0xAF1C, 0xAF29, 0xAF2C, 0xAF2F, 0xAF32, 0xAF35,
   0xAF38, 0xAF3B, 0xAF67, 0xAF92, 0x8178]

/-- The routines' visits: the dispatch, and `PlayerCtrlRoutine`'s boundaries (entries that run it, at any `S`). -/
def VR : List UInt16 := 0xB04A :: VC

def VT : List UInt16 := [0x8138, 0x8175, 0x8178, 0xB04A] ++ VC ++ VE

def VH : List UInt16 :=
  [0x8082, 0x80AB, 0x80AE, 0x80C3, 0x80C6, 0x80E4, 0x80E7, 0x80EA, 0x80ED, 0x80F0, 0x8138]

end

/-- **The segments with outcome sets**, and the deterministic ones at every value of `E`. -/
structure HypsO {E : Type} (Inv : E → Ram → Prop) (E₀ E₁ E₂ : Ram → Prop) (F : FnsO E) : Prop where
  det : ∀ e, Hyps (Inv e) E₀ E₁ E₂ F.d
  other : ∀ e r, inPlay r = false → StSegOr Inv e r 0x8175 0xFB (F.other e r) 0x8178 0xFB
  /-- `$0E` ≤ 12 (`GameRoutines` has 13 entries). -/
  i0E : ∀ e x, Inv e x → x 0x0E ≤ 12
  /-- `GameRoutines` entry `$0E` ≠ 8, dispatch included, to its return at `$AEF6`; clean runs (`RunC`). -/
  rout : ∀ e r, r 0x0E ≠ 8 → r 0x0E ≤ 12 →
    RunC (Stage (Inv e) r 0xB04A 0xF7) VR 0xAEF6 (fun c => ∃ o ∈ F.rout (r 0x0E) e r, Stage (Inv o.2) o.1 0xAEF6 0xF9 c)
  enemies : ∀ e r, StSegOr Inv e r 0xAF01 0xF9 (F.enemies e r) 0xAF10 0xF9    -- (L) loop
  blockObj : ∀ e r, StSegOr Inv e r 0xAF1C 0xF9 (F.blockObj e r) 0xAF29 0xF9  -- (L) twice; pending objects

section
variable {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {F : FnsO E} (H : HypsO Inv E₀ E₁ E₂ F)
include H

theorem engine_out (e : E) (r : Ram) :
    RunC (Stage (Inv e) r 0xAEF6 0xF9) VE 0x8178
      (fun c => ∃ o ∈ tailEng F (r, e), Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  unfold tailEng
  by_cases h : 3 ≤ r 0x772
  · rw [if_pos h]
    have h0 := ((H.det e).engPre r h).then ((H.det e).fireball _)
    have h1 := (Run.toC h0).then (Run.toC (H.enemies e r))
    have tl : ∀ o : Ram × E, RunC (Stage (Inv o.2) o.1 0xAF29 0xF9)
        [0x8178, 0xAF92, 0xAF67, 0xAF3B, 0xAF38, 0xAF35, 0xAF32, 0xAF2F, 0xAF2C, 0xAF29] 0x8178
        (fun x => ∃ o' ∈ [(enginePost F.d o.1, o.2)], Stage (Inv o'.2) o'.1 0x8178 0xFB x) := fun o =>
      ((((((((Run.toC ((((H.det o.2).misc _).then ((H.det o.2).cannons _)).then ((H.det o.2).whirl _))).then
        ((H.det o.2).flagpole _)).then ((H.det o.2).gameTimer _)).then ((H.det o.2).colorRot _)).then
        (Run.toC ((H.det o.2).star _))).then (Run.toC ((H.det o.2).engEnd _))).then
        (Run.toC ((H.det o.2).ret _))).post fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩).dom (by decide)
    have mid : ∀ o : Ram × E, RunC (Stage (Inv o.2) o.1 0xAF10 0xF9)
        [0x8178, 0xAF92, 0xAF67, 0xAF3B, 0xAF38, 0xAF35, 0xAF32, 0xAF2F, 0xAF2C, 0xAF29, 0xAF1C, 0xAF19, 0xAF16,
         0xAF13, 0xAF10] 0x8178
        (fun x => ∃ o' ∈ (F.blockObj o.2 (enginePre F.d o.1)).flatMap fun o' => [(enginePost F.d o'.1, o'.2)],
          Stage (Inv o'.2) o'.1 0x8178 0xFB x) := fun o =>
      (((Run.toC (((((H.det o.2).offs2 _).then ((H.det o.2).rel2 _)).then ((H.det o.2).gfx _)).then
        ((H.det o.2).blockMT _))).then (Run.toC (H.blockObj o.2 _))).bind (fun o' _ => tl o')).dom (by decide)
    exact (h1.bind (fun o _ => mid o)).dom (by decide)
  · rw [if_neg h]
    exact (Run.toC (run_dom ((H.det e).engSkip r (by simpa using h)) (by decide))).post
      fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩

/-- **`GameRoutines`, one piece per value of `$0E`**: entry 8 is the dispatch and `ctrl_run`; the others are `rout`. -/
theorem rout_run (e : E) (r : Ram) :
    RunC (Stage (Inv e) r 0xB04A 0xF7) VR 0xAEF6 (fun c => ∃ o ∈ routOut F e r, Stage (Inv o.2) o.1 0xAEF6 0xF9 c) := by
  by_cases h8 : r 0x0E = 8
  · have ex : routOut F e r = [(ctrlPart F.d r, e)] := by simp [routOut, h8]
    rw [ex]
    exact (((Run.toC ((H.det e).disp8 r h8)).then (ctrl_run (H.det e) r)).post
      fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩).dom (by decide)
  · have ex : routOut F e r = F.rout (r 0x0E) e r := by simp [routOut, h8]
    rw [ex]
    exact RunC.byInv (p := r 0x0E ≤ 12) (fun x ha hx => by rw [← ha 0x0E (by decide)]; exact H.i0E e x hx) (H.rout e r h8)

theorem tail_out (e : E) (r : Ram) :
    RunC (Stage (Inv e) r 0x8138 0xFC) VT 0x8178 (fun c => ∃ o ∈ tailOut F e r, Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  by_cases hp : paused r = true
  · have ex : tailOut F e r = [(r, e)] := by simp [tailOut, hp]
    rw [ex]
    exact (Run.toC (run_dom ((H.det e).pausedSkip r hp) (by decide))).post
      fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩
  have hp' : paused r = false := by simpa using hp
  by_cases hi : inPlay r = true
  · have ex : tailOut F e r = coreOut F e r := by simp [tailOut, hp', hi]
    rw [ex]
    have h := (Run.toC ((H.det e).sprites r hp')).then
      ((Run.toC ((H.det e).core _ hi)).then (rout_run H e _))
    exact (h.bind (fun o _ => engine_out H o.2 o.1)).dom (by decide)
  · have hi' : inPlay r = false := by simpa using hi
    have ex : tailOut F e r = F.other e r := by simp [tailOut, hp', hi']
    rw [ex]
    exact Run.toC (run_dom (((H.det e).sprites r hp').then (H.other e _ hi')) (by decide))

/-- **The normal-play handler run**, from the named segments: from `r₀` described by `e`, the run reaches
`$8178` in one of `playStep`'s outcomes for the joypad pair `ReadJoypads` stored. The entry predicate `E₀` (at
`$8082`), its form `E₁` at the upload (`$80C3`) and `E₂` after it are not part of `Inv`. -/
theorem play_run (e : E) (r₀ : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r₀ 0x8082 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStep F j₁ j₂ e r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  have D := H.det e
  have hhead := (((run_post (((((D.sh1 r₀).then (D.initScroll _)).then (D.sh2 _)).then (D.updateScreen _)).then
    (D.sh3 _)) fun c (h : Stage _ _ _ _ c) => (⟨h.here, h.agree, h.inv.1, h.frm⟩ : Stage (Inv e) _ _ _ c)).then
    (D.sound _)).then (D.joy _))
  have hrest : ∀ j₁ j₂, RunC (Stage (Inv e) ((r₀.set 0x6FC j₁).set 0x6FD j₂) 0x80EA 0xFC)
      (VT ++ [0x80EA, 0x80ED, 0x80F0]) 0x8178
      (fun c => ∃ o ∈ playStep F j₁ j₂ e r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) := fun j₁ j₂ =>
    ((Run.toC (((D.pause _).then (D.topScore _)).then (D.timers _))).then (tail_out H e _)).dom (by decide)
  exact ((Run.toC hhead).then (RunC.ex hrest)).dom (by decide)

end

end Smb.Sim
