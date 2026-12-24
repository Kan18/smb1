import Smb.Sim.RunPlay
import Smb.Sim.StepW

/-!
# The wide handler run

`play_runW`: as `play_run`, into `playStepW` (`Exec/Play/Step.lean`) from `HypsW` rows. Beside `play_run`, which is
unchanged.

`HypsW` is `HypsO` with five rows changed:
* three deterministic rows become outcome rows: `fireball` (`$AEFE`), `blockMT` (`$AF19`), `flag` (`$AF32`, clean);
  (`gfx` and `misc` stay deterministic rows, `d.gfx r` and `r`: their wide machine paths keep the model
  cells, and the proof splits them on the machine);
* `bgc` (`$B15A`, clean) and `engEnd` (`$AF67`) change `E`: their exit invariant is at `F.ctrlE e r` and
  `F.engEndE e r`, with `r` the RAM at the segment's entry.

The other deterministic rows are `HypsWD`: `Hyps` without those five. No ROM leaf is proved here; the new slots are
hypotheses, proved by the case split on each narrow condition.

A **site predicate** `Pl : Ram → Prop` on the model RAM. The eight rows whose leaves need the machine in play
(`bgc`, `fireball`, `gfx`, `cannons`, `whirl`, `flag`, `gameTimer`, `colorRot`) take `Pl r →`; `play_runW` threads
`Pl` from `PlayKeepsW F Pl`. `handler_runW` takes `Pl := inPlay`; `play_run_viaW` takes `Pl := True`.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play

/-- A clean staged segment with a list of outcomes (`StSegOr` under `RunC`). -/
def StSegOrC {E : Type} (Inv : E → Ram → Prop) (e : E) (r : Ram) (a : UInt16) (s : UInt8) (outs : List (Ram × E))
    (b : UInt16) (s' : UInt8) : Prop :=
  RunC (Stage (Inv e) r a s) [a, b] b (fun c => ∃ o ∈ outs, Stage (Inv o.2) o.1 b s' c)

/-- The deterministic rows of the wide run: `Hyps` without `bgc`, `fireball`, `blockMT`, `flagpole`, `engEnd`. -/
structure HypsWD (Pl : Ram → Prop) (Inv E₀ E₁ E₂ : Ram → Prop) (F : Fns)
    (postTimers : Ram → Ram → Prop := fun _ => Inv) : Prop where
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
  timers : ∀ r, StSeg2 Inv (postTimers r) r 0x80F0 0xFC (F.timers r) 0x8138 0xFC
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
  hole : ∀ r, StSeg Inv r 0xB15D 0xF7 (F.hole r) 0xAEF6 0xF9
  engSkip : ∀ r, r 0x772 < 3 → StSeg Inv r 0xAEF6 0xF9 (F.engSkip r) 0x8178 0xFB
  engPre : ∀ r, 3 ≤ r 0x772 → StSeg Inv r 0xAEF6 0xF9 r 0xAEFE 0xF9
  offs2 : ∀ r, StSeg Inv r 0xAF10 0xF9 (F.offs r) 0xAF13 0xF9
  rel2 : ∀ r, StSeg Inv r 0xAF13 0xF9 (F.rel r) 0xAF16 0xF9
  gfx : ∀ r, Pl r → StSeg Inv r 0xAF16 0xF9 (F.gfx r) 0xAF19 0xF9                       -- (L) narrow; `gfxRest`
  misc : ∀ r, StSeg Inv r 0xAF29 0xF9 r 0xAF2C 0xF9                            -- (L) narrow; `miscRest`
  cannons : ∀ r, Pl r → StSeg Inv r 0xAF2C 0xF9 r 0xAF2F 0xF9                         -- (L)
  whirl : ∀ r, Pl r → StSeg Inv r 0xAF2F 0xF9 r 0xAF32 0xF9                           -- (L)
  gameTimer : ∀ r, Pl r → StSegC Inv r 0xAF35 0xF9 (F.gameTimer r) 0xAF38 0xF9   -- needs the buffer bound (`RunC`)
  colorRot : ∀ r, Pl r → StSegC Inv r 0xAF38 0xF9 r 0xAF3B 0xF9   -- W4 appends to buffer 1: needs `$300 ≤ $34` (`RunC`)
  star : ∀ r, StSeg Inv r 0xAF3B 0xF9 (F.star r) 0xAF67 0xF9                   -- (L) music, palette
  ret : ∀ r, StSeg Inv r 0xAF92 0xF9 r 0x8178 0xFB

theorem Hyps.toWD {Pl Inv E₀ E₁ E₂ : Ram → Prop} {F : Fns} (H : Hyps Inv E₀ E₁ E₂ F) : HypsWD Pl Inv E₀ E₁ E₂ F :=
  { sh1 := H.sh1, initScroll := H.initScroll, sh2 := H.sh2, updateScreen := H.updateScreen, sh3 := H.sh3,
    sound := H.sound, joy := H.joy, pause := H.pause, topScore := H.topScore, timers := H.timers,
    pausedSkip := H.pausedSkip, sprites := H.sprites, core := H.core, disp8 := H.disp8, ctrlIn := H.ctrlIn,
    msPre := H.msPre, noMove := H.noMove, disp0 := H.disp0, disp1 := H.disp1, disp2 := H.disp2, climb := H.climb,
    ground := H.ground, groundRet := H.groundRet, jumpSwim := H.jumpSwim, falling := H.falling, ctrl2 := H.ctrl2,
    scroll := H.scroll, offs := H.offs, rel := H.rel, bbox := H.bbox, hole := H.hole, engSkip := H.engSkip,
    engPre := H.engPre, offs2 := H.offs2, rel2 := H.rel2, gfx := fun r _ => H.gfx r, misc := H.misc,
    cannons := fun r _ => H.cannons r, whirl := fun r _ => H.whirl r,
    gameTimer := fun r _ => H.gameTimer r, colorRot := fun r _ => H.colorRot r, star := H.star, ret := H.ret }

/-- The engine's outcome lists from each site (the pieces of `engineOutW`). -/
def outAF35 {E : Type} (F : FnsW E) (e : E) (r : Ram) : List (Ram × E) :=
  [(F.d.engEnd (F.d.star (F.d.gameTimer r)), F.engEndE e (F.d.star (F.d.gameTimer r)))]
def outAF2C {E : Type} (F : FnsW E) (e : E) (r : Ram) : List (Ram × E) := (F.flag e r).flatMap fun f => outAF35 F f.2 f.1
def outAF1C {E : Type} (F : FnsW E) (e : E) (r : Ram) : List (Ram × E) := (F.blockObj e r).flatMap fun b => outAF2C F b.2 b.1
def outAF19 {E : Type} (F : FnsW E) (e : E) (r : Ram) : List (Ram × E) := (F.blockMT e r).flatMap fun m => outAF1C F m.2 m.1

/-- **The wide rows**, at the site predicate `Pl`. -/
structure HypsW {E : Type} (Pl : Ram → Prop) (Inv : E → Ram → Prop) (E₀ E₁ E₂ : Ram → Prop) (F : FnsW E)
    (tick : E → Ram → E := fun e _ => e) : Prop where
  det : ∀ e, HypsWD Pl (Inv e) E₀ E₁ E₂ F.d (fun r => Inv (tick e r))
  other : ∀ e r, inPlay r = false → StSegOr Inv e r 0x8175 0xFB (F.other e r) 0x8178 0xFB
  i0E : ∀ e x, Inv e x → x 0x0E ≤ 12
  rout : ∀ e r, r 0x0E ≠ 8 → r 0x0E ≤ 12 →
    RunC (Stage (Inv e) r 0xB04A 0xF7) VR 0xAEF6 (fun c => ∃ o ∈ F.rout (r 0x0E) e r, Stage (Inv o.2) o.1 0xAEF6 0xF9 c)
  /-- `PlayerBGCollision`; the head hit's effect on `E` from the entry RAM. Clean (head hit appends to buffer 1). -/
  bgc : ∀ e r, Pl r → RunC (Stage (Inv e) r 0xB15A 0xF7) [0xB15A, 0xB15D] 0xB15D
    (Stage (Inv (F.ctrlE e r)) (F.d.bgc r) 0xB15D 0xF7)
  fireball : ∀ e r, Pl r → StSegOr Inv e r 0xAEFE 0xF9 (F.fireball e r) 0xAF01 0xF9
  enemies : ∀ e r, StSegOr Inv e r 0xAF01 0xF9 (F.enemies e r) 0xAF10 0xF9
  blockMT : ∀ e r, StSegOr Inv e r 0xAF19 0xF9 (F.blockMT e r) 0xAF1C 0xF9
  blockObj : ∀ e r, StSegOr Inv e r 0xAF1C 0xF9 (F.blockObj e r) 0xAF29 0xF9
  /-- `FlagpoleRoutine`; clean (the score path writes buffer 1). -/
  flag : ∀ e r, Pl r → StSegOrC Inv e r 0xAF32 0xF9 (F.flag e r) 0xAF35 0xF9
  /-- `ProcessAreaData` etc.; the parser's effect on `E` from the entry RAM. -/
  engEnd : ∀ e r, Run (Stage (Inv e) r 0xAF67 0xF9) [0xAF67, 0xAF92] 0xAF92
    (Stage (Inv (F.engEndE e r)) (F.d.engEnd r) 0xAF92 0xF9)

/-- **`Pl` along the run**: it holds at `bgc`'s site after an in-play prefix, at the engine's entry when the
engine runs, and every model piece between two of the eight sites keeps it. -/
structure PlayKeepsW {E : Type} (F : FnsW E) (Pl : Ram → Prop) : Prop where
  /-- `bgc`'s site `$B15A`: after `core` and `PlayerCtrlRoutine`'s prefix. -/
  pre : ∀ r, inPlay r = true → Pl (ctrlPreW F.d (F.d.core r))
  /-- The engine's entry `$AEF6` when the engine runs (`3 ≤ $772`), from every routine's outcome. -/
  eng : ∀ e r, inPlay r = true → ∀ o ∈ routOutW F e (F.d.core r), 3 ≤ o.1 0x772 → Pl o.1
  fireball : ∀ e r, Pl r → ∀ o ∈ F.fireball e r, Pl o.1
  enemies : ∀ e r, Pl r → ∀ o ∈ F.enemies e r, Pl o.1
  /-- `$AF10` → `$AF16` (`gfx`'s site). -/
  offsRel : ∀ r, Pl r → Pl (F.d.rel (F.d.offs r))
  gfx : ∀ r, Pl r → Pl (F.d.gfx r)
  blockMT : ∀ e r, Pl r → ∀ o ∈ F.blockMT e r, Pl o.1
  blockObj : ∀ e r, Pl r → ∀ o ∈ F.blockObj e r, Pl o.1
  flag : ∀ e r, Pl r → ∀ o ∈ F.flag e r, Pl o.1
  gameTimer : ∀ r, Pl r → Pl (F.d.gameTimer r)

theorem PlayKeepsW.triv {E : Type} (F : FnsW E) : PlayKeepsW F (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ => trivial⟩

section
variable {Pl Inv E₀ E₁ E₂ : Ram → Prop} {F : Fns} {postTimers : Ram → Ram → Prop}
  (H : HypsWD Pl Inv E₀ E₁ E₂ F postTimers)
include H

theorem move_runW (r : Ram) :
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

/-- `PlayerCtrlRoutine` up to `$B15A`. -/
theorem ctrlPre_runW (r : Ram) :
    Run (Stage Inv r 0xB0E9 0xF7) [0xB0E9, 0xB12B, 0xB33E, 0xB35A, 0xB36C, 0xB36D, 0xB376, 0xB12E, 0xB14C,
      0xB14F, 0xB152, 0xB155, 0xB15A] 0xB15A (Stage Inv (ctrlPreW F r) 0xB15A 0xF7) :=
  run_dom ((((((((H.ctrlIn r).then (H.msPre _)).then (move_runW H _)).then (H.ctrl2 _)).then
    (H.scroll _)).then (H.offs _)).then (H.rel _)).then (H.bbox _)) (by decide)

end

section
variable {E : Type} {Pl : Ram → Prop} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {F : FnsW E}
  {tick : E → Ram → E} (H : HypsW Pl Inv E₀ E₁ E₂ F tick) (PK : PlayKeepsW F Pl)
include H PK

/-- From `$AF35` (after the flag): `gameTimer`, `colorRot`, `star`, `engEnd` (updates `E`), `ret`. -/
theorem from_AF35 (e : E) (r : Ram) (hp : Pl r) :
    RunC (Stage (Inv e) r 0xAF35 0xF9) VE 0x8178 (fun c => ∃ o ∈ outAF35 F e r, Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  have D := H.det e
  have h := (((D.gameTimer r hp).then (D.colorRot _ (PK.gameTimer r hp))).then (Run.toC (D.star _))).then
    (Run.toC ((H.engEnd e _).then ((H.det (F.engEndE e (F.d.star (F.d.gameTimer r)))).ret _)))
  exact (h.post fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩).dom (by decide)

/-- From `$AF2C`: `cannons`, `whirl`, the flag's outcomes, then `from_AF35`. -/
theorem from_AF2C (e : E) (r : Ram) (hp : Pl r) :
    RunC (Stage (Inv e) r 0xAF2C 0xF9) VE 0x8178 (fun c => ∃ o ∈ outAF2C F e r, Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  have D := H.det e
  have h := (Run.toC ((D.cannons r hp).then (D.whirl _ hp))).then (H.flag e _ hp)
  exact (h.bind (fun f hf => from_AF35 H PK f.2 f.1 (PK.flag e r hp f hf))).dom (by decide)

theorem from_AF29 (e : E) (r : Ram) (hp : Pl r) :
    RunC (Stage (Inv e) r 0xAF29 0xF9) VE 0x8178 (fun c => ∃ o ∈ outAF2C F e r, Stage (Inv o.2) o.1 0x8178 0xFB c) :=
  ((Run.toC ((H.det e).misc r)).then (from_AF2C H PK e r hp)).dom (by decide)

theorem from_AF1C (e : E) (r : Ram) (hp : Pl r) :
    RunC (Stage (Inv e) r 0xAF1C 0xF9) VE 0x8178 (fun c => ∃ o ∈ outAF1C F e r, Stage (Inv o.2) o.1 0x8178 0xFB c) :=
  ((Run.toC (H.blockObj e r)).bind (fun b hb => from_AF29 H PK b.2 b.1 (PK.blockObj e r hp b hb))).dom (by decide)

theorem from_AF19 (e : E) (r : Ram) (hp : Pl r) :
    RunC (Stage (Inv e) r 0xAF19 0xF9) VE 0x8178 (fun c => ∃ o ∈ outAF19 F e r, Stage (Inv o.2) o.1 0x8178 0xFB c) :=
  ((Run.toC (H.blockMT e r)).bind (fun m hm => from_AF1C H PK m.2 m.1 (PK.blockMT e r hp m hm))).dom (by decide)

theorem from_AF16 (e : E) (r : Ram) (hp : Pl r) :
    RunC (Stage (Inv e) r 0xAF16 0xF9) VE 0x8178
      (fun c => ∃ o ∈ outAF19 F e (F.d.gfx r), Stage (Inv o.2) o.1 0x8178 0xFB c) :=
  ((Run.toC ((H.det e).gfx r hp)).then (from_AF19 H PK e _ (PK.gfx r hp))).dom (by decide)

/-- **`GameEngine` from `$AF01`** into `engineOutW`. -/
theorem from_AF01 (e : E) (r : Ram) (hp : Pl r) :
    RunC (Stage (Inv e) r 0xAF01 0xF9) VE 0x8178
      (fun c => ∃ o ∈ engineOutW F e r, Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  have mid : ∀ o : Ram × E, Pl o.1 → RunC (Stage (Inv o.2) o.1 0xAF10 0xF9) VE 0x8178
      (fun c => ∃ o' ∈ outAF19 F o.2 (F.d.gfx (F.d.rel (F.d.offs o.1))), Stage (Inv o'.2) o'.1 0x8178 0xFB c) := fun o ho =>
    ((Run.toC (((H.det o.2).offs2 _).then ((H.det o.2).rel2 _))).then
      (from_AF16 H PK o.2 _ (PK.offsRel _ ho))).dom (by decide)
  exact ((Run.toC (H.enemies e r)).bind (fun o h => mid o (PK.enemies e r hp o h))).dom (by decide)

/-- From `$AEF6`: `engSkip`, or `engPre`, the fireball's outcomes and the engine: `tailEngW`. -/
theorem engine_outW (e : E) (r : Ram) (hp : 3 ≤ r 0x772 → Pl r) :
    RunC (Stage (Inv e) r 0xAEF6 0xF9) VE 0x8178
      (fun c => ∃ o ∈ tailEngW F (r, e), Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  unfold tailEngW
  by_cases h : 3 ≤ r 0x772
  · simp only [h, ↓reduceIte]
    have h0 := (Run.toC ((H.det e).engPre r h)).then (Run.toC (H.fireball e r (hp h)))
    exact (h0.bind (fun q hq => from_AF01 H PK q.2 q.1 (PK.fireball e r (hp h) q hq))).dom (by decide)
  · simp only [h, ↓reduceIte]
    exact (Run.toC (run_dom ((H.det e).engSkip r (by simpa using h)) (by decide))).post
      fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩

omit PK in
/-- `PlayerCtrlRoutine` with the head hit's `E` update. -/
theorem ctrl_runW (e : E) (r : Ram) (hp : Pl (ctrlPreW F.d r)) :
    RunC (Stage (Inv e) r 0xB0E9 0xF7) VC 0xAEF6
      (Stage (Inv (F.ctrlE e (ctrlPreW F.d r))) (F.d.hole (F.d.bgc (ctrlPreW F.d r))) 0xAEF6 0xF9) :=
  (((Run.toC (ctrlPre_runW (H.det e) r)).then (H.bgc e _ hp)).then
    (Run.toC ((H.det (F.ctrlE e (ctrlPreW F.d r))).hole _))).dom (by decide)

theorem rout_runW (e : E) (r : Ram) (hp : Pl (ctrlPreW F.d r)) :
    RunC (Stage (Inv e) r 0xB04A 0xF7) VR 0xAEF6
      (fun c => ∃ o ∈ routOutW F e r, Stage (Inv o.2) o.1 0xAEF6 0xF9 c) := by
  by_cases h8 : r 0x0E = 8
  · have ex : routOutW F e r = [(F.d.hole (F.d.bgc (ctrlPreW F.d r)), F.ctrlE e (ctrlPreW F.d r))] := by
      simp [routOutW, h8]
    rw [ex]
    exact (((Run.toC ((H.det e).disp8 r h8)).then (ctrl_runW H e r hp)).post
      fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩).dom (by decide)
  · have ex : routOutW F e r = F.rout (r 0x0E) e r := by simp [routOutW, h8]
    rw [ex]
    exact RunC.byInv (p := r 0x0E ≤ 12) (fun x ha hx => by rw [← ha 0x0E (by decide)]; exact H.i0E e x hx) (H.rout e r h8)

theorem tail_outW (e : E) (r : Ram) :
    RunC (Stage (Inv e) r 0x8138 0xFC) VT 0x8178
      (fun c => ∃ o ∈ tailOutW F e r, Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  by_cases hp : paused r = true
  · have ex : tailOutW F e r = [(r, e)] := by simp [tailOutW, hp]
    rw [ex]
    exact (Run.toC (run_dom ((H.det e).pausedSkip r hp) (by decide))).post
      fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩
  have hp' : paused r = false := by simpa using hp
  by_cases hi : inPlay r = true
  · have ex : tailOutW F e r = coreOutW F e r := by simp [tailOutW, hp', hi]
    rw [ex]
    have h := (Run.toC ((H.det e).sprites r hp')).then
      ((Run.toC ((H.det e).core _ hi)).then (rout_runW H PK e _ (PK.pre r hi)))
    exact (h.bind (fun o ho => engine_outW H PK o.2 o.1 (PK.eng e r hi o ho))).dom (by decide)
  · have hi' : inPlay r = false := by simpa using hi
    have ex : tailOutW F e r = F.other e r := by simp [tailOutW, hp', hi']
    rw [ex]
    exact Run.toC (run_dom (((H.det e).sprites r hp').then (H.other e _ hi')) (by decide))

/-- The shared body after the first shell segment. -/
theorem play_runW_tick_from_80AB (e : E) (r₀ : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r₀ 0x80AB 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStepW F j₁ j₂ (tick e (F.d.pause ((r₀.set 0x6FC j₁).set 0x6FD j₂))) r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  have D := H.det e
  have hhead := (((run_post ((((D.initScroll r₀).then (D.sh2 _)).then (D.updateScreen _)).then
    (D.sh3 _)) fun c (h : Stage _ _ _ _ c) => (⟨h.here, h.agree, h.inv.1, h.frm⟩ : Stage (Inv e) _ _ _ c)).then
    (D.sound _)).then (D.joy _))
  have hrest : ∀ j₁ j₂, RunC (Stage (Inv e) ((r₀.set 0x6FC j₁).set 0x6FD j₂) 0x80EA 0xFC)
      (VT ++ [0x80EA, 0x80ED, 0x80F0]) 0x8178
      (fun c => ∃ o ∈ playStepW F j₁ j₂ (tick e (F.d.pause ((r₀.set 0x6FC j₁).set 0x6FD j₂))) r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) := fun j₁ j₂ =>
    ((Run.toC (((D.pause _).then (D.topScore _)).then (D.timers _))).then (tail_outW H PK (tick e _) _)).dom (by decide)
  exact ((Run.toC hhead).then (RunC.ex hrest)).dom (by decide)

end

section
variable {E : Type} {Pl : Ram → Prop} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {F : FnsW E}
  (H : HypsW Pl Inv E₀ E₁ E₂ F) (PK : PlayKeepsW F Pl)
include H PK

/-- The original handler body keeps its extension at the timer row. -/
theorem play_runW_from_80AB (e : E) (r₀ : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r₀ 0x80AB 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStepW F j₁ j₂ e r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) :=
  play_runW_tick_from_80AB H PK e r₀

/-- **The wide handler run**: from `r₀` described by `e`, the run reaches `$8178` in one of `playStepW`'s
outcomes for the joypad pair `ReadJoypads` stored. -/
theorem play_runW (e : E) (r₀ : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r₀ 0x8082 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStepW F j₁ j₂ e r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) :=
  ((Run.toC ((H.det e).sh1 r₀)).then (play_runW_from_80AB H PK e r₀)).dom (by decide)

end

/-- **Today's rows give the wide rows** for `FnsW.ofO` (so `HypsW` asks no more than `HypsO` there). -/
theorem HypsO.toW {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {F : FnsO E}
    (H : HypsO Inv E₀ E₁ E₂ F) : HypsW (fun _ => True) Inv E₀ E₁ E₂ (FnsW.ofO F) :=
  { det := fun e => (H.det e).toWD, other := H.other, i0E := H.i0E, rout := H.rout,
    bgc := fun e r _ => (H.det e).bgc r, fireball := fun e r _ => StSeg.toOr ((H.det e).fireball r),
    enemies := H.enemies, blockMT := fun e r => StSeg.toOr ((H.det e).blockMT r), blockObj := H.blockObj,
    flag := fun e r _ => ((H.det e).flagpole r).post fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩,
    engEnd := fun e r => (H.det e).engEnd r }

/-- `play_run` again, through the wide run (a check that the composition is the old one at `FnsW.ofO`). -/
theorem play_run_viaW {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {F : FnsO E}
    (H : HypsO Inv E₀ E₁ E₂ F) (e : E) (r₀ : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r₀ 0x8082 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStep F j₁ j₂ e r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  have h := play_runW (HypsO.toW H) (PlayKeepsW.triv _) e r₀
  simp only [playStepW_ofO] at h
  exact h

#print axioms play_runW
#print axioms play_run_viaW

end Smb.Sim
