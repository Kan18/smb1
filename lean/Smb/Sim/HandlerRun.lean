import Smb.Sim.HoleSeg
import Smb.Sim.LeafDone
import Smb.Sim.RomLeafDone
import Smb.Sim.AirSeg
import Smb.Sim.TimersSeg
import Smb.Sim.JoySeg
import Smb.Sim.SoundSeg
import Smb.Sim.Bgc.Seg
import Smb.Sim.Bgc.Post
import Smb.Sim.ShellBuf
import Smb.Sim.Gfx.Seg
import Smb.Sim.Writer.ColorLeaf
import Smb.Sim.Timer.Leaf
import Smb.Sim.Flag.Done
import Smb.Sim.Flag.Score
import Smb.Sim.CoreSeg
import Smb.Sim.EngIdleSeg
import Smb.Sim.EnemyLoopRun
import Smb.Exec.Play.Step
import Smb.Sim.ExecEq

/-!
# The normal-play handler run with its open pieces as hypotheses

`handler_run`: `play_run` with every proved segment filled in, for any run invariant `Inv` and entry predicates
`E₀` (at `$8082`) / `E₁` (at the upload, `$80C3`) / `E₂` (after it, through the buffer clear to `$80E4`). It
assumes two things:

* `Facts Inv E₀ E₁ E₂ lim1 lim2`: RAM-only facts (`FnKeeps` per proved functional segment, `LeafPre`/`LeafKeeps` per lifted
  leaf). For the spike's concrete invariant they are all proved: `Smb.Sim.Spike.facts_spike`.
* `Segs Inv E₀ E₁ G`: one staged segment per piece not yet proved, with model functions `G : Fns0`. Its
  field list is the progress measure.

`E₀`/`E₁`/`E₂` are not part of `Inv`: they hold at the entry and are used only up to `$80E4`. The upload is
the whole UpdateScreen call (`Reader.stage_updateScreen`, from `Committed lim1 lim2`); the shell around
it is split on the selector `$773` (0: buffer 1, 6: buffer 2) by `run_split`.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play Smb.Sim.Leaf

/-- **RAM-only facts** about the run invariant `Inv` and the entry predicates `E₀` (`$8082`), `E₁` (`$80C3`),
`E₂` (`$80C6`-`$80E4`), with the buffer limits `lim1`, `lim2` of `Committed`. -/
structure Facts (Inv E₀ E₁ E₂ : Ram → Prop) (lim1 lim2 : Nat) : Prop where
  kDisp : FnKeeps Inv (fun r => r.set 0x789 0x18)
  kGround : FnKeeps Inv onGroundApply
  kScroll : FnKeeps Inv scrollApply
  kId : FnKeeps Inv (fun r => r)
  kCtrlIn : FnKeeps Inv ctrlInApply
  kCtrl2 : FnKeeps Inv ctrl2Apply
  kHole : FnKeeps Inv holeApply
  kRel : FnKeeps Inv relApply
  kMsPre : FnKeeps Inv msPreApply
  kJumpSwim : FnKeeps Inv jumpSwimApply
  kFalling : FnKeeps Inv fallingApply
  kCore : FnKeeps Inv coreApply
  kEngIdle : FnKeeps Inv engIdleApply
  /-- One or two players (`GameCoreRoutine`'s `SavedJoypadBits,x`); for `InvP` from `spec_bgcInv`. -/
  i753 : ∀ x, Inv x → x 0x753 ≤ 1
  kPause : FnKeeps Inv pauseSt
  kTimers : FnKeeps Inv timersApply
  kGtIdle : LeafKeeps2 (fun x => Inv x ∧ gtIdle x) Inv spec_gtIdle
  kJoy : LeafKeeps Inv spec_joypads
  pSound : LeafPre Inv spec_sound
  kSound : LeafKeeps Inv spec_sound
  pBgc : ∀ x, Inv x → Bgc.BgcInv x
  kBgc : Bgc.BgcKeeps Inv
  pInitScroll : LeafPre (fun x => Inv x ∧ E₀ x) spec_initScroll
  kInitScroll : LeafKeeps2 (fun x => Inv x ∧ E₀ x) (fun x => Inv x ∧ E₀ x) spec_initScroll
  sel0 : ∀ x, E₀ x → x 0x773 = 0 ∨ x 0x773 = 6
  sel2 : ∀ x, E₂ x → x 0x773 = 0 ∨ x 0x773 = 6
  pUS : ∀ x, (Inv x ∧ E₁ x) → Reader.USPre lim1 lim2 x
  kUS : ∀ x y, (Inv x ∧ E₁ x) → Reader.USPost x y →
    (∀ a : UInt16, a < 0x800 → Reader.usF a = false → ¬ stackArea 0xFC (3 + 2) a → y a = x a) → Inv y ∧ E₂ y
  pTopScore : LeafPre Inv spec_topScore
  kTopScore : LeafKeeps Inv spec_topScore
  pFireball : LeafPre Inv spec_fireball
  kFireball : LeafKeeps Inv spec_fireball
  pBlockMT : LeafPre Inv spec_blockMT
  kBlockMT : LeafKeeps Inv spec_blockMT
  pBlockObjs : LeafPre Inv spec_blockObjs
  kBlockObjs : LeafKeeps Inv spec_blockObjs
  pMisc : LeafPre Inv spec_miscCore
  kMisc : LeafKeeps Inv spec_miscCore
  pCannons : LeafPre Inv spec_cannons
  kCannons : LeafKeeps Inv spec_cannons
  pWhirl : LeafPre Inv spec_whirl
  kWhirl : LeafKeeps Inv spec_whirl
  kFlagpole : LeafKeeps2 (fun x => Inv x ∧ x 0x1B ≠ 0x30) Inv spec_flagpole
  kFlag : Flag.FlagKeeps Inv
  kScore : Flag.FlagScoreKeeps Inv lim1 lim2
  p6EA : ∀ x, Inv x → x 0x6EA = 0x28 ∨ x 0x6EA = 0x70 ∨ x 0x6EA = 0xA8
  bCR : 0x34 ≤ lim1 ∧ lim1 ≤ 0x3E ∧ lim2 ≤ 0x390
  pCR : ∀ x, Inv x → Smb.Committed.Committed lim1 lim2 x
  pGT : ∀ x, Inv x → Smb.Committed.Committed lim1 lim2 x ∧ x 0x137 = 0 ∧ x 0x138 = 0
  kGT : ∀ x y, Inv x → Smb.Committed.Committed lim1 lim2 y →
    (∀ a : UInt16, a < 0x800 → Reader.gtF a = false → y a = x a) → (y 0xFC = x 0xFC ∨ y 0xFC = 0x40) →
    y 0x137 = 0 → y 0x138 = 0 → Inv y
  kCR : ∀ x y, Inv x → Smb.Committed.Committed lim1 lim2 y →
    (∀ a : UInt16, a < 0x800 → Reader.crF a = false → y a = x a) → Inv y
  pBbox : LeafPre Inv spec_bbox
  kBbox : LeafKeeps Inv spec_bbox
  pStarPal : LeafPre Inv spec_starPal
  kStarPal : LeafKeeps Inv spec_starPal
  pSh1 : LeafPre (fun x => Inv x ∧ E₀ x) spec_sh1
  kSh1 : LeafKeeps2 (fun x => Inv x ∧ E₀ x) (fun x => Inv x ∧ E₀ x) spec_sh1
  pSh2a : LeafPre (fun x => (Inv x ∧ E₀ x) ∧ x 0x773 = 0) spec_sh2a
  kSh2a : LeafKeeps2 (fun x => (Inv x ∧ E₀ x) ∧ x 0x773 = 0) (fun x => Inv x ∧ E₁ x) spec_sh2a
  pSh2b : LeafPre (fun x => (Inv x ∧ E₀ x) ∧ x 0x773 = 6) spec_sh2b
  kSh2b : LeafKeeps2 (fun x => (Inv x ∧ E₀ x) ∧ x 0x773 = 6) (fun x => Inv x ∧ E₁ x) spec_sh2b
  pSh3a : LeafPre (fun x => (Inv x ∧ E₂ x) ∧ x 0x773 = 0) spec_sh3a
  kSh3a : LeafKeeps2 (fun x => (Inv x ∧ E₂ x) ∧ x 0x773 = 0) (fun x => Inv x ∧ E₂ x) spec_sh3a
  pSh3b : LeafPre (fun x => (Inv x ∧ E₂ x) ∧ x 0x773 = 6) spec_sh3b
  kSh3b : LeafKeeps2 (fun x => (Inv x ∧ E₂ x) ∧ x 0x773 = 6) (fun x => Inv x ∧ E₂ x) spec_sh3b
  pOffs1 : LeafPre Inv spec_offs1
  kOffs1 : LeafKeeps Inv spec_offs1
  pOffs2 : LeafPre Inv spec_offs2
  kOffs2 : LeafKeeps Inv spec_offs2
  pSpr1 : LeafPre Inv spec_spr1
  kSpr1 : LeafKeeps Inv spec_spr1
  pSprT0 : LeafPre (fun x => Inv x ∧ paused x = false) spec_sprT0
  kSprT0 : LeafKeeps2 (fun x => Inv x ∧ paused x = false) Inv spec_sprT0
  pSprT1 : LeafPre (fun x => Inv x ∧ paused x = true) spec_sprT1
  kSprT1 : LeafKeeps2 (fun x => Inv x ∧ paused x = true) Inv spec_sprT1
  kEngPre : LeafKeeps2 (fun x => Inv x ∧ 3 ≤ x 0x772) Inv spec_engPre
  kEngSkip : LeafKeeps2 (fun x => Inv x ∧ x 0x772 < 3) Inv spec_engSkip
  pGfx : ∀ x, Inv x → x 0x6E4 = 4 ∧ x 0x711 = 0
  kGfx : Gfx.GfxKeeps Inv

/-- **The segments not yet proved.** -/
structure Segs (Inv E₀ E₁ : Ram → Prop) (G : Fns0) : Prop where
  msPreClimb : ∀ r, r 0x1D = 3 → StSeg Inv r 0xB12B 0xF7 (G.msPre r) 0xB33E 0xF5      -- climbing
  noMove : ∀ r, r 0x70B ≠ 0 → StSeg Inv r 0xB33E 0xF5 (G.noMove r) 0xB12E 0xF7
  climb : ∀ r, r 0x70B = 0 → r 0x1D ≠ 0 → r 0x1D ≠ 1 → r 0x1D ≠ 2 →
    StSeg Inv r 0xB33E 0xF5 (G.climb r) 0xB12E 0xF7
  jumpSwimRest : ∀ r, ¬ preJS r → StSeg Inv r 0xB376 0xF5 (G.jumpSwim r) 0xB12E 0xF7   -- swim, spring, fast
  fallingRest : ∀ r, ¬ preFA r → StSeg Inv r 0xB36D 0xF5 (G.falling r) 0xB12E 0xF7     -- spring, fast
  bgcPost : ∀ r, bgcOk r = false → Bgc.BgcPost Inv r (G.bgc r)  -- off the covered paths; safety: `Bgc.bgc_stage`
  holeFar : ∀ r, holeNear r = false → StSeg Inv r 0xB15D 0xF7 (G.hole r) 0xAEF6 0xF9   -- pit / cloud exit
  flagPost : ∀ r, flagHere r = true → (flagSliding r && flagDone r) = true → flagOk r = false →
    StSegC Inv r 0xAF32 0xF9 (G.flag r) 0xAF35 0xF9      -- the flag's score, two players or `$10F` > 4
  gameTimerTick : ∀ r, ¬ gtIdle r → clockZero r → StSegC Inv r 0xAF35 0xF9 (G.gameTimer r) 0xAF38 0xF9  -- time-up
  engEnd : ∀ r, engIdle r = false → StSeg Inv r 0xAF67 0xF9 (G.engEnd r) 0xAF92 0xF9   -- parser task or `$73D` ≥ $20 (bmi)

theorem hyps_of_open {Inv E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0} (A : Facts Inv E₀ E₁ E₂ lim1 lim2)
    (O : Segs Inv E₀ E₁ G) : Hyps Inv E₀ E₁ E₂ G.full where
  sh1 := done_sh1 A.pSh1 A.kSh1
  initScroll := done_initScroll A.pInitScroll A.kInitScroll
  sh2 := fun r => run_split (fun x h => A.sel0 x h.2) (done_sh2a A.pSh2a A.kSh2a r) (done_sh2b A.pSh2b A.kSh2b r)
  updateScreen := Reader.stage_updateScreen lim1 lim2 A.pUS A.kUS
  sh3 := fun r => run_split (fun x h => A.sel2 x h.2) (done_sh3a A.pSh3a A.kSh3a r) (done_sh3b A.pSh3b A.kSh3b r)
  sound := done_sound A.pSound A.kSound
  joy := done_joy A.kJoy
  pause := done_pause A.kPause
  topScore := done_topScore A.pTopScore A.kTopScore
  timers := done_timers A.kTimers
  pausedSkip := done_pausedSkip A.pSpr1 A.kSpr1 A.pSprT1 A.kSprT1
  sprites := done_sprites A.pSpr1 A.kSpr1 A.pSprT0 A.kSprT0
  core := done_core A.i753 A.kCore
  disp8 := done_disp8 A.kId
  ctrlIn := done_ctrlIn A.kCtrlIn
  msPre := fun r => by
    by_cases h : r 0x1D = 3
    · simp only [Fns0.full, h, if_true]; exact O.msPreClimb r h
    · simp only [Fns0.full, h, if_false]; exact done_msPre A.kMsPre r h
  noMove := O.noMove
  disp0 := done_disp0 A.kDisp
  disp1 := done_disp1 A.kDisp
  disp2 := done_disp2 A.kDisp
  climb := O.climb
  ground := done_ground A.kGround
  groundRet := done_groundRet A.kId
  jumpSwim := fun r => by
    by_cases h : r 0x70E = 0 ∧ r 0x9F + 0x40 < 0x80 ∧ r 0x704 = 0
    · simp only [Fns0.full, h, and_self, if_true]; exact done_jumpSwim A.kJumpSwim r h
    · simp only [Fns0.full, if_neg h]; exact O.jumpSwimRest r h
  falling := fun r => by
    by_cases h : r 0x70E = 0 ∧ r 0x9F + 0x40 < 0x80
    · simp only [Fns0.full, h, and_self, if_true]; exact done_falling A.kFalling r h
    · simp only [Fns0.full, if_neg h]; exact O.fallingRest r h
  ctrl2 := done_ctrl2 A.kCtrl2
  scroll := done_scroll A.kScroll
  offs := done_offs A.pOffs1 A.kOffs1
  rel := done_rel A.kRel
  bbox := done_bbox A.pBbox A.kBbox
  bgc := fun r => by
    cases h : bgcOk r
    · simp only [Fns0.full, Smb.Exec.Play.bgcOk_eq, Smb.Exec.Play.bgcApply_eq, h, Bool.false_eq_true, if_false]; exact Bgc.bgc_stage A.pBgc (O.bgcPost r h)
    · simp only [Fns0.full, Smb.Exec.Play.bgcOk_eq, Smb.Exec.Play.bgcApply_eq, h, if_true]; exact Bgc.bgc_stage A.pBgc (Bgc.bgcPost_ok' A.pBgc A.kBgc h)
  hole := fun r => by
    by_cases h : holeNear r = true
    · simp only [Fns0.full, h, if_true]; exact done_holeNear A.kHole r h
    · have h' : holeNear r = false := by simpa using h
      simp only [Fns0.full, h', if_false, Bool.false_eq_true]; exact O.holeFar r h'
  engSkip := done_engSkip A.kEngSkip
  engPre := done_engPre A.kEngPre
  fireball := done_fireball A.pFireball A.kFireball
  offs2 := done_offs2 A.pOffs2 A.kOffs2
  rel2 := done_rel2 A.kRel
  gfx := Gfx.done_gfx A.kGfx A.pGfx
  blockMT := done_blockMT A.pBlockMT A.kBlockMT
  misc := done_misc A.pMisc A.kMisc
  cannons := done_cannons A.pCannons A.kCannons
  whirl := done_whirl A.pWhirl A.kWhirl
  flagpole := fun r => by
    by_cases h : flagHere r = true
    · by_cases hs : (flagSliding r && flagDone r) = true
      · by_cases ho : flagOk r = true
        · simp only [Fns0.full, Smb.Exec.Play.flagHere_eq, Smb.Exec.Play.flagSliding_eq, Smb.Exec.Play.flagDone_eq, Smb.Exec.Play.flagOk_eq, Smb.Exec.Play.flagApply_eq, h, hs, ho, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_true, if_false]
          exact Flag.flag_score_stage lim1 lim2 A.bCR.1 A.bCR.2.1 (by have := A.bCR.2.2; omega) A.pCR A.p6EA
            A.kScore h hs ho
        · have ho' : flagOk r = false := by simpa using ho
          simp only [Fns0.full, Smb.Exec.Play.flagHere_eq, Smb.Exec.Play.flagSliding_eq, Smb.Exec.Play.flagDone_eq, Smb.Exec.Play.flagOk_eq, Smb.Exec.Play.flagApply_eq, h, hs, ho', Bool.not_false, Bool.and_true, if_true]
          exact O.flagPost r h hs ho'
      · have hs' : (flagSliding r && flagDone r) = false := by simpa using hs
        simp only [Fns0.full, Smb.Exec.Play.flagHere_eq, Smb.Exec.Play.flagSliding_eq, Smb.Exec.Play.flagDone_eq, Smb.Exec.Play.flagOk_eq, Smb.Exec.Play.flagApply_eq, h, hs', Bool.false_and, if_true, Bool.false_eq_true, if_false]
        exact Run.toC (Flag.flag_stage A.kFlag A.p6EA h hs')
    · have h' : r 0x1B ≠ 0x30 := by simpa [flagHere] using h
      simp only [Fns0.full, Smb.Exec.Play.flagHere_eq, Smb.Exec.Play.flagSliding_eq, Smb.Exec.Play.flagDone_eq, Smb.Exec.Play.flagOk_eq, Smb.Exec.Play.flagApply_eq, h, if_false]
      exact Run.toC (Flag.done_flagpole' A.kFlagpole r h')
  gameTimer := fun r => by
    by_cases h : gtIdle r
    · simp only [Fns0.full, h, if_true]; exact Run.toC (done_gtIdle A.kGtIdle r h)
    · by_cases hz : clockZero r
      · simp only [Fns0.full, h, hz, if_false, if_true]; exact O.gameTimerTick r h hz
      · simp only [Fns0.full, h, hz, if_false]
        simp only [gtIdle, not_or] at h
        obtain ⟨g0, g1, g2, g3, g4⟩ := h
        exact Reader.stSegC_gameTimer lim1 lim2 A.bCR.1 A.bCR.2.1 (by have := A.bCR.2.2; omega) A.pGT A.kGT r g0
          (by simpa using g1) g2 (by simpa using g3) (by simpa using g4) hz
  colorRot := Reader.stSegC_colorRot lim1 lim2 A.bCR.1 A.bCR.2.1 A.bCR.2.2 A.pCR A.kCR
  star := done_star A.pStarPal A.kStarPal
  engEnd := fun r => by
    cases h : engIdle r
    · simp only [Fns0.full, h, Bool.false_eq_true, if_false]; exact O.engEnd r h
    · simp only [Fns0.full, h, if_true]; exact done_engIdle A.kEngIdle r h
  ret := done_ret A.kId

/-- **The open segments with outcome sets**, and the deterministic open segments at every value of `E`. -/
structure SegsO {E : Type} (Inv : E → Ram → Prop) (E₀ E₁ : Ram → Prop) (G : Fns0O E) : Prop where
  det : ∀ e, Segs (Inv e) E₀ E₁ G.d
  other : ∀ e r, inPlay r = false → StSegOr Inv e r 0x8175 0xFB (G.other e r) 0x8178 0xFB
  i0E : ∀ e x, Inv e x → x 0x0E ≤ 12      -- an `Inv` clause to add (every write of `$0E` is a constant 0–12)
  rout : ∀ e r, r 0x0E ≠ 8 → r 0x0E ≤ 12 →
    RunC (Stage (Inv e) r 0xB04A 0xF7) VR 0xAEF6 (fun c => ∃ o ∈ G.rout (r 0x0E) e r, Stage (Inv o.2) o.1 0xAEF6 0xF9 c)
  /-- The enemy loop where the entry `P` fails on the machine RAM (a slot in use, …). -/
  enemiesRest : ∀ e r, Run (fun c => Stage (Inv e) r 0xAF01 0xF9 c ∧ ¬ Leaf.spec_enemyLoop.P c.p.ram)
    [0xAF01, 0xAF10] 0xAF10 (fun c => ∃ o ∈ G.enemies e r, Stage (Inv o.2) o.1 0xAF10 0xF9 c)
  /-- The empty loop's `$C1D5` exit, continued to `$AF10` (the load piece). -/
  load : ∀ e r, Run (LoadPre (Inv e) r) [0xAF01, 0xAF10] 0xAF10
    (fun c => ∃ o ∈ G.load e r, Stage (Inv o.2) o.1 0xAF10 0xF9 c)
  /-- The invariant survives an empty-loop pass to `$AF10`. -/
  kLoop : ∀ e, LoopKeeps (Inv e)

theorem hypsO_of_open {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0O E}
    (A : ∀ e, Facts (Inv e) E₀ E₁ E₂ lim1 lim2) (O : SegsO Inv E₀ E₁ G) : HypsO Inv E₀ E₁ E₂ G.full where
  det e := hyps_of_open (A e) (O.det e)
  other := O.other
  i0E := O.i0E
  rout := O.rout
  enemies e r := by
    have h := run_rows (enemies_proved (O.kLoop e) (O.load e r)) (O.enemiesRest e r)
    simpa only [StSegOr, Fns0O.full, List.append_assoc] using h
  blockObj e r := StSeg.toOr (done_blockObj (A e).pBlockObjs (A e).kBlockObjs r)

/-- **The normal-play handler run**, proved segments filled in; the open pieces are `SegsO`. -/
theorem handler_run {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0O E}
    (A : ∀ e, Facts (Inv e) E₀ E₁ E₂ lim1 lim2) (O : SegsO Inv E₀ E₁ G) (e : E) (r₀ : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r₀ 0x8082 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStep G.full j₁ j₂ e r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) :=
  play_run (hypsO_of_open A O) e r₀

end Smb.Sim
