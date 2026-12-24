import Smb.Sim.HandlerRun
import Smb.Sim.RunPlayW
import Smb.Model.Game.Ext
import Smb.Sim.PlayKeep

/-!
# The wide handler run with its open pieces as hypotheses

`handler_runW`: `play_runW` with every proved segment filled in, into `playStepW (Fns0W.full G)`. Beside
`handler_run`, which is unchanged. It assumes:

* `FactsW Inv ..`: `Facts` without the entry conditions that are not invariants (`pFireball`, `pBlockMT`,
  `pBlockObjs`, `pMisc`, `pStarPal`, `pGfx`), and in their place the leaves' entry conditions from `Inv` **and the
  narrow condition** (`pFireballN` …) and `p6E4`.
* `LinksW Inv G`: the model's tests on `E` give the machine's narrow conditions, in play (`$770 = 1`,
  `$772 ≠ 0`: `playPhase`).
* `SegsW Inv E₀ E₁ G`: `SegsO` and the new open rows.

The six splits:
* fireball (`$756`), star (`$79F`): on the model's test, both model cells (`stage_and`);
* blockMT, blockObj: on the model's test on `E`; in its narrow branch, a machine split on play, the link giving
  the leaf's condition; off play an open row (`blockMTOff`, `blockObjOff`);
* gfx (`$711`), misc (`$2A`–`$32`): no model split; a machine split (`run_cases`), the open rows `gfxRest` and
  `miscRest` concluding the narrow outcome.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play Smb.Sim.Leaf

/-- `Pl` reads `$770`/`$772` only (`inPlay`, and `True`). -/
def PlCells (Pl : Ram → Prop) : Prop := ∀ x y, x 0x770 = y 0x770 → x 0x772 = y 0x772 → Pl x → Pl y

/-- **RAM-only facts** of the wide run (`Facts` with the narrow leaves' entry conditions under their test).
The nine facts that hold only in play take `Pl x` (`Pl := fun x => inPlay x = true` in `handler_runW`;
`Pl := True` for the check `handler_run_viaW`). -/
structure FactsW (Pl Inv E₀ E₁ E₂ : Ram → Prop) (lim1 lim2 : Nat)
    (timerKeep : Prop := FnKeeps Inv timersApply) : Prop where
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
  i753 : ∀ x, Inv x → Pl x → x 0x753 ≤ 1
  kPause : FnKeeps Inv pauseSt
  kTimers : timerKeep
  kGtIdle : LeafKeeps2 (fun x => Inv x ∧ gtIdle x) Inv spec_gtIdle
  kJoy : LeafKeeps Inv spec_joypads
  pSound : LeafPre Inv spec_sound
  kSound : LeafKeeps Inv spec_sound
  pBgc : ∀ x, Inv x → Pl x → Bgc.BgcInv x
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
  kFireball : LeafKeeps Inv spec_fireball
  kBlockMT : LeafKeeps Inv spec_blockMT
  /-- Under the narrow condition only (all `blockObj_m` uses; `ExtKeep.keeps_blockObjs_ext` has this form). -/
  kBlockObjs : LeafKeeps2 (fun x => Inv x ∧ blockObjNarrow x = true) Inv spec_blockObjs
  kMisc : LeafKeeps Inv spec_miscCore
  pCannons : LeafPre (fun x => Inv x ∧ Pl x) spec_cannons
  kCannons : LeafKeeps Inv spec_cannons
  pWhirl : LeafPre (fun x => Inv x ∧ Pl x) spec_whirl
  kWhirl : LeafKeeps Inv spec_whirl
  kFlagpole : LeafKeeps2 (fun x => Inv x ∧ x 0x1B ≠ 0x30) Inv spec_flagpole
  kFlag : Flag.FlagKeeps Inv
  kScore : Flag.FlagScoreKeeps Inv lim1 lim2
  p6EA : ∀ x, Inv x → Pl x → x 0x6EA = 0x28 ∨ x 0x6EA = 0x70 ∨ x 0x6EA = 0xA8
  bCR : 0x34 ≤ lim1 ∧ lim1 ≤ 0x3E ∧ lim2 ≤ 0x390
  pCR : ∀ x, Inv x → Pl x → Smb.Committed.Committed lim1 lim2 x
  pGT : ∀ x, Inv x → Pl x → Smb.Committed.Committed lim1 lim2 x ∧ x 0x137 = 0 ∧ x 0x138 = 0
  kGT : ∀ x y, Inv x → Smb.Committed.Committed lim1 lim2 y →
    (∀ a : UInt16, a < 0x800 → Reader.gtF a = false → y a = x a) → (y 0xFC = x 0xFC ∨ y 0xFC = 0x40) →
    y 0x137 = 0 → y 0x138 = 0 → Inv y
  kCR : ∀ x y, Inv x → Smb.Committed.Committed lim1 lim2 y →
    (∀ a : UInt16, a < 0x800 → Reader.crF a = false → y a = x a) → Inv y
  pBbox : LeafPre Inv spec_bbox
  kBbox : LeafKeeps Inv spec_bbox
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
  kGfx : Gfx.GfxKeeps Inv
  /-- The narrow leaves' entry conditions from `Inv` and the narrow test (in place of `Facts`' `pFireball`,
  `pBlockMT`, `pBlockObjs`, `pMisc`, `pStarPal`, and `pGfx`'s `$711`). -/
  pFireballN : LeafPre (fun x => (Inv x ∧ fireNarrow x = true) ∧ Pl x) spec_fireball
  pBlockMTN : LeafPre (fun x => Inv x ∧ blockMTNarrow x = true) spec_blockMT
  pBlockObjsN : LeafPre (fun x => Inv x ∧ blockObjNarrow x = true) spec_blockObjs
  pMiscN : LeafPre (fun x => Inv x ∧ miscNarrow x = true) spec_miscCore
  pStarPalN : LeafPre (fun x => Inv x ∧ starNarrow x = true) spec_starPal
  p6E4 : ∀ x, Inv x → Pl x → x 0x6E4 = 4

/-- The machine is in play at an engine site (`playPhase`). -/
def PlayM (x : Ram) : Prop := x 0x770 = 1 ∧ x 0x772 ≠ 0

/-- **The links** (one direction): in play, the model's test on `E` gives the machine's narrow condition. -/
structure LinksW {E : Type} (Inv : E → Ram → Prop) (G : Fns0W E) : Prop where
  blockMT : ∀ e x, Inv e x → x 0x770 = 1 → x 0x772 ≠ 0 → G.blockMTT e = true → blockMTNarrow x = true
  /-- the machine condition (`Smb.Model.Game.noBounce`, `blockObj_link`), not the narrow one. -/
  blockObj : ∀ e x, Inv e x → x 0x770 = 1 → x 0x772 ≠ 0 → G.blockObjT e = true →
    Smb.Model.Game.noBounce x = true

/-- **The open rows of the wide run.** -/
structure SegsW {E : Type} (Inv : E → Ram → Prop) (E₀ E₁ : Ram → Prop) (G : Fns0W E) : Prop where
  o : SegsO Inv E₀ E₁ G.o
  /-- Model wide branches. -/
  fireballW : ∀ e r, fireNarrow r = false → StSegOr Inv e r 0xAEFE 0xF9 (G.fireballW e r) 0xAF01 0xF9
  blockMTW : ∀ e r, G.blockMTT e = false → StSegOr Inv e r 0xAF19 0xF9 (G.blockMTW e r) 0xAF1C 0xF9
  blockObjW : ∀ e r, G.blockObjT e = false → StSegOr Inv e r 0xAF1C 0xF9 (G.blockObjW e r) 0xAF29 0xF9
  starW : ∀ e r, starNarrow r = false → StSeg (Inv e) r 0xAF3B 0xF9 (G.starW r) 0xAF67 0xF9
  /-- Machine wide branches, concluding the narrow outcome: `$711 ≠ 0` (to `d.gfx r = gfxApply r`). -/
  gfxRest : ∀ e r, Run (fun c => Stage (Inv e) r 0xAF16 0xF9 c ∧ ¬ c.p.ram 0x711 = 0) [0xAF16, 0xAF19] 0xAF19
    (Stage (Inv e) (gfxApply r) 0xAF19 0xF9)
  /-- `$2A`–`$32` not all 0 (to `r`). Needs an invariant excluding the hammer path (d7 set). -/
  miscRest : ∀ e r, Run (fun c => Stage (Inv e) r 0xAF29 0xF9 c ∧ ¬ miscNarrow c.p.ram = true) [0xAF29, 0xAF2C]
    0xAF2C (Stage (Inv e) r 0xAF2C 0xF9)
  /-- The test on `E` is true but the machine is not in play at the site. -/
  blockMTOff : ∀ e r, G.blockMTT e = true →
    Run (fun c => Stage (Inv e) r 0xAF19 0xF9 c ∧ ¬ PlayM c.p.ram) [0xAF19, 0xAF1C] 0xAF1C (Stage (Inv e) r 0xAF1C 0xF9)
  blockObjOff : ∀ e r, G.blockObjT e = true →
    Run (fun c => Stage (Inv e) r 0xAF1C 0xF9 c ∧ ¬ PlayM c.p.ram) [0xAF1C, 0xAF29] 0xAF29 (Stage (Inv e) r 0xAF29 0xF9)
  /-- The test on `E` is true, the machine in play with no bouncing block object (`noBounce`) but `$26`/`$27`
  not both 0: the chunk path of `BlockObjectsCore`. It keeps `Inv e`; among `extCells` it writes only `$26+i`, to a
  value whose low nybble is not 1, and no `Mcell` cell. -/
  blockObjChunk : ∀ e r, G.blockObjT e = true →
    Run (fun c => Stage (Inv e) r 0xAF1C 0xF9 c ∧ PlayM c.p.ram ∧ Smb.Model.Game.noBounce c.p.ram = true ∧
      ¬ blockObjNarrow c.p.ram = true) [0xAF1C, 0xAF29] 0xAF29 (Stage (Inv e) r 0xAF29 0xF9)
  /-- The `E` updates where they change `e` (where they don't, the narrow rows serve). -/
  bgcE : ∀ e r, G.ctrlE e r ≠ e → RunC (Stage (Inv e) r 0xB15A 0xF7) [0xB15A, 0xB15D] 0xB15D
    (Stage (Inv (G.ctrlE e r)) (G.o.d.full.bgc r) 0xB15D 0xF7)
  engEndE : ∀ e r, G.engEndE e r ≠ e → Run (Stage (Inv e) r 0xAF67 0xF9) [0xAF67, 0xAF92] 0xAF92
    (Stage (Inv (G.engEndE e r)) (G.o.d.full.engEnd r) 0xAF92 0xF9)

/-- A piece split on a condition of the machine state at entry, both rows to the same post. -/
theorem run_cases {P Q C : Plan.Core → Prop} {V : List UInt16} {b : UInt16}
    (h₁ : Run (fun c => P c ∧ C c) V b Q) (h₂ : Run (fun c => P c ∧ ¬ C c) V b Q) : Run P V b Q := by
  classical
  intro δ _ t hp
  by_cases hc : C t.core
  · exact h₁ δ t ⟨hp, hc⟩
  · exact h₂ δ t ⟨hp, hc⟩

/-! ## The play predicate at a site -/

theorem stage_pl {Pl Inv : Ram → Prop} (hPl : PlCells Pl) {r : Ram} {pc : UInt16} {s : UInt8} (hp : Pl r)
    {c : Plan.Core} (h : Stage Inv r pc s c) : Stage (fun x => Inv x ∧ Pl x) r pc s c :=
  stage_and (fun x ha => hPl r x (ha 0x770 (by decide)).symm (ha 0x772 (by decide)).symm hp) h

theorem stage_fst {Inv J : Ram → Prop} {r : Ram} {pc : UInt16} {s : UInt8} {c : Plan.Core}
    (h : Stage (fun x => Inv x ∧ J x) r pc s c) : Stage Inv r pc s c :=
  ⟨h.here, h.agree, h.inv.1, h.frm⟩

/-- A run from `Stage (Inv ∧ Pl)` runs from `Stage Inv` when the model RAM satisfies `Pl`. -/
theorem run_pl {Pl Inv : Ram → Prop} (hPl : PlCells Pl) {r : Ram} {a : UInt16} {s : UInt8} {V : List UInt16}
    {b : UInt16} {Q : Plan.Core → Prop} (hp : Pl r) (h : Run (Stage (fun x => Inv x ∧ Pl x) r a s) V b Q) :
    Run (Stage Inv r a s) V b Q :=
  run_pre h fun _ hc => stage_pl hPl hp hc

theorem stSeg_pl {Pl Inv : Ram → Prop} (hPl : PlCells Pl) {r r' : Ram} {a b : UInt16} {s s' : UInt8} (hp : Pl r)
    (h : StSeg (fun x => Inv x ∧ Pl x) r a s r' b s') : StSeg Inv r a s r' b s' :=
  run_post (run_pl hPl hp h) fun _ hc => stage_fst hc

theorem stSegC_pl {Pl Inv : Ram → Prop} (hPl : PlCells Pl) {r r' : Ram} {a b : UInt16} {s s' : UInt8} (hp : Pl r)
    (h : StSegC (fun x => Inv x ∧ Pl x) r a s r' b s') : StSegC Inv r a s r' b s' := by
  refine RunC.post (Q := Stage (fun x => Inv x ∧ Pl x) r' b s') ?_ fun _ hc => stage_fst (J := Pl) hc
  intro δ _ t hc
  exact h δ t (stage_pl hPl hp hc)

theorem plCells_inPlay : PlCells (fun x => inPlay x = true) := fun x y h0 h2 h => by
  simp only [inPlay, Bool.and_eq_true, beq_iff_eq] at h ⊢; rw [← h0, ← h2]; exact h

theorem plCells_true : PlCells (fun _ => True) := fun _ _ _ _ _ => trivial

/-! ## The narrow leaves under their condition -/

/-- The fireball leaf in play (its `$74E` fact holds in play). -/
theorem fire_np {Pl Inv : Ram → Prop} (hPl : PlCells Pl)
    (hP : LeafPre (fun x => (Inv x ∧ fireNarrow x = true) ∧ Pl x) spec_fireball)
    (hK : LeafKeeps Inv spec_fireball) (r : Ram) (hn : fireNarrow r = true) (hp : Pl r) :
    StSeg Inv r 0xAEFE 0xF9 r 0xAF01 0xF9 :=
  run_pre (stage_of_spec2 spec_fireball check_fireball facts_fireball.1 facts_fireball.2.1 facts_fireball.2.2.1
      facts_fireball.2.2.2 hP (fun x y hx => hK x y hx.1.1) r)
    (fun _ h => stage_pl hPl hp (stage_and (J := fun x => fireNarrow x = true)
      (fun x ha => by rw [show fireNarrow x = fireNarrow r by simp only [fireNarrow, ha 0x756 (by decide)]]; exact hn) h))

theorem fire_n {Inv : Ram → Prop} (hP : LeafPre (fun x => Inv x ∧ fireNarrow x = true) spec_fireball)
    (hK : LeafKeeps Inv spec_fireball) (r : Ram) (hn : fireNarrow r = true) :
    StSeg Inv r 0xAEFE 0xF9 r 0xAF01 0xF9 :=
  run_pre (stage_of_spec2 spec_fireball check_fireball facts_fireball.1 facts_fireball.2.1 facts_fireball.2.2.1
      facts_fireball.2.2.2 hP (fun x y hx => hK x y hx.1) r)
    (fun _ h => stage_and (J := fun x => fireNarrow x = true)
      (fun x ha => by rw [show fireNarrow x = fireNarrow r by simp only [fireNarrow, ha 0x756 (by decide)]]; exact hn) h)

theorem star_n {Inv : Ram → Prop} (hP : LeafPre (fun x => Inv x ∧ starNarrow x = true) spec_starPal)
    (hK : LeafKeeps Inv spec_starPal) (r : Ram) (hn : starNarrow r = true) :
    StSeg Inv r 0xAF3B 0xF9 r 0xAF67 0xF9 :=
  run_pre (stage_of_spec2 spec_starPal check_starPal facts_starPal.1 facts_starPal.2.1 facts_starPal.2.2.1
      facts_starPal.2.2.2 hP (fun x y hx => hK x y hx.1) r)
    (fun _ h => stage_and (J := fun x => starNarrow x = true)
      (fun x ha => by rw [show starNarrow x = starNarrow r by simp only [starNarrow, ha 0x79F (by decide)]]; exact hn) h)

theorem blockMT_m {Inv : Ram → Prop} (hP : LeafPre (fun x => Inv x ∧ blockMTNarrow x = true) spec_blockMT)
    (hK : LeafKeeps Inv spec_blockMT) (r : Ram) :
    Run (fun c => Stage Inv r 0xAF19 0xF9 c ∧ blockMTNarrow c.p.ram = true) [0xAF19, 0xAF1C] 0xAF1C
      (Stage Inv r 0xAF1C 0xF9) :=
  run_pre (stage_of_spec2 spec_blockMT check_blockMT facts_blockMT.1 facts_blockMT.2.1 facts_blockMT.2.2.1
      facts_blockMT.2.2.2 hP (fun x y hx => hK x y hx.1) r)
    (fun _ h => ⟨h.1.here, h.1.agree, ⟨h.1.inv, h.2⟩, h.1.frm⟩)

theorem blockObj_m {Inv : Ram → Prop} (hP : LeafPre (fun x => Inv x ∧ blockObjNarrow x = true) spec_blockObjs)
    (hK : LeafKeeps2 (fun x => Inv x ∧ blockObjNarrow x = true) Inv spec_blockObjs) (r : Ram) :
    Run (fun c => Stage Inv r 0xAF1C 0xF9 c ∧ blockObjNarrow c.p.ram = true) [0xAF1C, 0xAF29] 0xAF29
      (Stage Inv r 0xAF29 0xF9) :=
  run_pre (stage_of_spec2 spec_blockObjs check_blockObjs facts_blockObjs.1 facts_blockObjs.2.1
      facts_blockObjs.2.2.1 facts_blockObjs.2.2.2 hP hK r)
    (fun _ h => ⟨h.1.here, h.1.agree, ⟨h.1.inv, h.2⟩, h.1.frm⟩)

theorem misc_m {Inv : Ram → Prop} (hP : LeafPre (fun x => Inv x ∧ miscNarrow x = true) spec_miscCore)
    (hK : LeafKeeps Inv spec_miscCore) (r : Ram) :
    Run (fun c => Stage Inv r 0xAF29 0xF9 c ∧ miscNarrow c.p.ram = true) [0xAF29, 0xAF2C] 0xAF2C
      (Stage Inv r 0xAF2C 0xF9) :=
  run_pre (stage_of_spec2 spec_miscCore check_miscCore facts_miscCore.1 facts_miscCore.2.1 facts_miscCore.2.2.1
      facts_miscCore.2.2.2 hP (fun x y hx => hK x y hx.1) r)
    (fun _ h => ⟨h.1.here, h.1.agree, ⟨h.1.inv, h.2⟩, h.1.frm⟩)

theorem gfx_m {Pl Inv : Ram → Prop} (hPl : PlCells Pl) (hK : Gfx.GfxKeeps Inv)
    (h6 : ∀ x, Inv x → Pl x → x 0x6E4 = 4) (r : Ram) (hp : Pl r) :
    Run (fun c => Stage Inv r 0xAF16 0xF9 c ∧ c.p.ram 0x711 = 0) [0xAF16, 0xAF19] 0xAF19
      (Stage Inv (gfxApply r) 0xAF19 0xF9) := by
  have hK' : Gfx.GfxKeeps (fun x => (Inv x ∧ x 0x711 = 0) ∧ Pl x) := fun x y hx hy =>
    ⟨⟨hK x y hx.1.1 hy, by rw [hy 0x711 (by decide) (by decide), gfxApply_keep _ (by decide)]; exact hx.1.2⟩,
      hPl x y (by rw [hy 0x770 (by decide) (by decide), gfxApply_keep _ (by decide)])
        (by rw [hy 0x772 (by decide) (by decide), gfxApply_keep _ (by decide)]) hx.2⟩
  exact run_post (run_pre (Gfx.done_gfx hK' (fun x hx => ⟨h6 x hx.1.1 hx.2, hx.1.2⟩) r)
    fun _ h => stage_pl hPl hp ⟨h.1.here, h.1.agree, ⟨h.1.inv, h.2⟩, h.1.frm⟩)
    fun _ h => ⟨h.here, h.agree, h.inv.1.1, h.frm⟩

/-! ## `bgc` with its entry fact used at the entry only (`Bgc.bgc_stage`, `Bgc.bgcPost_ok` with the hypothesis
on the entry RAM, which agrees with the model RAM on `$770`/`$772`) -/

namespace Bgc
open Smb.Abs Smb.Mach Smb.Slice Smb.Sim.Leaf Smb.Hardware

theorem bgc_stage_at {Inv : Ram → Prop} {r r' : Ram} (hI : ∀ x, AgreeM x r → Inv x → BgcInv x)
    (hpost : BgcPost Inv r r') : StSegC Inv r 0xB15A 0xF7 r' 0xB15D 0xF7 := by
  have hc := hc_dom
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  have h₁ : SegE (Stage Inv r 0xB15A 0xF7) (fun a => !(T1.at a).isEmpty) cfgT1.exitFn (TabAt T1 cfgT1.protFn) :=
    fun δ _ t hp => seg1 δ t ⟨hp.here, hI _ hp.agree hp.inv⟩
  refine runC_detour (c := 0xBCED) (d := 0xDCE7) h₁ (fun a ha => ?_) (by rw [exitT1]; rfl) (by rw [exitT1]; rfl)
    (by decide) (fun _ y _ hq _ => endOk_of_tab hq) headCollSafe_proved (fun _ y _ hq hpc hcl => ?_)
    (by simpa [Spec.Dom] using hc.2) seg2 (fun _ _ _ hq => hq) hpost (fun a ha => ?_)
  · rw [exitT1] at ha
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h
    · exact Or.inr h
    · exact Or.inl h
  · obtain ⟨hat, hx⟩ := at_bced hq hpc
    have h300 : y.p.ram 0x300 ≤ 0x34 := by
      simp only [cleanRam, Bool.and_eq_true, decide_eq_true_eq] at hcl; exact hcl.1
    refine ⟨hat, ?_, ?_, ?_, ?_, hp_of hx h300⟩
    · simpa [VS.mem] using memOf (c := (0x1F4, .set [0xE6])) hx
    · simpa [VS.mem] using memOf (c := (0x1F5, .set [0xDC])) hx
    · simpa [VS.mem] using memOf (c := (0x1F6, .set [0x5C])) hx
    · simpa [VS.mem] using memOf (c := (0x1F7, .set [0xB1])) hx
  · simp only [Bool.or_eq_true, beq_iff_eq] at ha
    rcases ha with (((h | h) | h) | h) | h
    · exact dV_of_ok (ok_of_dom decT1.2.2.2.2.1 h)
    · subst h; decide
    · exact dV_of_ok (List.all_eq_true.mp hc.1 a (by simpa [Spec.Dom] using h))
    · subst h; decide
    · exact dV_of_ok (ok_of_dom decT2.2.2.2.2.1 h)

theorem bgcPost_ok_at {Inv : Ram → Prop} {r : Ram} (h754 : ∀ x, AgreeM x r → Inv x → x 0x754 ≤ 1)
    (hK : BgcKeeps Inv) (hok : bgcOk r = true) : BgcPost Inv r (bgcApply r) := by
  intro δ _ t hst k hk hkk hend
  have hm := h754 _ hst.agree hst.inv
  have hA : AgM t.p.ram r := hst.agree
  have hokm : bgcOk t.p.ram = true := by rw [bgcOk_agree hA hm]; exact hok
  have hI : (t.p.regs.p &&& 4 == 0) = false := beq_eq_false_iff_ne.mpr hst.here.i
  obtain ⟨a', x', y', p', c', R, he, hI', hR⟩ :=
    bgc_plain t.p hst.here.code hst.here.pc hst.here.sp hI hokm hm
  have hp' := post_of_call t he rfl hst.here.bad hk hkk
  have hram : (Plan.Mach.run k t).core.p.ram = R := by
    show (Plan.Mach.run k t).p.ram = R; rw [hp']
  refine ⟨⟨?_, hend.2.1, hend.1, ?_, hend.2.2, ?_⟩, ?_, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp']
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp']; exact beq_eq_false_iff_ne.mp hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp']
  · intro i hi
    rw [hram, hR i (mcell_out hi)]
    exact bgcApply_agree hA hm i hi
  · rw [hram]; exact hK _ _ hst.inv hokm hR
  · intro e he'
    have ef : frameS 0xF7 = [(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] := by decide
    have hv := hst.frm e he'
    rw [ef] at he'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
    rw [hram]
    rcases he' with rfl | rfl | rfl | rfl <;>
    · rw [hR _ (by decide), bgcApply_keep _ (by decide)]; exact hv

end Bgc

/-! ## Today's rows that the wide rows reuse (from `hyps_of_open`) -/

section
variable {Pl Inv E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0} {timerKeep : Prop}
  (A : FactsW Pl Inv E₀ E₁ E₂ lim1 lim2 timerKeep)
  (O : Segs Inv E₀ E₁ G)
include A O

theorem bgc_det (hPl : PlCells Pl) : ∀ r, Pl r → StSegC Inv r 0xB15A 0xF7 (G.full.bgc r) 0xB15D 0xF7 := fun r hp => by
  have pB : ∀ x, AgreeM x r → Inv x → Bgc.BgcInv x := fun x ha hx =>
    A.pBgc x hx (hPl r x (ha 0x770 (by decide)).symm (ha 0x772 (by decide)).symm hp)

  cases h : bgcOk r
  · simp only [Fns0.full, Smb.Exec.Play.bgcOk_eq, Smb.Exec.Play.bgcApply_eq, h, Bool.false_eq_true, ↓reduceIte]; exact Bgc.bgc_stage_at pB (O.bgcPost r h)
  · simp only [Fns0.full, Smb.Exec.Play.bgcOk_eq, Smb.Exec.Play.bgcApply_eq, h, ↓reduceIte]
    exact Bgc.bgc_stage_at pB (Bgc.bgcPost_ok_at (fun x ha hx => Bgc.bgcInv_754 (pB x ha hx)) A.kBgc h)

theorem flag_det (hPl : PlCells Pl) : ∀ r, Pl r → StSegC Inv r 0xAF32 0xF9 (G.full.flag r) 0xAF35 0xF9 :=
    fun r hp => by
  have fK : ∀ x : Ram, Smb.Model.Play.flagApply x 0x770 = x 0x770 ∧ Smb.Model.Play.flagApply x 0x772 = x 0x772 :=
    fun x => by rw [← Smb.Exec.Play.flagApply_eq]; exact keepsMT_flag x
  have kF : Flag.FlagKeeps (fun x => Inv x ∧ Pl x) := fun x y hx h1 h2 hy =>
    ⟨A.kFlag x y hx.1 h1 h2 hy, hPl x y (by rw [hy 0x770 (by decide) (by decide), (fK x).1])
      (by rw [hy 0x772 (by decide) (by decide), (fK x).2]) hx.2⟩
  have kS : Flag.FlagScoreKeeps (fun x => Inv x ∧ Pl x) lim1 lim2 := fun x z y hx h1 h2 h3 hc hz h7 h8 hE h08 hy =>
    ⟨A.kScore x z y hx.1 h1 h2 h3 hc hz h7 h8 hE h08 hy,
      hPl x y (by rw [hy 0x770 (by decide) (by decide), hz 0x770 (by decide) (by decide) (by decide)])
        (by rw [hy 0x772 (by decide) (by decide), hz 0x772 (by decide) (by decide) (by decide)]) hx.2⟩

  by_cases h : flagHere r = true
  · by_cases hs : (flagSliding r && flagDone r) = true
    · by_cases ho : flagOk r = true
      · simp only [Fns0.full, Smb.Exec.Play.flagHere_eq, Smb.Exec.Play.flagSliding_eq, Smb.Exec.Play.flagDone_eq, Smb.Exec.Play.flagOk_eq, Smb.Exec.Play.flagApply_eq, h, hs, ho, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact stSegC_pl hPl hp (Flag.flag_score_stage lim1 lim2 A.bCR.1 A.bCR.2.1 (by have := A.bCR.2.2; omega)
          (fun x hx => A.pCR x hx.1 hx.2) (fun x hx => A.p6EA x hx.1 hx.2) kS h hs ho)
      · have ho' : flagOk r = false := by simpa using ho
        simp only [Fns0.full, Smb.Exec.Play.flagHere_eq, Smb.Exec.Play.flagSliding_eq, Smb.Exec.Play.flagDone_eq, Smb.Exec.Play.flagOk_eq, Smb.Exec.Play.flagApply_eq, h, hs, ho', Bool.not_false, Bool.and_true, ↓reduceIte]
        exact O.flagPost r h hs ho'
    · have hs' : (flagSliding r && flagDone r) = false := by simpa using hs
      simp only [Fns0.full, Smb.Exec.Play.flagHere_eq, Smb.Exec.Play.flagSliding_eq, Smb.Exec.Play.flagDone_eq, Smb.Exec.Play.flagOk_eq, Smb.Exec.Play.flagApply_eq, h, hs', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact Run.toC (stSeg_pl hPl hp (Flag.flag_stage kF (fun x hx => A.p6EA x hx.1 hx.2) h hs'))
  · have h' : r 0x1B ≠ 0x30 := by simpa [flagHere] using h
    simp only [Fns0.full, Smb.Exec.Play.flagHere_eq, Smb.Exec.Play.flagSliding_eq, Smb.Exec.Play.flagDone_eq, Smb.Exec.Play.flagOk_eq, Smb.Exec.Play.flagApply_eq, h]
    exact Run.toC (Flag.done_flagpole' A.kFlagpole r h')

theorem engEnd_det : ∀ r, StSeg Inv r 0xAF67 0xF9 (G.full.engEnd r) 0xAF92 0xF9 := fun r => by

  cases h : engIdle r
  · simp only [Fns0.full, h, Bool.false_eq_true, ↓reduceIte]; exact O.engEnd r h
  · simp only [Fns0.full, h, ↓reduceIte]; exact done_engIdle A.kEngIdle r h

end

/-- **The deterministic rows** for `Fns0W.full G`. -/
theorem hypsWD_with_timer {E : Type} {Pl Inv E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0W E}
    (hPl : PlCells Pl) (hIP : ∀ r, inPlay r = true → Pl r)
    {timerKeep : Prop} {postTimers : Ram → Ram → Prop}
    (A : FactsW Pl Inv E₀ E₁ E₂ lim1 lim2 timerKeep)
    (tm : ∀ r, StSeg2 Inv (postTimers r) r 0x80F0 0xFC (timersApply r) 0x8138 0xFC) (O : Segs Inv E₀ E₁ G.o.d)
    (hStarW : ∀ r, starNarrow r = false → StSeg Inv r 0xAF3B 0xF9 (G.starW r) 0xAF67 0xF9)
    (hGfxRest : ∀ r, Run (fun c => Stage Inv r 0xAF16 0xF9 c ∧ ¬ c.p.ram 0x711 = 0) [0xAF16, 0xAF19] 0xAF19
      (Stage Inv (gfxApply r) 0xAF19 0xF9))
    (hMiscRest : ∀ r, Run (fun c => Stage Inv r 0xAF29 0xF9 c ∧ ¬ miscNarrow c.p.ram = true) [0xAF29, 0xAF2C]
      0xAF2C (Stage Inv r 0xAF2C 0xF9)) :
    HypsWD Pl Inv E₀ E₁ E₂ (Fns0W.full G).d postTimers where
  sh1 := done_sh1 A.pSh1 A.kSh1
  initScroll := done_initScroll A.pInitScroll A.kInitScroll
  sh2 := fun r => run_split (fun x h => A.sel0 x h.2) (done_sh2a A.pSh2a A.kSh2a r) (done_sh2b A.pSh2b A.kSh2b r)
  updateScreen := Reader.stage_updateScreen lim1 lim2 A.pUS A.kUS
  sh3 := fun r => run_split (fun x h => A.sel2 x h.2) (done_sh3a A.pSh3a A.kSh3a r) (done_sh3b A.pSh3b A.kSh3b r)
  sound := done_sound A.pSound A.kSound
  joy := done_joy A.kJoy
  pause := done_pause A.kPause
  topScore := done_topScore A.pTopScore A.kTopScore
  timers := tm
  pausedSkip := done_pausedSkip A.pSpr1 A.kSpr1 A.pSprT1 A.kSprT1
  sprites := done_sprites A.pSpr1 A.kSpr1 A.pSprT0 A.kSprT0
  core := fun r hi => stSeg_pl hPl (hIP r hi) (done_core (fun x hx => A.i753 x hx.1 hx.2)
    (fun x y hx hy => ⟨A.kCore x y hx.1 hy,
      hPl x y (by rw [hy 0x770 (by simp [Junk]), (keepsMT_core x).1])
        (by rw [hy 0x772 (by simp [Junk]), (keepsMT_core x).2]) hx.2⟩) r hi)
  disp8 := done_disp8 A.kId
  ctrlIn := done_ctrlIn A.kCtrlIn
  msPre := fun r => by
    by_cases h : r 0x1D = 3
    · simp only [Fns0W.full, Fns0.full, h, if_true]; exact O.msPreClimb r h
    · simp only [Fns0W.full, Fns0.full, h, if_false]; exact done_msPre A.kMsPre r h
  noMove := O.noMove
  disp0 := done_disp0 A.kDisp
  disp1 := done_disp1 A.kDisp
  disp2 := done_disp2 A.kDisp
  climb := O.climb
  ground := done_ground A.kGround
  groundRet := done_groundRet A.kId
  jumpSwim := fun r => by
    by_cases h : r 0x70E = 0 ∧ r 0x9F + 0x40 < 0x80 ∧ r 0x704 = 0
    · simp only [Fns0W.full, Fns0.full, h, and_self, if_true]; exact done_jumpSwim A.kJumpSwim r h
    · simp only [Fns0W.full, Fns0.full, if_neg h]; exact O.jumpSwimRest r h
  falling := fun r => by
    by_cases h : r 0x70E = 0 ∧ r 0x9F + 0x40 < 0x80
    · simp only [Fns0W.full, Fns0.full, h, and_self, if_true]; exact done_falling A.kFalling r h
    · simp only [Fns0W.full, Fns0.full, if_neg h]; exact O.fallingRest r h
  ctrl2 := done_ctrl2 A.kCtrl2
  scroll := done_scroll A.kScroll
  offs := done_offs A.pOffs1 A.kOffs1
  rel := done_rel A.kRel
  bbox := done_bbox A.pBbox A.kBbox
  hole := fun r => by
    by_cases h : holeNear r = true
    · simp only [Fns0W.full, Fns0.full, h, if_true]; exact done_holeNear A.kHole r h
    · have h' : holeNear r = false := by simpa using h
      simp only [Fns0W.full, Fns0.full, h', if_false, Bool.false_eq_true]; exact O.holeFar r h'
  engSkip := done_engSkip A.kEngSkip
  engPre := done_engPre A.kEngPre
  offs2 := done_offs2 A.pOffs2 A.kOffs2
  rel2 := done_rel2 A.kRel
  cannons := fun r hp => run_pl hPl hp (stage_of_spec2 spec_cannons check_cannons facts_cannons.1
    facts_cannons.2.1 facts_cannons.2.2.1 facts_cannons.2.2.2 A.pCannons (fun x y hx => A.kCannons x y hx.1) r)
  whirl := fun r hp => run_pl hPl hp (stage_of_spec2 spec_whirl check_whirl facts_whirl.1
    facts_whirl.2.1 facts_whirl.2.2.1 facts_whirl.2.2.2 A.pWhirl (fun x y hx => A.kWhirl x y hx.1) r)
  gameTimer := fun r hp => by
    by_cases h : gtIdle r
    · simp only [Fns0W.full, Fns0.full, h, if_true]; exact Run.toC (done_gtIdle A.kGtIdle r h)
    · by_cases hz : clockZero r
      · simp only [Fns0W.full, Fns0.full, h, hz, if_false, if_true]; exact O.gameTimerTick r h hz
      · simp only [Fns0W.full, Fns0.full, h, hz, if_false]
        simp only [gtIdle, not_or] at h
        obtain ⟨g0, g1, g2, g3, g4⟩ := h
        exact stSegC_pl hPl hp (Reader.stSegC_gameTimer lim1 lim2 A.bCR.1 A.bCR.2.1 (by have := A.bCR.2.2; omega)
          (fun x hx => A.pGT x hx.1 hx.2)
          (fun x y hx hc hy h1 h2 h3 => ⟨A.kGT x y hx.1 hc hy h1 h2 h3,
            hPl x y (hy 0x770 (by decide) (by decide)).symm (hy 0x772 (by decide) (by decide)).symm hx.2⟩) r g0
          (by simpa using g1) g2 (by simpa using g3) (by simpa using g4) hz)
  colorRot := fun r hp => stSegC_pl hPl hp (Reader.stSegC_colorRot lim1 lim2 A.bCR.1 A.bCR.2.1 A.bCR.2.2
    (fun x hx => A.pCR x hx.1 hx.2)
    (fun x y hx hc hy => ⟨A.kCR x y hx.1 hc hy,
      hPl x y (hy 0x770 (by decide) (by decide)).symm (hy 0x772 (by decide) (by decide)).symm hx.2⟩) r)
  ret := done_ret A.kId
  gfx := fun r hp => run_cases (gfx_m hPl A.kGfx A.p6E4 r hp) (hGfxRest r)
  misc := fun r => run_cases (misc_m A.pMiscN A.kMisc r) (hMiscRest r)
  star := fun r => by
    by_cases h : starNarrow r = true
    · simp only [Fns0W.full, h, if_true]; exact star_n A.pStarPalN A.kStarPal r h
    · have h' : starNarrow r = false := by simpa using h
      simp only [Fns0W.full, h', Bool.false_eq_true, if_false]; exact hStarW r h'

theorem hypsWD_of_open {E : Type} {Pl Inv E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0W E}
    (hPl : PlCells Pl) (hIP : ∀ r, inPlay r = true → Pl r)
    (A : FactsW Pl Inv E₀ E₁ E₂ lim1 lim2) (O : Segs Inv E₀ E₁ G.o.d)
    (hStarW : ∀ r, starNarrow r = false → StSeg Inv r 0xAF3B 0xF9 (G.starW r) 0xAF67 0xF9)
    (hGfxRest : ∀ r, Run (fun c => Stage Inv r 0xAF16 0xF9 c ∧ ¬ c.p.ram 0x711 = 0) [0xAF16, 0xAF19] 0xAF19
      (Stage Inv (gfxApply r) 0xAF19 0xF9))
    (hMiscRest : ∀ r, Run (fun c => Stage Inv r 0xAF29 0xF9 c ∧ ¬ miscNarrow c.p.ram = true) [0xAF29, 0xAF2C]
      0xAF2C (Stage Inv r 0xAF2C 0xF9)) :
    HypsWD Pl Inv E₀ E₁ E₂ (Fns0W.full G).d :=
  hypsWD_with_timer hPl hIP A (done_timers A.kTimers) O hStarW hGfxRest hMiscRest

/-- **The wide rows** from the facts, the links and the open rows. -/
theorem hypsW_with_timer {E : Type} {Pl : Ram → Prop} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat}
    {G : Fns0W E} (hPl : PlCells Pl) (hIP : ∀ r, inPlay r = true → Pl r)
    {timerKeep : E → Prop} {tick : E → Ram → E}
    (A : ∀ e, FactsW Pl (Inv e) E₀ E₁ E₂ lim1 lim2 (timerKeep e))
    (tm : ∀ e r, StSeg2 (Inv e) (Inv (tick e r)) r 0x80F0 0xFC (timersApply r) 0x8138 0xFC)
    (L : LinksW Inv G) (O : SegsW Inv E₀ E₁ G) :
    HypsW Pl Inv E₀ E₁ E₂ (Fns0W.full G) tick where
  det e := hypsWD_with_timer hPl hIP (A e) (tm e) (O.o.det e) (O.starW e) (O.gfxRest e) (O.miscRest e)
  other := O.o.other
  i0E := O.o.i0E
  rout := O.o.rout
  bgc e r hp := by
    classical
    show RunC (Stage (Inv e) r 0xB15A 0xF7) [0xB15A, 0xB15D] 0xB15D
      (Stage (Inv (G.ctrlE e r)) (G.o.d.full.bgc r) 0xB15D 0xF7)
    by_cases h : G.ctrlE e r = e
    · rw [h]; exact bgc_det (A e) (O.o.det e) hPl r hp
    · exact O.bgcE e r h
  fireball e r hp := by
    by_cases hn : fireNarrow r = true
    · simp only [Fns0W.full, hn, if_true]; exact StSeg.toOr (fire_np hPl (A e).pFireballN (A e).kFireball r hn hp)
    · have hn' : fireNarrow r = false := by simpa using hn
      simp only [Fns0W.full, hn', Bool.false_eq_true, if_false]; exact O.fireballW e r hn'
  enemies e r := by
    have h := run_rows (enemies_proved (O.o.kLoop e) (O.o.load e r)) (O.o.enemiesRest e r)
    simpa only [StSegOr, Fns0W.full, List.append_assoc] using h
  blockMT e r := by
    by_cases ht : G.blockMTT e = true
    · simp only [Fns0W.full, ht, if_true]
      exact StSeg.toOr (run_cases (C := fun c => PlayM c.p.ram)
        (run_pre (blockMT_m (A e).pBlockMTN (A e).kBlockMT r)
          fun _ h => ⟨h.1, L.blockMT e _ h.1.inv h.2.1 h.2.2 ht⟩) (O.blockMTOff e r ht))
    · have ht' : G.blockMTT e = false := by simpa using ht
      simp only [Fns0W.full, ht', Bool.false_eq_true, if_false]; exact O.blockMTW e r ht'
  blockObj e r := by
    by_cases ht : G.blockObjT e = true
    · simp only [Fns0W.full, ht, if_true]
      -- three ways on the machine: in play and narrow (the leaf), in play and not narrow (the chunk row, with
      -- `noBounce` from the link), not in play (`blockObjOff`)
      refine StSeg.toOr (run_cases (C := fun c => PlayM c.p.ram) ?_ (O.blockObjOff e r ht))
      exact run_cases (C := fun c => blockObjNarrow c.p.ram = true)
        (run_pre (blockObj_m (A e).pBlockObjsN (A e).kBlockObjs r) fun _ h => ⟨h.1.1, h.2⟩)
        (run_pre (O.blockObjChunk e r ht)
          fun _ h => ⟨h.1.1, h.1.2, L.blockObj e _ h.1.1.inv h.1.2.1 h.1.2.2 ht, h.2⟩)
    · have ht' : G.blockObjT e = false := by simpa using ht
      simp only [Fns0W.full, ht', Bool.false_eq_true, if_false]; exact O.blockObjW e r ht'
  flag e r hp := by
    show StSegOrC Inv e r 0xAF32 0xF9 [(G.o.d.full.flag r, e)] 0xAF35 0xF9
    exact (flag_det (A e) (O.o.det e) hPl r hp).post fun _ hc => ⟨_, List.mem_singleton.mpr rfl, hc⟩
  engEnd e r := by
    classical
    show Run (Stage (Inv e) r 0xAF67 0xF9) [0xAF67, 0xAF92] 0xAF92
      (Stage (Inv (G.engEndE e r)) (G.o.d.full.engEnd r) 0xAF92 0xF9)
    by_cases h : G.engEndE e r = e
    · rw [h]; exact engEnd_det (A e) (O.o.det e) r
    · exact O.engEndE e r h

theorem hypsW_of_open {E : Type} {Pl : Ram → Prop} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat}
    {G : Fns0W E} (hPl : PlCells Pl) (hIP : ∀ r, inPlay r = true → Pl r)
    (A : ∀ e, FactsW Pl (Inv e) E₀ E₁ E₂ lim1 lim2) (L : LinksW Inv G) (O : SegsW Inv E₀ E₁ G) :
    HypsW Pl Inv E₀ E₁ E₂ (Fns0W.full G) :=
  hypsW_with_timer hPl hIP A (fun e => done_timers (A e).kTimers) L O

/-! ## The open parts keep the mode and the task -/

/-- An outcome list that keeps `$770` and `$772`. -/
def KeepsMTO {E : Type} (f : E → Ram → List (Ram × E)) : Prop :=
  ∀ e r, ∀ o ∈ f e r, o.1 0x770 = r 0x770 ∧ o.1 0x772 = r 0x772

/-- **The open parts of the model keep play**. Outcome lists (`rout`, `enemies`,
`load`, `fireballW`, `blockMTW`, `blockObjW`); the open rows' functions of `Fns0` (`msPre`, `noMove`,
`climb`, `jumpSwim`, `falling`, `bgc`, `hole`, `flag`, `gameTimer`). -/
structure PlayKeepsG {E : Type} (G : Fns0W E) : Prop where
  /-- A routine other than `PlayerCtrlRoutine` that leaves the task at 3 or more leaves the game in play.
  On the ROM every store of a mode other than 1, and every task store, in `GameRoutines` writes task 0:
  `PlayerLoseLife` (game over: mode 3, task 0; or `StillInGame` → `TransposePlayers` → `ContinueGame`: task 0,
  mode 1, the two-player swap included), `ChgAreaMode` (pipes, vines, `PlayerEndLevel`: task 0). -/
  rout : ∀ n e r, inPlay r = true → ∀ o ∈ G.o.rout n e r, 3 ≤ o.1 0x772 → inPlay o.1 = true
  /-- `PlayerBGCollision`'s open paths: in play, or task 0 (`HandleAxeMetatile`: mode 2, task 0). -/
  bgc : ∀ r, inPlay r = true → inPlay (G.o.d.bgc r) = true ∨ G.o.d.bgc r 0x772 = 0
  msPre : KeepsMT G.o.d.msPre
  noMove : KeepsMT G.o.d.noMove
  climb : KeepsMT G.o.d.climb
  jumpSwim : KeepsMT G.o.d.jumpSwim
  falling : KeepsMT G.o.d.falling
  hole : KeepsMT G.o.d.hole
  flag : KeepsMT G.o.d.flag
  gameTimer : KeepsMT G.o.d.gameTimer
  enemies : KeepsMTO G.o.enemies
  load : KeepsMTO G.o.load
  fireballW : KeepsMTO G.fireballW
  blockMTW : KeepsMTO G.blockMTW
  blockObjW : KeepsMTO G.blockObjW

/-- For `Fns0W.ofO G` the three wide lists are `[(r, e)]`, so `PlayKeepsG (Fns0W.ofO G)` is `G`'s own `rout`,
`enemies`, `load` and the open `Fns0` functions: the rest is this lemma. -/
theorem keepsMTO_id {E : Type} : KeepsMTO (fun (e : E) (r : Ram) => [(r, e)]) := fun e r o ho => by
  simp only [List.mem_singleton] at ho; subst ho; exact ⟨rfl, rfl⟩

theorem inPlay_of_eq {x y : Ram} (h0 : y 0x770 = x 0x770) (h2 : y 0x772 = x 0x772) (h : inPlay x = true) :
    inPlay y = true :=
  plCells_inPlay x y h0.symm h2.symm h

theorem keepsMT_movePart (F : Fns) (hn : KeepsMT F.noMove) (hj : KeepsMT F.jumpSwim) (hf : KeepsMT F.falling)
    (hc : KeepsMT F.climb) : KeepsMT (movePart F) := fun r => by
  have s0 := keepsMT_set789 r
  by_cases h0 : r 0x70B = 0
  · by_cases h1 : r 0x1D = 0
    · simp only [movePart, h0, h1, ne_eq, not_true_eq_false, ↓reduceIte]
      exact ⟨(keepsMT_onGround _).1.trans s0.1, (keepsMT_onGround _).2.trans s0.2⟩
    by_cases h2 : r 0x1D = 1
    · simp only [movePart, h0, h1, h2, ne_eq, not_true_eq_false, ↓reduceIte]
      exact ⟨(hj _).1.trans s0.1, (hj _).2.trans s0.2⟩
    by_cases h3 : r 0x1D = 2
    · simp only [movePart, h0, h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte]
      exact ⟨(hf _).1.trans s0.1, (hf _).2.trans s0.2⟩
    · simp only [movePart, h0, h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte]; exact hc r
  · simp only [movePart, h0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hn r

theorem keepsMT_ctrlPreW (F : Fns) (h1 : KeepsMT F.ctrlIn) (h2 : KeepsMT F.msPre) (hm : KeepsMT (movePart F))
    (h3 : KeepsMT F.ctrl2) (h4 : KeepsMT F.scroll) (h5 : KeepsMT F.offs) (h6 : KeepsMT F.rel) :
    KeepsMT (ctrlPreW F) := fun r => by
  unfold ctrlPreW
  exact ⟨by rw [(h6 _).1, (h5 _).1, (h4 _).1, (h3 _).1, (hm _).1, (h2 _).1, (h1 _).1],
    by rw [(h6 _).2, (h5 _).2, (h4 _).2, (h3 _).2, (hm _).2, (h2 _).2, (h1 _).2]⟩

/-- **`PlayKeepsW` at `inPlay`** for the full wide model, from `PlayKeepsG` and the proved functions' keeps
(`Sim/PlayKeep.lean`). -/
theorem playKeepsW_full {E : Type} {G : Fns0W E} (PG : PlayKeepsG G) :
    PlayKeepsW (Fns0W.full G) (fun r => inPlay r = true) := by
  have kMs : KeepsMT (Fns0W.full G).d.msPre := fun r => by
    by_cases h : r 0x1D = 3
    · simp only [Fns0W.full, Fns0.full, h, ↓reduceIte]; exact PG.msPre r
    · simp only [Fns0W.full, Fns0.full, h, ↓reduceIte]; exact keepsMT_msPre r
  have kJ : KeepsMT (Fns0W.full G).d.jumpSwim := fun r => by
    by_cases h : r 0x70E = 0 ∧ r 0x9F + 0x40 < 0x80 ∧ r 0x704 = 0
    · simp only [Fns0W.full, Fns0.full, h, and_self, ↓reduceIte]; exact keepsMT_jumpSwim r
    · simp only [Fns0W.full, Fns0.full, if_neg h]; exact PG.jumpSwim r
  have kF : KeepsMT (Fns0W.full G).d.falling := fun r => by
    by_cases h : r 0x70E = 0 ∧ r 0x9F + 0x40 < 0x80
    · simp only [Fns0W.full, Fns0.full, h, and_self, ↓reduceIte]; exact keepsMT_falling r
    · simp only [Fns0W.full, Fns0.full, if_neg h]; exact PG.falling r
  have kM : KeepsMT (movePart (Fns0W.full G).d) := keepsMT_movePart _ PG.noMove kJ kF PG.climb
  have kPre : KeepsMT (ctrlPreW (Fns0W.full G).d) :=
    keepsMT_ctrlPreW _ keepsMT_ctrlIn kMs kM keepsMT_ctrl2 keepsMT_scroll keepsMT_id keepsMT_rel
  have kBgc : ∀ p, inPlay p = true →
      inPlay ((Fns0W.full G).d.bgc p) = true ∨ (Fns0W.full G).d.bgc p 0x772 = 0 := fun p hp => by
    by_cases h : Smb.Exec.Play.bgcOk p = true
    · left; simp only [Fns0W.full, Fns0.full, h, ↓reduceIte]
      exact inPlay_of_eq (keepsMT_bgc p).1 (keepsMT_bgc p).2 hp
    · have h' : Smb.Exec.Play.bgcOk p = false := by simpa using h
      simp only [Fns0W.full, Fns0.full, h', Bool.false_eq_true, ↓reduceIte]; exact PG.bgc p hp
  have kHole : KeepsMT (Fns0W.full G).d.hole := fun r => by
    by_cases h : holeNear r = true
    · simp only [Fns0W.full, Fns0.full, h, ↓reduceIte]; exact keepsMT_hole r
    · have h' : holeNear r = false := by simpa using h
      simp only [Fns0W.full, Fns0.full, h', Bool.false_eq_true, ↓reduceIte]; exact PG.hole r
  have kFlag : KeepsMT (Fns0W.full G).d.flag := fun r => by
    by_cases h : Smb.Exec.Play.flagHere r = true
    · by_cases ho : (Smb.Exec.Play.flagSliding r && Smb.Exec.Play.flagDone r && !Smb.Exec.Play.flagOk r) = true
      · simp only [Fns0W.full, Fns0.full, h, ho, ↓reduceIte]; exact PG.flag r
      · have ho' : (Smb.Exec.Play.flagSliding r && Smb.Exec.Play.flagDone r && !Smb.Exec.Play.flagOk r) = false := by
          simpa using ho
        simp only [Fns0W.full, Fns0.full, h, ho', Bool.false_eq_true, ↓reduceIte]; exact keepsMT_flag r
    · have h' : Smb.Exec.Play.flagHere r = false := by simpa using h
      simp only [Fns0W.full, Fns0.full, h', Bool.false_eq_true, ↓reduceIte, and_self]
  have kGT : KeepsMT (Fns0W.full G).d.gameTimer := fun r => by
    by_cases h : gtIdle r
    · simp only [Fns0W.full, Fns0.full, h, ↓reduceIte, and_self]
    · by_cases hz : clockZero r
      · simp only [Fns0W.full, Fns0.full, h, hz, ↓reduceIte]; exact PG.gameTimer r
      · simp only [Fns0W.full, Fns0.full, h, hz, ↓reduceIte]; exact keepsMT_gameTimer r
  refine ⟨fun r hi => ?_, fun e r hi o ho h3 => ?_, fun e r hp o ho => ?_, fun e r hp o ho => ?_,
    fun r hp => ?_, fun r hp => ?_, fun e r hp o ho => ?_, fun e r hp o ho => ?_, fun e r hp o ho => ?_,
    fun r hp => ?_⟩
  · exact inPlay_of_eq ((kPre _).1.trans (keepsMT_core r).1) ((kPre _).2.trans (keepsMT_core r).2) hi
  · have hc : inPlay ((Fns0W.full G).d.core r) = true := inPlay_of_eq (keepsMT_core r).1 (keepsMT_core r).2 hi
    unfold routOutW at ho
    by_cases h8 : (Fns0W.full G).d.core r 0x0E = 8
    · simp only [h8, ↓reduceIte, List.mem_singleton] at ho
      subst ho
      have hp := inPlay_of_eq (kPre _).1 (kPre _).2 hc
      rcases kBgc _ hp with hb | hb
      · exact inPlay_of_eq (kHole _).1 (kHole _).2 hb
      · exfalso
        have h0 := (kHole ((Fns0W.full G).d.bgc (ctrlPreW (Fns0W.full G).d ((Fns0W.full G).d.core r)))).2
        rw [hb] at h0
        simp only [h0] at h3
        exact absurd h3 (by decide)
    · simp only [h8, ↓reduceIte] at ho
      exact PG.rout _ _ _ hc o ho h3
  · by_cases hn : fireNarrow r = true
    · simp only [Fns0W.full, hn, ↓reduceIte, List.mem_singleton] at ho; subst ho; exact hp
    · have hn' : fireNarrow r = false := by simpa using hn
      simp only [Fns0W.full, hn', Bool.false_eq_true, ↓reduceIte] at ho
      exact inPlay_of_eq (PG.fireballW e r o ho).1 (PG.fireballW e r o ho).2 hp
  · simp only [Fns0W.full, List.mem_append] at ho
    rcases ho with (h | h) | h
    · exact inPlay_of_eq (keepsMT_loopOuts e r o h).1 (keepsMT_loopOuts e r o h).2 hp
    · exact inPlay_of_eq (PG.load e r o h).1 (PG.load e r o h).2 hp
    · exact inPlay_of_eq (PG.enemies e r o h).1 (PG.enemies e r o h).2 hp
  · exact inPlay_of_eq (keepsMT_rel r).1 (keepsMT_rel r).2 hp
  · exact inPlay_of_eq (keepsMT_gfx r).1 (keepsMT_gfx r).2 hp
  · by_cases ht : G.blockMTT e = true
    · simp only [Fns0W.full, ht, ↓reduceIte, List.mem_singleton] at ho; subst ho; exact hp
    · have ht' : G.blockMTT e = false := by simpa using ht
      simp only [Fns0W.full, ht', Bool.false_eq_true, ↓reduceIte] at ho
      exact inPlay_of_eq (PG.blockMTW e r o ho).1 (PG.blockMTW e r o ho).2 hp
  · by_cases ht : G.blockObjT e = true
    · simp only [Fns0W.full, ht, ↓reduceIte, List.mem_singleton] at ho; subst ho; exact hp
    · have ht' : G.blockObjT e = false := by simpa using ht
      simp only [Fns0W.full, ht', Bool.false_eq_true, ↓reduceIte] at ho
      exact inPlay_of_eq (PG.blockObjW e r o ho).1 (PG.blockObjW e r o ho).2 hp
  · simp only [Fns0W.full, List.mem_singleton] at ho; subst ho
    exact inPlay_of_eq (kFlag r).1 (kFlag r).2 hp
  · exact inPlay_of_eq (kGT r).1 (kGT r).2 hp

/-- The wide handler run at a site predicate `Pl` (any `Pl` reading `$770`/`$772` only, implied by `inPlay`). -/
theorem handler_runW_at {E : Type} {Pl : Ram → Prop} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop}
    {lim1 lim2 : Nat} {G : Fns0W E} (hPl : PlCells Pl) (hIP : ∀ r, inPlay r = true → Pl r)
    (PK : PlayKeepsW (Fns0W.full G) Pl)
    (A : ∀ e, FactsW Pl (Inv e) E₀ E₁ E₂ lim1 lim2) (L : LinksW Inv G) (O : SegsW Inv E₀ E₁ G) (e : E) (r₀ : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r₀ 0x8082 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStepW (Fns0W.full G) j₁ j₂ e r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) :=
  play_runW (hypsW_of_open hPl hIP A L O) PK e r₀

/-- **The wide handler run** (at `Pl := inPlay`): the nine play facts are assumed only in play, and
`PlayKeepsG` says the model's open parts keep play. -/
theorem handler_runW {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0W E}
    (PG : PlayKeepsG G) (A : ∀ e, FactsW (fun x => inPlay x = true) (Inv e) E₀ E₁ E₂ lim1 lim2)
    (L : LinksW Inv G) (O : SegsW Inv E₀ E₁ G) (e : E) (r₀ : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r₀ 0x8082 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStepW (Fns0W.full G) j₁ j₂ e r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) :=
  handler_runW_at plCells_inPlay (fun _ h => h) (playKeepsW_full PG) A L O e r₀

/-! ## Check: `Facts`/`SegsO` give the wide ones for `Fns0W.ofO` -/

theorem Facts.toW {Pl Inv E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} (A : Facts Inv E₀ E₁ E₂ lim1 lim2) :
    FactsW Pl Inv E₀ E₁ E₂ lim1 lim2 :=
  { kDisp := A.kDisp,
    kGround := A.kGround,
    kScroll := A.kScroll,
    kId := A.kId,
    kCtrlIn := A.kCtrlIn,
    kCtrl2 := A.kCtrl2,
    kHole := A.kHole,
    kRel := A.kRel,
    kMsPre := A.kMsPre,
    kJumpSwim := A.kJumpSwim,
    kFalling := A.kFalling,
    kCore := A.kCore,
    kEngIdle := A.kEngIdle,
    i753 := fun x hx _ => A.i753 x hx,
    kPause := A.kPause,
    kTimers := A.kTimers,
    kGtIdle := A.kGtIdle,
    kJoy := A.kJoy,
    pSound := A.pSound,
    kSound := A.kSound,
    pBgc := fun x hx _ => A.pBgc x hx,
    kBgc := A.kBgc,
    pInitScroll := A.pInitScroll,
    kInitScroll := A.kInitScroll,
    sel0 := A.sel0,
    sel2 := A.sel2,
    pUS := A.pUS,
    kUS := A.kUS,
    pTopScore := A.pTopScore,
    kTopScore := A.kTopScore,
    kFireball := A.kFireball,
    kBlockMT := A.kBlockMT,
    kBlockObjs := fun x y hx => A.kBlockObjs x y hx.1,
    kMisc := A.kMisc,
    pCannons := fun x hx => A.pCannons x hx.1,
    kCannons := A.kCannons,
    pWhirl := fun x hx => A.pWhirl x hx.1,
    kWhirl := A.kWhirl,
    kFlagpole := A.kFlagpole,
    kFlag := A.kFlag,
    kScore := A.kScore,
    p6EA := fun x hx _ => A.p6EA x hx,
    bCR := A.bCR,
    pCR := fun x hx _ => A.pCR x hx,
    pGT := fun x hx _ => A.pGT x hx,
    kGT := A.kGT,
    kCR := A.kCR,
    pBbox := A.pBbox,
    kBbox := A.kBbox,
    kStarPal := A.kStarPal,
    pSh1 := A.pSh1,
    kSh1 := A.kSh1,
    pSh2a := A.pSh2a,
    kSh2a := A.kSh2a,
    pSh2b := A.pSh2b,
    kSh2b := A.kSh2b,
    pSh3a := A.pSh3a,
    kSh3a := A.kSh3a,
    pSh3b := A.pSh3b,
    kSh3b := A.kSh3b,
    pOffs1 := A.pOffs1,
    kOffs1 := A.kOffs1,
    pOffs2 := A.pOffs2,
    kOffs2 := A.kOffs2,
    pSpr1 := A.pSpr1,
    kSpr1 := A.kSpr1,
    pSprT0 := A.pSprT0,
    kSprT0 := A.kSprT0,
    pSprT1 := A.pSprT1,
    kSprT1 := A.kSprT1,
    kEngPre := A.kEngPre,
    kEngSkip := A.kEngSkip,
    kGfx := A.kGfx,
    pFireballN := fun x hx => A.pFireball x hx.1.1, pBlockMTN := fun x hx => A.pBlockMT x hx.1,
    pBlockObjsN := fun x hx => A.pBlockObjs x hx.1, pMiscN := fun x hx => A.pMisc x hx.1,
    pStarPalN := fun x hx => A.pStarPal x hx.1, p6E4 := fun x hx _ => (A.pGfx x hx).1 }

/-- The narrow condition (`$26 = $27 = 0`) gives `noBounce` (low nybbles 0). -/
theorem noBounce_of_narrow {x : Ram} (h : blockObjNarrow x = true) : Smb.Model.Game.noBounce x = true := by
  simp only [blockObjNarrow, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Smb.Model.Game.noBounce, h.1, h.2]; decide

/-- For `Fns0W.ofO` the tests on `E` are `true`, so the links need the machine's narrow conditions from `Inv`:
`hN` (blockMT, blockObj, misc; gfx's `$711` comes from `Facts.pGfx`). -/
theorem LinksW.ofO {E : Type} {Inv : E → Ram → Prop} {G : Fns0O E}
    (hN : ∀ e x, Inv e x → blockMTNarrow x = true ∧ blockObjNarrow x = true ∧ miscNarrow x = true) :
    LinksW Inv (Fns0W.ofO G) :=
  ⟨fun e x hx _ _ _ => (hN e x hx).1, fun e x hx _ _ _ => noBounce_of_narrow (hN e x hx).2.1⟩

theorem SegsW.ofO {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0O E}
    (A : ∀ e, Facts (Inv e) E₀ E₁ E₂ lim1 lim2) (O : SegsO Inv E₀ E₁ G)
    (hN : ∀ e x, Inv e x → blockMTNarrow x = true ∧ blockObjNarrow x = true ∧ miscNarrow x = true) :
    SegsW Inv E₀ E₁ (Fns0W.ofO G) where
  o := O
  fireballW e r _ := StSeg.toOr (done_fireball (A e).pFireball (A e).kFireball r)
  blockMTW e r _ := StSeg.toOr (done_blockMT (A e).pBlockMT (A e).kBlockMT r)
  blockObjW e r _ := StSeg.toOr (done_blockObj (A e).pBlockObjs (A e).kBlockObjs r)
  starW e r _ := done_star (A e).pStarPal (A e).kStarPal r
  gfxRest e r := by
    intro δ _ t hp
    exact absurd ((A e).pGfx _ hp.1.inv).2 hp.2
  miscRest e r := by
    intro δ _ t hp
    exact absurd (hN e _ hp.1.inv).2.2 hp.2
  blockMTOff e r _ := run_pre (done_blockMT (A e).pBlockMT (A e).kBlockMT r) fun _ h => h.1
  blockObjOff e r _ := run_pre (done_blockObj (A e).pBlockObjs (A e).kBlockObjs r) fun _ h => h.1
  blockObjChunk e r _ := by
    intro δ _ t hp
    exact absurd (hN e _ hp.1.inv).2.1 hp.2.2.2
  bgcE e r h := (h rfl).elim
  engEndE e r h := (h rfl).elim

/-- **`handler_run` again, through the wide run**, under the narrow conditions `hN`. -/
theorem handler_run_viaW {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat}
    {G : Fns0O E} (A : ∀ e, Facts (Inv e) E₀ E₁ E₂ lim1 lim2) (O : SegsO Inv E₀ E₁ G)
    (hN : ∀ e x, Inv e x → blockMTNarrow x = true ∧ blockObjNarrow x = true ∧ miscNarrow x = true) (e : E) (r₀ : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r₀ 0x8082 0xFC) (VT ++ VH) 0x8178
      (fun c => ∃ j₁ j₂, ∃ o ∈ playStep G.full j₁ j₂ e r₀, Stage (Inv o.2) o.1 0x8178 0xFB c) := by
  have h := handler_runW_at plCells_true (fun _ _ => trivial) (PlayKeepsW.triv _) (fun e => (A e).toW)
    (LinksW.ofO hN) (SegsW.ofO A O hN) e r₀
  simp only [playStepW_narrow] at h
  exact h

#print axioms handler_runW
#print axioms hypsW_of_open
#print axioms handler_run_viaW

end Smb.Sim
