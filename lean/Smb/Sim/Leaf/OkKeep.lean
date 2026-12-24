import Smb.Sim.Leaf.OkCongr
import Smb.Sim.LeafLift
import Smb.Sim.RomLeaves
import Smb.Sim.Leaf.Handler
import Smb.Sim.Leaf.Sound
import Smb.Sim.Leaf.InitScroll
import Smb.Sim.Leaf.Engine
import Smb.Sim.Leaf.Regions
import Smb.Sim.Leaf.Player

/-!
# The `OkRam` half of the leaf keeps-fields (generated)

A clause whose cells are below `$800` and outside a leaf's footprint `L.F` and stack area is kept by the leaf
(`keep_of_congr`: its `c_NAME_congr` and `LeafKeeps`' frame). `okKeptB`: the 61 RAM clauses with a static congruence
(all of `okRamB` but `titleWalk` and `demoT`); `keepCheck L`: each of their cell lists misses the footprint.
`leafKeeps_okRam`: from `keepCheck L`, `LeafKeeps (OkRam dp) L`, given that the leaf keeps `titleWalk` (`TWKeeps`; the
walk's read set depends on the RAM, no congruence) and `demoT` (`DemoKeeps`; discharged by `demoKeeps_of` when `dp` is
congruent on `cells_demoT` and the footprint misses them).

Per leaf of `Facts` with a passing check: `keep_NAME` (`native_decide`) and `leafKeeps_okRam_NAME`.
Leaves whose footprint meets a clause:
-/
namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Plan

set_option maxRecDepth 8000

/-- Cell `a` is below `$800` and outside `L`'s footprint and stack area. -/
def outL (L : Spec) (a : UInt16) : Bool := decide (a < 0x800) && !L.F a && !stackB L.s (L.depth + 2) a

/-- `LeafKeeps`' frame hypothesis. -/
def LFrame (L : Spec) (x y : Ram) : Prop :=
  ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a

theorem frame_of_outL {L : Spec} {x y : Ram} (hfr : LFrame L x y) {a : UInt16} (h : outL L a = true) : y a = x a := by
  simp only [outL, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact hfr a h.1.1 h.1.2 (fun hs => by rw [← stackB_iff] at hs; simp [h.2] at hs)

theorem keep_of_congr {L : Spec} {cells : List UInt16} {f : Ram → Bool}
    (hc : ∀ r r' : Ram, (∀ a ∈ cells, r a = r' a) → f r = f r') (ho : cells.all (outL L) = true)
    {x y : Ram} (hfr : LFrame L x y) : f y = f x :=
  hc y x (fun a ha => frame_of_outL hfr (List.all_eq_true.mp ho a ha))

/-- The 61 RAM clauses of `okRamB` with a static congruence, in `okRamB`'s order. -/
def okKeptB (r : Ram) : Bool :=
  c_cold r &&
  c_modeTask r &&
  c_mask779 r &&
  c_gameOver r &&
  c_base r &&
  c_active r &&
  c_stream r &&
  c_noAxe r &&
  c_noCannon r &&
  c_slots r &&
  c_goombaSpeed r &&
  c_areaPair r &&
  c_sound r &&
  c_uploadSel r &&
  c_uploadBound r &&
  c_sprite0 r &&
  c_ctrl778 r &&
  c_hang r &&
  c_split722 r &&
  c_scrollFx r &&
  c_setup r &&
  c_frenzy r &&
  c_shuffle r &&
  c_engine r &&
  c_parser r &&
  c_areaPtrs r &&
  c_taskScreen r &&
  c_page r &&
  c_zeros r &&
  c_buffers r &&
  c_player r &&
  c_areaStyle r &&
  c_titleBarrier r &&
  c_uploadMode r &&
  c_speeds r &&
  c_fallRel r &&
  c_areaCursor r &&
  c_hardMode r &&
  c_soundBytes r &&
  c_a5ntHi r &&
  c_a5ntLo r &&
  c_a5col r &&
  c_a5colRel r &&
  c_bufAll r &&
  c_digits r &&
  c_apT r &&
  c_timeUp r &&
  c_demoEng r &&
  c_titleCopyAt r &&
  c_halfway r &&
  c_lives r &&
  c_hidden1up r &&
  c_gameOver0 r &&
  c_fallCap r &&
  c_screenParse r &&
  c_titleIdle r &&
  c_bonusPage r &&
  c_pageMax r &&
  c_metatiles r &&
  c_forces r &&
  c_buf2len r

/-- Every cell list of `okKeptB`'s clauses misses `L`'s footprint and stack area. -/
def keepCheck (L : Spec) : Bool :=
  cells_cold.all (outL L) &&
  cells_modeTask.all (outL L) &&
  cells_mask779.all (outL L) &&
  cells_gameOver.all (outL L) &&
  cells_base.all (outL L) &&
  cells_active.all (outL L) &&
  cells_stream.all (outL L) &&
  cells_noAxe.all (outL L) &&
  cells_noCannon.all (outL L) &&
  cells_slots.all (outL L) &&
  cells_goombaSpeed.all (outL L) &&
  cells_areaPair.all (outL L) &&
  cells_sound.all (outL L) &&
  cells_uploadSel.all (outL L) &&
  cells_uploadBound.all (outL L) &&
  cells_sprite0.all (outL L) &&
  cells_ctrl778.all (outL L) &&
  cells_hang.all (outL L) &&
  cells_split722.all (outL L) &&
  cells_scrollFx.all (outL L) &&
  cells_setup.all (outL L) &&
  cells_frenzy.all (outL L) &&
  cells_shuffle.all (outL L) &&
  cells_engine.all (outL L) &&
  cells_parser.all (outL L) &&
  cells_areaPtrs.all (outL L) &&
  cells_taskScreen.all (outL L) &&
  cells_page.all (outL L) &&
  cells_zeros.all (outL L) &&
  cells_buffers.all (outL L) &&
  cells_player.all (outL L) &&
  cells_areaStyle.all (outL L) &&
  cells_titleBarrier.all (outL L) &&
  cells_uploadMode.all (outL L) &&
  cells_speeds.all (outL L) &&
  cells_fallRel.all (outL L) &&
  cells_areaCursor.all (outL L) &&
  cells_hardMode.all (outL L) &&
  cells_soundBytes.all (outL L) &&
  cells_a5ntHi.all (outL L) &&
  cells_a5ntLo.all (outL L) &&
  cells_a5col.all (outL L) &&
  cells_a5colRel.all (outL L) &&
  cells_bufAll.all (outL L) &&
  cells_digits.all (outL L) &&
  cells_apT.all (outL L) &&
  cells_timeUp.all (outL L) &&
  cells_demoEng.all (outL L) &&
  cells_titleCopyAt.all (outL L) &&
  cells_halfway.all (outL L) &&
  cells_lives.all (outL L) &&
  cells_hidden1up.all (outL L) &&
  cells_gameOver0.all (outL L) &&
  cells_fallCap.all (outL L) &&
  cells_screenParse.all (outL L) &&
  cells_titleIdle.all (outL L) &&
  cells_bonusPage.all (outL L) &&
  cells_pageMax.all (outL L) &&
  cells_metatiles.all (outL L) &&
  cells_forces.all (outL L) &&
  cells_buf2len.all (outL L)

theorem okKept_keep {L : Spec} (h : keepCheck L = true) {x y : Ram} (hfr : LFrame L x y) :
    okKeptB y = okKeptB x := by
  replace h : cells_cold.all (outL L) = true ∧ cells_modeTask.all (outL L) = true ∧ cells_mask779.all (outL L) = true ∧ cells_gameOver.all (outL L) = true ∧ cells_base.all (outL L) = true ∧ cells_active.all (outL L) = true ∧ cells_stream.all (outL L) = true ∧ cells_noAxe.all (outL L) = true ∧ cells_noCannon.all (outL L) = true ∧ cells_slots.all (outL L) = true ∧ cells_goombaSpeed.all (outL L) = true ∧ cells_areaPair.all (outL L) = true ∧ cells_sound.all (outL L) = true ∧ cells_uploadSel.all (outL L) = true ∧ cells_uploadBound.all (outL L) = true ∧ cells_sprite0.all (outL L) = true ∧ cells_ctrl778.all (outL L) = true ∧ cells_hang.all (outL L) = true ∧ cells_split722.all (outL L) = true ∧ cells_scrollFx.all (outL L) = true ∧ cells_setup.all (outL L) = true ∧ cells_frenzy.all (outL L) = true ∧ cells_shuffle.all (outL L) = true ∧ cells_engine.all (outL L) = true ∧ cells_parser.all (outL L) = true ∧ cells_areaPtrs.all (outL L) = true ∧ cells_taskScreen.all (outL L) = true ∧ cells_page.all (outL L) = true ∧ cells_zeros.all (outL L) = true ∧ cells_buffers.all (outL L) = true ∧ cells_player.all (outL L) = true ∧ cells_areaStyle.all (outL L) = true ∧ cells_titleBarrier.all (outL L) = true ∧ cells_uploadMode.all (outL L) = true ∧ cells_speeds.all (outL L) = true ∧ cells_fallRel.all (outL L) = true ∧ cells_areaCursor.all (outL L) = true ∧ cells_hardMode.all (outL L) = true ∧ cells_soundBytes.all (outL L) = true ∧ cells_a5ntHi.all (outL L) = true ∧ cells_a5ntLo.all (outL L) = true ∧ cells_a5col.all (outL L) = true ∧ cells_a5colRel.all (outL L) = true ∧ cells_bufAll.all (outL L) = true ∧ cells_digits.all (outL L) = true ∧ cells_apT.all (outL L) = true ∧ cells_timeUp.all (outL L) = true ∧ cells_demoEng.all (outL L) = true ∧ cells_titleCopyAt.all (outL L) = true ∧ cells_halfway.all (outL L) = true ∧ cells_lives.all (outL L) = true ∧ cells_hidden1up.all (outL L) = true ∧ cells_gameOver0.all (outL L) = true ∧ cells_fallCap.all (outL L) = true ∧ cells_screenParse.all (outL L) = true ∧ cells_titleIdle.all (outL L) = true ∧ cells_bonusPage.all (outL L) = true ∧ cells_pageMax.all (outL L) = true ∧ cells_metatiles.all (outL L) = true ∧ cells_forces.all (outL L) = true ∧ cells_buf2len.all (outL L) = true := by simpa only [keepCheck, Bool.and_eq_true, and_assoc] using h
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35, o36, o37, o38, o39, o40, o41, o42, o43, o44, o45, o46, o47, o48, o49, o50, o51, o52, o53, o54, o55, o56, o57, o58, o59, o60⟩ := h
  have h0 := keep_of_congr (fun _ _ hh => c_cold_congr hh) o0 hfr
  have h1 := keep_of_congr (fun _ _ hh => c_modeTask_congr hh) o1 hfr
  have h2 := keep_of_congr (fun _ _ hh => c_mask779_congr hh) o2 hfr
  have h3 := keep_of_congr (fun _ _ hh => c_gameOver_congr hh) o3 hfr
  have h4 := keep_of_congr (fun _ _ hh => c_base_congr hh) o4 hfr
  have h5 := keep_of_congr (fun _ _ hh => c_active_congr hh) o5 hfr
  have h6 := keep_of_congr (fun _ _ hh => c_stream_congr hh) o6 hfr
  have h7 := keep_of_congr (fun _ _ hh => c_noAxe_congr hh) o7 hfr
  have h8 := keep_of_congr (fun _ _ hh => c_noCannon_congr hh) o8 hfr
  have h9 := keep_of_congr (fun _ _ hh => c_slots_congr hh) o9 hfr
  have h10 := keep_of_congr (fun _ _ hh => c_goombaSpeed_congr hh) o10 hfr
  have h11 := keep_of_congr (fun _ _ hh => c_areaPair_congr hh) o11 hfr
  have h12 := keep_of_congr (fun _ _ hh => c_sound_congr hh) o12 hfr
  have h13 := keep_of_congr (fun _ _ hh => c_uploadSel_congr hh) o13 hfr
  have h14 := keep_of_congr (fun _ _ hh => c_uploadBound_congr hh) o14 hfr
  have h15 := keep_of_congr (fun _ _ hh => c_sprite0_congr hh) o15 hfr
  have h16 := keep_of_congr (fun _ _ hh => c_ctrl778_congr hh) o16 hfr
  have h17 := keep_of_congr (fun _ _ hh => c_hang_congr hh) o17 hfr
  have h18 := keep_of_congr (fun _ _ hh => c_split722_congr hh) o18 hfr
  have h19 := keep_of_congr (fun _ _ hh => c_scrollFx_congr hh) o19 hfr
  have h20 := keep_of_congr (fun _ _ hh => c_setup_congr hh) o20 hfr
  have h21 := keep_of_congr (fun _ _ hh => c_frenzy_congr hh) o21 hfr
  have h22 := keep_of_congr (fun _ _ hh => c_shuffle_congr hh) o22 hfr
  have h23 := keep_of_congr (fun _ _ hh => c_engine_congr hh) o23 hfr
  have h24 := keep_of_congr (fun _ _ hh => c_parser_congr hh) o24 hfr
  have h25 := keep_of_congr (fun _ _ hh => c_areaPtrs_congr hh) o25 hfr
  have h26 := keep_of_congr (fun _ _ hh => c_taskScreen_congr hh) o26 hfr
  have h27 := keep_of_congr (fun _ _ hh => c_page_congr hh) o27 hfr
  have h28 := keep_of_congr (fun _ _ hh => c_zeros_congr hh) o28 hfr
  have h29 := keep_of_congr (fun _ _ hh => c_buffers_congr hh) o29 hfr
  have h30 := keep_of_congr (fun _ _ hh => c_player_congr hh) o30 hfr
  have h31 := keep_of_congr (fun _ _ hh => c_areaStyle_congr hh) o31 hfr
  have h32 := keep_of_congr (fun _ _ hh => c_titleBarrier_congr hh) o32 hfr
  have h33 := keep_of_congr (fun _ _ hh => c_uploadMode_congr hh) o33 hfr
  have h34 := keep_of_congr (fun _ _ hh => c_speeds_congr hh) o34 hfr
  have h35 := keep_of_congr (fun _ _ hh => c_fallRel_congr hh) o35 hfr
  have h36 := keep_of_congr (fun _ _ hh => c_areaCursor_congr hh) o36 hfr
  have h37 := keep_of_congr (fun _ _ hh => c_hardMode_congr hh) o37 hfr
  have h38 := keep_of_congr (fun _ _ hh => c_soundBytes_congr hh) o38 hfr
  have h39 := keep_of_congr (fun _ _ hh => c_a5ntHi_congr hh) o39 hfr
  have h40 := keep_of_congr (fun _ _ hh => c_a5ntLo_congr hh) o40 hfr
  have h41 := keep_of_congr (fun _ _ hh => c_a5col_congr hh) o41 hfr
  have h42 := keep_of_congr (fun _ _ hh => c_a5colRel_congr hh) o42 hfr
  have h43 := keep_of_congr (fun _ _ hh => c_bufAll_congr hh) o43 hfr
  have h44 := keep_of_congr (fun _ _ hh => c_digits_congr hh) o44 hfr
  have h45 := keep_of_congr (fun _ _ hh => c_apT_congr hh) o45 hfr
  have h46 := keep_of_congr (fun _ _ hh => c_timeUp_congr hh) o46 hfr
  have h47 := keep_of_congr (fun _ _ hh => c_demoEng_congr hh) o47 hfr
  have h48 := keep_of_congr (fun _ _ hh => c_titleCopyAt_congr hh) o48 hfr
  have h49 := keep_of_congr (fun _ _ hh => c_halfway_congr hh) o49 hfr
  have h50 := keep_of_congr (fun _ _ hh => c_lives_congr hh) o50 hfr
  have h51 := keep_of_congr (fun _ _ hh => c_hidden1up_congr hh) o51 hfr
  have h52 := keep_of_congr (fun _ _ hh => c_gameOver0_congr hh) o52 hfr
  have h53 := keep_of_congr (fun _ _ hh => c_fallCap_congr hh) o53 hfr
  have h54 := keep_of_congr (fun _ _ hh => c_screenParse_congr hh) o54 hfr
  have h55 := keep_of_congr (fun _ _ hh => c_titleIdle_congr hh) o55 hfr
  have h56 := keep_of_congr (fun _ _ hh => c_bonusPage_congr hh) o56 hfr
  have h57 := keep_of_congr (fun _ _ hh => c_pageMax_congr hh) o57 hfr
  have h58 := keep_of_congr (fun _ _ hh => c_metatiles_congr hh) o58 hfr
  have h59 := keep_of_congr (fun _ _ hh => c_forces_congr hh) o59 hfr
  have h60 := keep_of_congr (fun _ _ hh => c_buf2len_congr hh) o60 hfr
  simp only [okKeptB, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60]

/-- The leaf keeps `titleWalk` (an obligation per leaf). -/
def TWKeeps (dp : DemoP) (L : Spec) : Prop :=
  ∀ x y, OkRam dp x → L.Q x y → LFrame L x y → c_titleWalk y = true
/-- The leaf keeps `demoT`. -/
def DemoKeeps (dp : DemoP) (L : Spec) : Prop :=
  ∀ x y, OkRam dp x → L.Q x y → LFrame L x y → c_demoT dp y = true
/-- `dp` reads only `cells_demoT`. -/
def DemoCongr (dp : DemoP) : Prop :=
  ∀ r r' : Ram, (∀ a ∈ cells_demoT, r a = r' a) → dp.demo r = dp.demo r' ∧ dp.democ r = dp.democ r'

theorem c_demoT_congr {dp : DemoP} (hdp : DemoCongr dp) {r r' : Ram} (h : ∀ a ∈ cells_demoT, r a = r' a) :
    c_demoT dp r = c_demoT dp r' := by
  obtain ⟨h1, h2⟩ := hdp r r' h
  have e0 : cells_demoT.contains (UInt16.ofNat (u32 1904 % 0x800)) = true := by decide +kernel
  have e2 : cells_demoT.contains (UInt16.ofNat (u32 1906 % 0x800)) = true := by decide +kernel
  have e3 : cells_demoT.contains (UInt16.ofNat (u32 1907 % 0x800)) = true := by decide +kernel
  simp only [c_demoT, d_mo, d_tk, d_titleCopy, rd_congr h e0, rd_congr h e2, rd_congr h e3, h1, h2] <;> rfl

theorem demoKeeps_of {dp : DemoP} {L : Spec} (hdp : DemoCongr dp) (ho : cells_demoT.all (outL L) = true) :
    DemoKeeps dp L := fun x y h _ hfr => by
  rw [keep_of_congr (fun _ _ hh => c_demoT_congr hdp hh) ho hfr]
  simp only [OkRam, okRamB, Bool.and_eq_true] at h; simp only [h]

theorem okRamB_split (dp : DemoP) (r : Ram) :
    okRamB dp r = (okKeptB r && c_titleWalk r && c_demoT dp r) := by
  cases h1 : c_titleWalk r <;> cases h2 : c_demoT dp r <;> simp [okRamB, okKeptB, h1, h2]

/-- **The generic lemma.** -/
theorem leafKeeps_okRam {dp : DemoP} {L : Spec} (h : keepCheck L = true) (hT : TWKeeps dp L) (hD : DemoKeeps dp L) :
    LeafKeeps (OkRam dp) L := fun x y hx hq hfr => by
  have hk := okKept_keep h hfr
  have hx' := hx
  simp only [OkRam, okRamB_split, Bool.and_eq_true] at hx' ⊢
  refine ⟨⟨?_, hT x y hx hq hfr⟩, hD x y hx hq hfr⟩
  rw [hk]; exact hx'.1.1

theorem keep_gtIdle : keepCheck spec_gtIdle = true := by native_decide

theorem demoOut_gtIdle : cells_demoT.all (outL spec_gtIdle) = true := by native_decide

theorem leafKeeps_okRam_gtIdle {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_gtIdle) :
    LeafKeeps (OkRam dp) spec_gtIdle :=
  leafKeeps_okRam keep_gtIdle hT (demoKeeps_of hdp demoOut_gtIdle)

theorem keep_joypads : keepCheck spec_joypads = true := by native_decide

theorem demoOut_joypads : cells_demoT.all (outL spec_joypads) = true := by native_decide

theorem leafKeeps_okRam_joypads {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_joypads) :
    LeafKeeps (OkRam dp) spec_joypads :=
  leafKeeps_okRam keep_joypads hT (demoKeeps_of hdp demoOut_joypads)

theorem keep_initScroll : keepCheck spec_initScroll = true := by native_decide

theorem demoOut_initScroll : cells_demoT.all (outL spec_initScroll) = true := by native_decide

theorem leafKeeps_okRam_initScroll {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_initScroll) :
    LeafKeeps (OkRam dp) spec_initScroll :=
  leafKeeps_okRam keep_initScroll hT (demoKeeps_of hdp demoOut_initScroll)

theorem keep_topScore : keepCheck spec_topScore = true := by native_decide

theorem demoOut_topScore : cells_demoT.all (outL spec_topScore) = true := by native_decide

theorem leafKeeps_okRam_topScore {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_topScore) :
    LeafKeeps (OkRam dp) spec_topScore :=
  leafKeeps_okRam keep_topScore hT (demoKeeps_of hdp demoOut_topScore)

theorem keep_fireball : keepCheck spec_fireball = true := by native_decide

theorem demoOut_fireball : cells_demoT.all (outL spec_fireball) = true := by native_decide

theorem leafKeeps_okRam_fireball {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_fireball) :
    LeafKeeps (OkRam dp) spec_fireball :=
  leafKeeps_okRam keep_fireball hT (demoKeeps_of hdp demoOut_fireball)

theorem keep_blockMT : keepCheck spec_blockMT = true := by native_decide

theorem demoOut_blockMT : cells_demoT.all (outL spec_blockMT) = true := by native_decide

theorem leafKeeps_okRam_blockMT {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_blockMT) :
    LeafKeeps (OkRam dp) spec_blockMT :=
  leafKeeps_okRam keep_blockMT hT (demoKeeps_of hdp demoOut_blockMT)

theorem keep_blockObjs : keepCheck spec_blockObjs = true := by native_decide

theorem leafKeeps_okRam_blockObjs {dp : DemoP} (hT : TWKeeps dp spec_blockObjs) (hD : DemoKeeps dp spec_blockObjs) :
    LeafKeeps (OkRam dp) spec_blockObjs :=
  leafKeeps_okRam keep_blockObjs hT hD

theorem keep_miscCore : keepCheck spec_miscCore = true := by native_decide

theorem demoOut_miscCore : cells_demoT.all (outL spec_miscCore) = true := by native_decide

theorem leafKeeps_okRam_miscCore {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_miscCore) :
    LeafKeeps (OkRam dp) spec_miscCore :=
  leafKeeps_okRam keep_miscCore hT (demoKeeps_of hdp demoOut_miscCore)

theorem keep_cannons : keepCheck spec_cannons = true := by native_decide

theorem demoOut_cannons : cells_demoT.all (outL spec_cannons) = true := by native_decide

theorem leafKeeps_okRam_cannons {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_cannons) :
    LeafKeeps (OkRam dp) spec_cannons :=
  leafKeeps_okRam keep_cannons hT (demoKeeps_of hdp demoOut_cannons)

theorem keep_whirl : keepCheck spec_whirl = true := by native_decide

theorem demoOut_whirl : cells_demoT.all (outL spec_whirl) = true := by native_decide

theorem leafKeeps_okRam_whirl {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_whirl) :
    LeafKeeps (OkRam dp) spec_whirl :=
  leafKeeps_okRam keep_whirl hT (demoKeeps_of hdp demoOut_whirl)

theorem keep_flagpole : keepCheck spec_flagpole = true := by native_decide

theorem demoOut_flagpole : cells_demoT.all (outL spec_flagpole) = true := by native_decide

theorem leafKeeps_okRam_flagpole {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_flagpole) :
    LeafKeeps (OkRam dp) spec_flagpole :=
  leafKeeps_okRam keep_flagpole hT (demoKeeps_of hdp demoOut_flagpole)

theorem keep_sh2a : keepCheck spec_sh2a = true := by native_decide

theorem demoOut_sh2a : cells_demoT.all (outL spec_sh2a) = true := by native_decide

theorem leafKeeps_okRam_sh2a {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_sh2a) :
    LeafKeeps (OkRam dp) spec_sh2a :=
  leafKeeps_okRam keep_sh2a hT (demoKeeps_of hdp demoOut_sh2a)

theorem keep_sh2b : keepCheck spec_sh2b = true := by native_decide

theorem demoOut_sh2b : cells_demoT.all (outL spec_sh2b) = true := by native_decide

theorem leafKeeps_okRam_sh2b {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_sh2b) :
    LeafKeeps (OkRam dp) spec_sh2b :=
  leafKeeps_okRam keep_sh2b hT (demoKeeps_of hdp demoOut_sh2b)

theorem keep_sprT0 : keepCheck spec_sprT0 = true := by native_decide

theorem demoOut_sprT0 : cells_demoT.all (outL spec_sprT0) = true := by native_decide

theorem leafKeeps_okRam_sprT0 {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_sprT0) :
    LeafKeeps (OkRam dp) spec_sprT0 :=
  leafKeeps_okRam keep_sprT0 hT (demoKeeps_of hdp demoOut_sprT0)

theorem keep_sprT1 : keepCheck spec_sprT1 = true := by native_decide

theorem demoOut_sprT1 : cells_demoT.all (outL spec_sprT1) = true := by native_decide

theorem leafKeeps_okRam_sprT1 {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_sprT1) :
    LeafKeeps (OkRam dp) spec_sprT1 :=
  leafKeeps_okRam keep_sprT1 hT (demoKeeps_of hdp demoOut_sprT1)

theorem keep_engPre : keepCheck spec_engPre = true := by native_decide

theorem demoOut_engPre : cells_demoT.all (outL spec_engPre) = true := by native_decide

theorem leafKeeps_okRam_engPre {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_engPre) :
    LeafKeeps (OkRam dp) spec_engPre :=
  leafKeeps_okRam keep_engPre hT (demoKeeps_of hdp demoOut_engPre)

theorem keep_engSkip : keepCheck spec_engSkip = true := by native_decide

theorem demoOut_engSkip : cells_demoT.all (outL spec_engSkip) = true := by native_decide

theorem leafKeeps_okRam_engSkip {dp : DemoP} (hdp : DemoCongr dp) (hT : TWKeeps dp spec_engSkip) :
    LeafKeeps (OkRam dp) spec_engSkip :=
  leafKeeps_okRam keep_engSkip hT (demoKeeps_of hdp demoOut_engSkip)

end Smb.Sim.Leaf.Ok
