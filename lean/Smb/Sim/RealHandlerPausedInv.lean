import Smb.Sim.RealHandler
import Smb.Sim.OkBuf
import Smb.Sim.Leaf.PausedOkSoundRows
import Smb.Model.Game.RelStepCertified

/-! RAM facts carried on the paused path. The three leaf preconditions come
from Ok. Static footprint checks preserve every RAM cell outside the union of
the writes of the shell, sound, input, timer and sprite rows. -/
namespace Smb.Sim.RealHandler.Paused
open Smb.Plan Smb.Model.Play Smb.Sim.Leaf
open Smb.Model.Game

def leaves := [spec_sh1,spec_initScroll,spec_sh2a,spec_sh2b,spec_sh3a,spec_sh3b,
  spec_sound,spec_joypads,spec_topScore,spec_sprT1]

def usOut (a : UInt16) := decide (a < 0x800) && !Reader.usF a && !stackB 0xFC 5 a

/-- The union includes every possible pause write, independently of the pads. -/
def fnOut (a : UInt16) := !junkB a && !([0x1FB,0x1FC,0xFA,0x776,0x777,0x7A7,0x7A8,0x7A9,
  0x7AA,0x7AB,0x7AC,0x7AD,0] : List UInt16).contains a

def frozen (a : UInt16) : Bool := usOut a && fnOut a && leaves.all (fun L => Ok.outL L a)

structure Audio (src x : Ram) : Prop where
  drained : Ok.PausedAudio src → Ok.c_sound x = Ok.c_sound src ∧ Ok.PausedAudio x
  music : src 0x770 = 1 → Ok.SoundRows src → Ok.c_sound src = true → Ok.c_sound x = true

instance {src x} : CoeFun (Audio src x) (fun _ =>
    Ok.PausedAudio src → Ok.c_sound x = Ok.c_sound src ∧ Ok.PausedAudio x) := ⟨Audio.drained⟩

def audioCells : List UInt16 := [0x7C6,0x7B2,0xFA] ++ Ok.cells_sound

theorem audio_frame {src x y} (hx : Audio src x) (fr : ∀ a ∈ audioCells, y a = x a) : Audio src y := by
  have eq := Ok.c_sound_congr (fun a ha => fr a (List.mem_append_right _ ha))
  constructor
  · intro guard
    obtain ⟨sound,latch,effect,queue⟩ := hx.drained guard
    exact ⟨eq.trans sound,by rw [fr 0x7C6 (by decide)]; exact latch,
      by rw [fr 0x7B2 (by decide)]; exact effect,by rw [fr 0xFA (by decide)]; exact queue⟩
  · exact fun mode rows ok => eq.trans (hx.music mode rows ok)

structure Keep (src x : Ram) : Prop where
  frame : ∀ a, frozen a = true → x a = src a
  ctrl : spec_ctlInv.P x
  sound : spec_sound.P x
  shuffle : spec_shufInv.P x
  audio : Audio src x

/-- Equality on the input read set is carried only until SoundEngine. -/
def beforeSoundCells := Ok.soundRowCells ++ Ok.cells_sound

structure PreKeep (src x : Ram) extends Keep src x : Prop where
  before : ∀ a ∈ beforeSoundCells, x a = src a

theorem init {dp src} (h : Ok.OkRam dp src) (play : inPlay src = true) : PreKeep src src :=
  ⟨⟨fun _ _ => rfl, OkInv.ok_ctlInv h, OkInv.ok_sound h, OkInv.ok_shufInv h play,
    ⟨fun g => ⟨rfl,g⟩,fun _ _ ok => ok⟩⟩,fun _ _ => rfl⟩

theorem keep_spec {L T : Spec} (h : (disjB L T || QimpP L T) = true) :
    LeafKeeps T.P L := by
  intro x y hx hq hf
  simp only [Bool.or_eq_true] at h
  rcases h with d|q
  · exact keep_of_disj d hf hx
  · exact P_of_Q' q hq

private theorem checks : leaves.all (fun L => [spec_ctlInv,spec_sound,spec_shufInv].all
    (fun T => disjB L T || QimpP L T)) = true := by native_decide

theorem leafWithAudio {src x y} {L : Spec} (hl : L ∈ leaves) (hx : Keep src x) (hq : L.Q x y)
    (hf : Ok.LFrame L x y) (aud : Audio src y) : Keep src y := by
  have spec := List.all_eq_true.mp (List.all_eq_true.mp checks L hl)
  refine ⟨?_,keep_spec (spec _ (.head _)) _ _ hx.ctrl hq hf,
    keep_spec (spec _ (.tail _ (.head _))) _ _ hx.sound hq hf,
    keep_spec (spec _ (.tail _ (.tail _ (.head _)))) _ _ hx.shuffle hq hf,aud⟩
  intro a ha
  have out := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2 L hl
  exact (Ok.frame_of_outL hf out).trans (hx.frame a ha)

theorem leaf {src} {L : Spec} (hl : L ∈ leaves) (out : audioCells.all (Ok.outL L) = true := by native_decide) :
    LeafKeeps (Keep src) L := fun _ _ hx q fr => leafWithAudio hl hx q fr (audio_frame hx.audio
      (fun a ha => Ok.frame_of_outL fr (List.all_eq_true.mp out a ha)))

theorem beforeLeaf {src} {L : Spec} (hl : L ∈ leaves)
    (out : audioCells.all (Ok.outL L) = true) (before : beforeSoundCells.all (Ok.outL L) = true) :
    LeafKeeps (PreKeep src) L := fun x y hx q fr =>
  ⟨leaf hl out x y hx.toKeep q fr, fun a ha =>
    (Ok.frame_of_outL fr (List.all_eq_true.mp before a ha)).trans (hx.before a ha)⟩

theorem us_frame {x y : Ram} (h : ∀ a, a < 0x800 → Reader.usF a = false → ¬ stackArea 0xFC 5 a → y a = x a)
    {a} (ha : usOut a = true) : y a = x a := by
  simp only [usOut, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha
  exact h a ha.1.1 ha.1.2 (fun hs => by rw [(stackB_iff _ _ _).mpr hs] at ha; simp at ha)

private theorem uploadKeep {src x y} (hx : Keep src x) (q : Reader.USPost x y)
    (fr : ∀ a, a < 0x800 → Reader.usF a = false → ¬ stackArea 0xFC 5 a → y a = x a) : Keep src y := by
  have ok := (ctl_P_iff _).mp hx.ctrl
  have preserve {T : Spec} (check : T.cells.all usOut = true) := T.P_congr (x := x) (y := y)
    (fun a ha => us_frame fr (List.all_eq_true.mp check a ha))
  refine ⟨fun a ha => (us_frame fr (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1).trans (hx.frame a ha),
    (ctl_P_iff _).mpr ⟨bitsB8 q.2.1 ok.1,?_⟩,preserve (by native_decide) hx.sound,
    preserve (by native_decide) hx.shuffle,audio_frame hx.audio (fun a ha => us_frame fr
      (List.all_eq_true.mp (show audioCells.all usOut = true by native_decide) a ha))⟩
  rw [us_frame fr (a := 0x779) (by decide)]; exact ok.2

theorem upload {src x y} (hx : PreKeep src x) (q : Reader.USPost x y)
    (fr : ∀ a, a < 0x800 → Reader.usF a = false → ¬ stackArea 0xFC 5 a → y a = x a) : PreKeep src y :=
  ⟨uploadKeep hx.toKeep q fr,fun a ha => (us_frame fr (List.all_eq_true.mp
    (show beforeSoundCells.all usOut = true by native_decide) a ha)).trans (hx.before a ha)⟩

private theorem pause_frame (x : Ram) {a : UInt16} (h : fnOut a = true) : pauseSt x a = x a := by
  simp only [fnOut, Bool.and_eq_true, Bool.not_eq_true', List.contains_cons,
    Bool.or_eq_false_iff, List.contains_nil] at h
  simp [pauseSt,pauseApply,h.2] at *

private theorem rot_frame (x : Ram) {a : UInt16} (h : fnOut a = true) : rotApply x a = x a := by
  simp only [fnOut, Bool.and_eq_true, Bool.not_eq_true', List.contains_cons,
    Bool.or_eq_false_iff, List.contains_nil] at h
  obtain ⟨_,_,_,_,_,h7,h8,h9,ha,hb,hc,hd,h0,_⟩ := h.2
  simp only [rotApply, h7,h8,h9,ha,hb,hc,hd,h0,Bool.cond_false]

private theorem noJunk {a} (ha : fnOut a = true) : ¬ Junk a := by
  simp only [fnOut,Bool.and_eq_true,Bool.not_eq_true'] at ha
  exact not_junk ha.1

private theorem fnKeep {src x y} (hx : Keep src x)
    (h : ∀ a, fnOut a = true → y a = x a) (fa : y 0xFA = x 0xFA) : Keep src y := by
  have preserve {T : Spec} (check : T.cells.all fnOut = true) := T.P_congr (x := x) (y := y)
    (fun a ha => h a (List.all_eq_true.mp check a ha))
  exact ⟨fun a ha => (h a (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).2).trans (hx.frame a ha),
    preserve (by native_decide) hx.ctrl,preserve (by native_decide) hx.sound,preserve (by native_decide) hx.shuffle,
    audio_frame hx.audio (fun a ha => by
      have d := List.all_eq_true.mp (show audioCells.all (fun a => a == 0xFA || fnOut a) = true by native_decide) a ha
      simp only [Bool.or_eq_true,beq_iff_eq] at d
      rcases d with rfl|d
      · exact fa
      · exact h _ d)⟩

theorem pauseKeep {src x y} (hx : Keep src x) (tm : x 0x777 ≠ 0) (h : Agree Junk y (pauseSt x)) : Keep src y :=
  fnKeep hx (fun a ha => (h a (noJunk ha)).trans (pause_frame x ha)) (by
    rw [h 0xFA (by unfold Junk; decide)]
    simp [pauseSt,pauseApply,tm])

theorem timersKeep {src x y} (hx : Keep src x) (hp : paused x = true)
    (h : Agree Junk y (timersApply x)) : Keep src y := by
  apply fnKeep hx
  · intro a ha
    rw [h a (noJunk ha)]
    simpa only [timersApply,show (x 0x776 &&& 1 != 0) = true from hp,Bool.cond_true] using rot_frame x ha
  · rw [h 0xFA (by unfold Junk; decide),timersApply_out _ _ (by decide)]

theorem ext_saved {src y} (hy : Keep src y) {e} (he : ExtRel src e) (hs : ChainCase.SavedFrame src) :
    ExtRel y e ∧ ChainCase.SavedFrame y := by
  have check : extCells.all frozen = true := by native_decide
  constructor
  · exact (extRel_congr (r := y) (r' := src) (fun a ha => hy.frame a (List.all_eq_true.mp check a ha))).mpr he
  · unfold ChainCase.SavedFrame
    rw [hy.frame 0x1FD (by native_decide),hy.frame 0x1FE (by native_decide),hy.frame 0x1FF (by native_decide)]
    exact hs

end Smb.Sim.RealHandler.Paused
