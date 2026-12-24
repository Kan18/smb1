import Smb.Sim.RealHandlerPausedInv
import Smb.Sim.Spike
import Smb.Sim.RealHandlerLevelPass
import Smb.Sim.Reader.LevelFrame

/-! Compose the real paused shell through the upload, sound and controller
read. Buffer arguments follow RomLeafDone, specialized to the actual leaf
conditions derived from Ok instead of the spike's gameplay invariant. -/
namespace Smb.Sim.RealHandler.Paused
open Smb.Plan Smb.Model.Play Smb.Sim.Leaf

abbrev Shell (src : Ram) (phase : Ram → Prop) := fun x => PreKeep src x ∧ phase x
abbrev SoundReady (src : Ram) := Shell src Spike.BufP
abbrev Ready (src : Ram) := fun x => Keep src x ∧ Spike.BufP x

private theorem sh1 {src} :
    LeafKeeps (Shell src (E₀ 52 33)) spec_sh1 := by
  intro x y hx q fr
  have ky := beforeLeaf (src := src) (L := spec_sh1) (by simp [leaves]) (by native_decide) (by native_decide) x y hx.1 q fr
  refine ⟨ky,committed_of_frame disj_shell.2.2.2.2.2.2.1 (by decide) (by decide) hx.2.1 fr,?_,
    lt80_of_ctl ((ctl_P_iff _).mp ky.ctrl)⟩
  rw [Sel, fr 0x773 (by decide) (by native_decide) (notStack (by native_decide))]
  exact hx.2.2.1

private theorem initScroll {src} : LeafKeeps (Shell src (E₀ 52 33)) spec_initScroll := by
  intro x y hx q fr
  have ky := beforeLeaf (src := src) (L := spec_initScroll) (by simp [leaves]) (by native_decide) (by native_decide) x y hx.1 q fr
  refine ⟨ky,committed_of_frame bufOut_initScroll (by decide) (by decide) hx.2.1 fr,?_,
    lt80_of_ctl ((ctl_P_iff _).mp ky.ctrl)⟩
  rw [Sel, fr 0x773 (by decide) (by native_decide) (notStack (by native_decide))]
  exact hx.2.2.1

private theorem pre_sh2a {src} : LeafPre (fun x => Shell src (E₀ 52 33) x ∧ x 0x773 = 0) spec_sh2a := by
  intro x hx
  refine ⟨[], by simp [Spec.alts, spec_sh2a], fun c hc => ?_⟩
  simp only [spec_sh2a, List.append_nil, List.mem_singleton] at hc
  subst hc; exact mem_set1.mpr hx.2

private theorem keep_sh2a {src} : LeafKeeps2 (fun x => Shell src (E₀ 52 33) x ∧ x 0x773 = 0) (Shell src (E₁ 52 33)) spec_sh2a := by
  intro x y hx hq hfr
  have K := beforeLeaf (src := src) (L := spec_sh2a) (by simp [leaves]) (by native_decide) (by native_decide) x y hx.1.1 hq hfr
  refine ⟨K, committed_of_frame disj_shell.2.2.2.2.1 (by decide) (by decide) hx.1.2.1 hfr,
    by decide, by decide, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
  · rw [hfr 0x778 (by decide) (by native_decide) (notStack (by native_decide))]; exact lt80_and hx.1.2.2.2
  · exact q_val hq (by simp [Spec.qalts, spec_sh2a])
  · exact q_val hq (by simp [Spec.qalts, spec_sh2a])
  · exact q_val hq (by simp [Spec.qalts, spec_sh2a])

private theorem pre_sh2b {src} : LeafPre (fun x => Shell src (E₀ 52 33) x ∧ x 0x773 = 6) spec_sh2b := by
  intro x hx
  refine ⟨[], by simp [Spec.alts, spec_sh2b], fun c hc => ?_⟩
  simp only [spec_sh2b, List.append_nil, List.mem_singleton] at hc
  subst hc; exact mem_set1.mpr hx.2

private theorem keep_sh2b {src} : LeafKeeps2 (fun x => Shell src (E₀ 52 33) x ∧ x 0x773 = 6) (Shell src (E₁ 52 33)) spec_sh2b := by
  intro x y hx hq hfr
  have K := beforeLeaf (src := src) (L := spec_sh2b) (by simp [leaves]) (by native_decide) (by native_decide) x y hx.1.1 hq hfr
  refine ⟨K,
    committed_of_frame disj_shell.2.2.2.2.2.1 (by decide) (by decide) hx.1.2.1 hfr, by decide, by decide, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
  · rw [hfr 0x778 (by decide) (by native_decide) (notStack (by native_decide))]; exact lt80_and hx.1.2.2.2
  · exact q_val hq (by simp [Spec.qalts, spec_sh2b])
  · exact q_val hq (by simp [Spec.qalts, spec_sh2b])
  · exact q_val hq (by simp [Spec.qalts, spec_sh2b])

private theorem pre_sh3a {src} : LeafPre (fun x => Shell src (E₂ 52 33) x ∧ x 0x773 = 0) spec_sh3a := by
  intro x hx
  refine ⟨[(0x773, .set [0])], by simp [Spec.alts, spec_sh3a], fun c hc => ?_⟩
  simp only [spec_sh3a, List.nil_append, List.mem_singleton] at hc
  subst hc; exact mem_set1.mpr hx.2

private theorem keep_sh3a {src} : LeafKeeps2 (fun x => Shell src (E₂ 52 33) x ∧ x 0x773 = 0) (Shell src (E₂ 52 33)) spec_sh3a := by
  intro x y hx hq hfr
  have K := beforeLeaf (src := src) (L := spec_sh3a) (by simp [leaves]) (by native_decide) (by native_decide) x y hx.1.1 hq hfr
  refine ⟨K,
    committed_clear1_of disj_shell.2.2.2.2.2.2.2.1 (by decide) (by decide) hx.1.2.1 ?_ ?_ hfr, Or.inl ?_⟩ <;>
    exact q_val hq (by simp [Spec.qalts, spec_sh3a])

private theorem pre_sh3b {src} : LeafPre (fun x => Shell src (E₂ 52 33) x ∧ x 0x773 = 6) spec_sh3b := by
  intro x hx
  refine ⟨[(0x773, .set [6])], by simp [Spec.alts, spec_sh3b], fun c hc => ?_⟩
  simp only [spec_sh3b, List.nil_append, List.mem_singleton] at hc
  subst hc; exact mem_set1.mpr hx.2

private theorem keep_sh3b {src} : LeafKeeps2 (fun x => Shell src (E₂ 52 33) x ∧ x 0x773 = 6) (Shell src (E₂ 52 33)) spec_sh3b := by
  intro x y hx hq hfr
  have K := beforeLeaf (src := src) (L := spec_sh3b) (by simp [leaves]) (by native_decide) (by native_decide) x y hx.1.1 hq hfr
  refine ⟨K,
    committed_clear2_of disj_shell.2.2.2.2.2.2.2.2 (by decide) (by decide) hx.1.2.1 ?_ ?_ hfr, Or.inl ?_⟩ <;>
    exact q_val hq (by simp [Spec.qalts, spec_sh3b])

theorem lateLeaf {src} {L : Spec} (hL : L ∈ leaves) (b : Spike.bufOutB L = true) (audio : audioCells.all (Ok.outL L) = true := by native_decide) :
    LeafKeeps (Ready src) L := fun x y hx q fr =>
  ⟨leaf hL audio x y hx.1 q fr, Spike.bufP_congr (Spike.bufAg_leaf b fr) hx.2⟩

/-- Intersect the ordinary sound contract with the drained-audio contract on
the guarded branch; the ordinary contract alone supplies the buffer frame. -/
private theorem soundRow {src} (r : Ram) : StSeg2 (SoundReady src) (Ready src) r 0x80E4 0xFC r 0x80E7 0xFC := by
  intro δ _ t st k hk
  have reg := done_sound (Inv := spec_sound.P) (fun _ h => h)
    (fun _ _ _ q _ => P_of_Q rfl q) r δ t ⟨st.here,st.agree,st.inv.1.sound,st.frm⟩ k hk
  have raw := segOk_of_check spec_sound check_sound δ t
    ⟨st.here,⟨rfl,rfl,rfl⟩,st.inv.1.sound⟩ k hk
  refine ⟨reg.1,reg.2.1,fun hit => ?_⟩
  obtain ⟨at',agree,_,frm⟩ := reg.2.2 hit
  obtain ⟨_,q,fr⟩ := raw.2.2 hit
  have aud : Audio src (Plan.Mach.run k t).p.ram := by
    constructor
    · intro guard
      obtain ⟨sound,gx⟩ := st.inv.1.audio.drained guard
      obtain ⟨_,eq,gy⟩ := (Ok.drained_sound_seg δ t ⟨st.here,gx⟩ k hk).2.2 hit
      exact ⟨eq.trans sound,gy⟩
    · intro mode rows ok
      have before := st.inv.1.before
      have rowEq := Ok.soundRows_congr (fun a ha => before a (List.mem_append_left _ ha))
      have soundEq := Ok.c_sound_congr (fun a ha => before a (List.mem_append_right _ ha))
      have hm := (before 0x770 (by native_decide)).trans mode
      exact ((Ok.soundRows_return δ t ⟨st.here,hm,soundEq.trans ok,st.inv.1.sound,rowEq.mpr rows⟩ k hk).2.2 hit).2
  exact ⟨at',agree,⟨leafWithAudio (L := spec_sound) (by simp [leaves]) st.inv.1.toKeep q fr aud,
    Spike.bufP_congr (Spike.bufAg_leaf (L := spec_sound) (by native_decide) fr) st.inv.2⟩,frm⟩

theorem shellReadFlow (src r : Ram) :
    Run (Stage (Shell src (E₀ 52 33)) r 0x808F 0xFC) (0x808F :: VH) 0x80EA
      (fun c => ∃ j k, Stage (Ready src) ((r.set 0x6FC j).set 0x6FD k) 0x80EA 0xFC c) ∧
    LevelPass (Stage (Shell src (E₀ 52 33)) r 0x808F 0xFC)
      (fun c => ∃ j k, Stage (Ready src) ((r.set 0x6FC j).set 0x6FD k) 0x80EA 0xFC c) := by
  have s₁ := EntryPrologue.suffix (I := Shell src (E₀ 52 33)) (fun _ h => (sh1_P_iff _).mpr h.1.ctrl) sh1 r
  have sc := done_initScroll (pre_of_empty rfl rfl) (initScroll (src := src)) r
  have s₂ : StSeg2 (Shell src (E₀ 52 33)) (Shell src (E₁ 52 33)) r 0x80AE 0xFC r 0x80C3 0xFC :=
    run_split (fun x h => h.2.2.1) (done_sh2a pre_sh2a keep_sh2a r) (done_sh2b pre_sh2b keep_sh2b r)
  have us := Reader.stage_updateScreen (I := Shell src (E₁ 52 33)) (I' := Shell src (E₂ 52 33)) 52 33
    (fun _ h => h.2) (fun x y h q fr => by
      refine ⟨upload h.1 q fr,Reader.committed_call x y h.2 fr,?_⟩
      rw [Sel,fr 0x773 (by decide) (by decide) (by simp [stackArea])]
      rcases h.2.2.2.2.2 with a|b
      · exact Or.inl a.1
      · exact Or.inr b.1) r
  have s₃ : StSeg2 (Shell src (E₂ 52 33)) (SoundReady src) r 0x80C6 0xFC r 0x80E4 0xFC :=
    run_split (fun x h => h.2.2) (done_sh3a pre_sh3a keep_sh3a r) (done_sh3b pre_sh3b keep_sh3b r)
  have sound := soundRow (src := src) r
  have joy := done_joy (Inv := Ready src) (lateLeaf (by simp [leaves]) (by native_decide)) r
  refine ⟨run_dom (((((s₁.then sc).then s₂).then us).then s₃).then (sound.then joy)) (by decide),?_⟩
  have f₁ := levelLeaf EntryPrologue.suffixSpec EntryPrologue.suffixChecked
    (fun _ h => (sh1_P_iff _).mpr h.1.ctrl) s₁ (by native_decide) (by native_decide) (by native_decide)
  have fc := levelLeaf spec_initScroll check_initScroll (pre_of_empty rfl rfl) sc
    (by native_decide) (by native_decide) (by native_decide)
  have f₂ : LevelPass (Stage (Shell src (E₀ 52 33)) r 0x80AE 0xFC) (Stage (Shell src (E₁ 52 33)) r 0x80C3 0xFC) :=
    levelSplit (fun x h => h.2.2.1)
      (levelLeaf spec_sh2a check_sh2a pre_sh2a (done_sh2a pre_sh2a keep_sh2a r) (by native_decide) (by native_decide) (by native_decide))
      (levelLeaf spec_sh2b check_sh2b pre_sh2b (done_sh2b pre_sh2b keep_sh2b r) (by native_decide) (by native_decide) (by native_decide))
  have fu := levelRaw (Reader.leaf_updateScreen 52 33) (by native_decide)
    (fun _ h => ⟨h.here,by decide,h.inv.2⟩) us (Reader.LevelFrame.reader 52 33)
  have f₃ : LevelPass (Stage (Shell src (E₂ 52 33)) r 0x80C6 0xFC) (Stage (SoundReady src) r 0x80E4 0xFC) :=
    levelSplit (fun x h => h.2.2)
      (levelLeaf spec_sh3a check_sh3a pre_sh3a (done_sh3a pre_sh3a keep_sh3a r) (by native_decide) (by native_decide) (by native_decide))
      (levelLeaf spec_sh3b check_sh3b pre_sh3b (done_sh3b pre_sh3b keep_sh3b r) (by native_decide) (by native_decide) (by native_decide))
  have fs := levelLeaf spec_sound check_sound (fun _ h => h.1.sound) sound (by native_decide) (by native_decide) (by native_decide)
  have fj := levelLeaf spec_joypads check_joypads (pre_of_empty rfl rfl) joy (by native_decide) (by native_decide) (by native_decide)
  exact (((((f₁.then fc).then f₂).then fu).then f₃).then (fs.then fj))

theorem shellReadBoth (src r : Ram) :
    Run (Stage (Shell src (E₀ 52 33)) r 0x808F 0xFC) (0x808F :: VH) 0x80EA
      (fun c => ∃ j k, Stage (Ready src) ((r.set 0x6FC j).set 0x6FD k) 0x80EA 0xFC c) ∧
    Pass (Stage (Shell src (E₀ 52 33)) r 0x808F 0xFC)
      (fun c => ∃ j k, Stage (Ready src) ((r.set 0x6FC j).set 0x6FD k) 0x80EA 0xFC c) :=
  let h := shellReadFlow src r
  ⟨h.1,h.2.pass⟩

theorem shellRead (src r : Ram) :
    Run (Stage (Shell src (E₀ 52 33)) r 0x808F 0xFC) (0x808F :: VH) 0x80EA
      (fun c => ∃ j k, Stage (Ready src) ((r.set 0x6FC j).set 0x6FD k) 0x80EA 0xFC c) := (shellReadBoth src r).1

end Smb.Sim.RealHandler.Paused
