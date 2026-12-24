import Smb.Sim.Leaf.BootOk
import Smb.Sim.Leaf.PausedOkSound
import Smb.Sim.OkBuf
import Smb.Sim.Reader.Call

/-!
# Sound-clean entry certificate (`OkRamCore` / `HandlerEntryOkCore`)

`OkRam` bundles `c_sound`, which carries the legacy `flame` and `sri` header checks alongside
`ground`. However, the proved sound leaf (`Sound.leaf_sound`, 130,618 boxes) requires and
preserves `spec_sound.P` (`ground ∧ c_soundBytes`) unconditionally for every audio state,
and no other ROM segment or invariant reads `c_sound`.

`OkRamCore` replaces `c_sound` with `spec_sound.P` while keeping every other generated clause
of `OkRam` verbatim (`soundFrameClauses`, `c_titleWalk`, `c_demoT`). We prove:
* `OkRam dp r ↔ OkRamCore dp r ∧ c_sound r = true` (`okRam_iff_core_and_sound`);
* every `OkInv` / `OkBuf` play invariant follows from `OkRamCore`;
* `Boot.Start c` gives `HandlerEntryOkCore c` and an initial `Game` description (`initial_core_ok`).
-/
namespace Smb.Sim.Leaf.Ok
open Smb.Boot Smb.Sim Smb.Sim.Leaf Smb.Plan Smb.Committed

/-- All RAM clauses of `OkRam`, with `c_sound` replaced by the proved sound leaf's
inductive precondition `spec_sound.P` (which implies both `ground` and `c_soundBytes`). -/
def OkRamCore (dp : DemoP) (r : Ram) : Prop :=
  clausesHold soundFrameClauses r = true ∧ spec_sound.P r ∧ c_titleWalk r = true ∧ c_demoT dp r = true

theorem okRamCore_of_okRam {dp : DemoP} {r : Ram} (h : OkRam dp r) : OkRamCore dp r := by
  have sf := okRam_iff_soundFrame.mp h
  exact ⟨sf.1, OkInv.ok_sound h, sf.2.2.2.1, sf.2.2.2.2⟩

theorem okRam_iff_core_and_sound {dp : DemoP} {r : Ram} :
    OkRam dp r ↔ OkRamCore dp r ∧ c_sound r = true := by
  constructor
  · intro h
    exact ⟨okRamCore_of_okRam h, (okRam_iff_soundFrame.mp h).2.1⟩
  · rintro ⟨⟨sf, sp, tw, dm⟩, cs⟩
    exact okRam_iff_soundFrame.mpr ⟨sf, cs, soundBytes_of_post (x := r) (y := r) sp, tw, dm⟩

theorem core_soundBytes {dp : DemoP} {r : Ram} (h : OkRamCore dp r) : c_soundBytes r = true :=
  soundBytes_of_post (x := r) (y := r) h.2.1

theorem core_clause {dp : DemoP} {r : Ram} (h : OkRamCore dp r) {cl : PausedClause}
    (hm : cl ∈ soundFrameClauses) : cl.test r = true :=
  List.all_eq_true.mp h.1 cl hm

/-- Zero out `cells_sound` to construct an `OkRam` witness for reusing `OkInv`/`OkBuf`
lemmas that only inspect non-`c_sound` clauses. -/
private def withZeroSound (r : Ram) (a : UInt16) : UInt8 :=
  if cells_sound.contains a then 0 else r a

private theorem soundFrame_disj_sound :
    soundFrameClauses.all (fun c => c.cells.all fun a => !cells_sound.contains a) = true := by
  native_decide

private theorem withZeroSound_hit {r : Ram} {a : UInt16} (ha : cells_sound.contains a = true) :
    withZeroSound r a = 0 := by
  unfold withZeroSound; rw [ha]; rfl

private theorem withZeroSound_eq {r : Ram} {a : UInt16} (ha : cells_sound.contains a = false) :
    withZeroSound r a = r a := by
  unfold withZeroSound; rw [ha]; rfl

private theorem withZeroSound_c_sound (r : Ram) : c_sound (withZeroSound r) = true := by
  have eq : ∀ a ∈ cells_sound, withZeroSound r a = (fun _ => (0 : UInt8)) a := fun a ha =>
    withZeroSound_hit (List.contains_iff_mem.mpr ha)
  rw [c_sound_congr eq]
  native_decide

private theorem withZeroSound_soundBytes (r : Ram) : c_soundBytes (withZeroSound r) = true := by
  have sub : cells_soundBytes.all (fun x => cells_sound.contains x) = true := by native_decide
  have eq : ∀ a ∈ cells_soundBytes, withZeroSound r a = (fun _ => (0 : UInt8)) a := fun a ha =>
    withZeroSound_hit (List.all_eq_true.mp sub a ha)
  rw [c_soundBytes_congr eq]
  native_decide

private theorem withZeroSound_frame {r : Ram} (h : clausesHold soundFrameClauses r = true) :
    clausesHold soundFrameClauses (withZeroSound r) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  rw [c.congr (x := withZeroSound r) (y := r) (fun a ha => by
    have out := List.all_eq_true.mp (List.all_eq_true.mp soundFrame_disj_sound c hc) a ha
    simp only [Bool.not_eq_true'] at out
    exact withZeroSound_eq out)]
  exact List.all_eq_true.mp h c hc

private def trivialDemo : DemoP := ⟨fun _ => true, fun _ => true⟩

private theorem withZeroSound_inPlay {r : Ram} (hp : inPlay r = true) :
    inPlay (withZeroSound r) = true := by
  simpa [inPlay, withZeroSound_eq (a := 0x770) (by decide), withZeroSound_eq (a := 0x772) (by decide)] using hp

private theorem withZeroSound_okRam_inPlay {dp : DemoP} {r : Ram} (h : OkRamCore dp r)
    (hp : inPlay r = true) : OkRam trivialDemo (withZeroSound r) := by
  have sf := withZeroSound_frame h.1
  have hp' : d_play (withZeroSound r) = true := (OkInv.play_of (withZeroSound_inPlay hp)).1
  have hu : c_uploadMode (withZeroSound r) = true :=
    List.all_eq_true.mp sf ⟨cells_uploadMode, c_uploadMode, c_uploadMode_congr⟩ (by simp [soundFrameClauses])
  have hnt : d_titleCopy (withZeroSound r) = false := by
    by_cases e : rd (withZeroSound r) 1907 = 5
    · simp [c_uploadMode, hp', e] at hu
    · simp [d_titleCopy, e]
  exact okRam_iff_soundFrame.mpr ⟨sf, withZeroSound_c_sound r, withZeroSound_soundBytes r,
    by simp [c_titleWalk, hnt], by simp [c_demoT, trivialDemo]⟩

/-- Every `OkInv` and `OkBuf` invariant holds under `OkRamCore`. -/
theorem core_sound {dp : DemoP} {r : Ram} (h : OkRamCore dp r) : spec_sound.P r := h.2.1

theorem core_ctlInv {dp : DemoP} {r : Ram} (h : OkRamCore dp r) : spec_ctlInv.P r := by
  have h778 : c_ctrl778 r = true :=
    core_clause h (cl := ⟨cells_ctrl778, c_ctrl778, c_ctrl778_congr⟩) (by simp [soundFrameClauses])
  have h779 : c_mask779 r = true :=
    core_clause h (cl := ⟨cells_mask779, c_mask779, c_mask779_congr⟩) (by simp [soundFrameClauses])
  simp only [c_ctrl778, c_mask779, rd, u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod] at h778 h779
  refine ⟨[], by simp [Spec.alts, spec_ctlInv], ?_⟩
  simp only [spec_ctlInv, List.append_nil, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  exact ⟨(OkInv.b778 _ h778).1, OkInv.b779 _ h779⟩

theorem core_nmi778 {dp : DemoP} {r : Ram} (h : OkRamCore dp r) : r 0x778 < 0x80 :=
  lt80_of_ctl ((ctl_P_iff _).mp (core_ctlInv h))

theorem core_i0E {dp : DemoP} {r : Ram} (h : OkRamCore dp r) : r 0x0E ≤ 12 := by
  have hb : c_base r = true :=
    core_clause h (cl := ⟨cells_base, c_base, c_base_congr⟩) (by simp [soundFrameClauses])
  simp only [c_base, Bool.and_eq_true, rd, u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod, and_assoc] at hb
  obtain ⟨-, -, -, -, -, -, -, -, -, h14, -⟩ := hb
  exact UInt8.le_iff_toNat_le.mpr (OkInv.byte_le (n := 12) h14)

theorem core_timerInv {dp : DemoP} {r : Ram} (h : OkRamCore dp r) : spec_timerInv.P r := by
  have hd : c_digits r = true :=
    core_clause h (cl := ⟨cells_digits, c_digits, c_digits_congr⟩) (by simp [soundFrameClauses])
  simp only [c_digits, allR, List.all_eq_true, List.mem_range] at hd
  have h3 := hd 3 (by decide)
  have h4 := hd 4 (by decide)
  simp [rd, u32] at h3 h4
  refine ⟨[], by simp [Spec.alts, spec_timerInv], ?_⟩
  simp [spec_timerInv, Abs.VS.mem]
  exact ⟨UInt8.toNat_inj.mp h3, UInt8.toNat_inj.mp h4⟩

private theorem spec_from_zeroSound {T : Spec} {r : Ram}
    (disj : T.cells.all (fun a => !cells_sound.contains a) = true)
    (h : T.P (withZeroSound r)) : T.P r :=
  T.P_congr (fun a ha => by
    have o := List.all_eq_true.mp disj a ha
    simp only [Bool.not_eq_true'] at o
    exact (withZeroSound_eq o).symm) h

theorem core_sel {dp : DemoP} {r : Ram} (h : OkRamCore dp r) (hp : inPlay r = true) : Sel r := by
  have s := OkInv.ok_sel (withZeroSound_okRam_inPlay h hp) (withZeroSound_inPlay hp)
  simpa [Sel, withZeroSound_eq (a := 0x773) (by decide)] using s

private theorem zeroSound_buf_eq (r : Ram) {a : UInt16} (h1 : 0x300 ≤ a.toNat) (h2 : a.toNat ≤ 0x37F) :
    r a = withZeroSound r a := by
  have all : ((List.range 0x80).all fun i => !cells_sound.contains (0x300 + i).toUInt16) = true := by
    native_decide
  have hi := List.all_eq_true.mp all (a.toNat - 0x300) (List.mem_range.mpr (by omega))
  simp only [Bool.not_eq_true'] at hi
  have heq : (0x300 + (a.toNat - 0x300)).toUInt16 = a := by
    apply UInt16.toNat_inj.mp
    simp [Nat.toUInt16]; omega
  rw [heq] at hi
  exact (withZeroSound_eq hi).symm

theorem core_committed {dp : DemoP} {r : Ram} (h : OkRamCore dp r) (hp : inPlay r = true) :
    Committed 52 33 r := by
  obtain ⟨⟨c1, l1⟩, n, c2, l2, cnt⟩ := OkInv.ok_committed (withZeroSound_okRam_inPlay h hp) (withZeroSound_inPlay hp)
  have e300 : r 0x300 = withZeroSound r 0x300 := zeroSound_buf_eq r (by decide) (by decide)
  have e340 : r 0x340 = withZeroSound r 0x340 := zeroSound_buf_eq r (by decide) (by decide)
  refine ⟨⟨?_, by rw [e300]; exact l1⟩, n, ?_, l2, by rw [e340]; exact cnt⟩
  · rw [e300]
    exact Reader.chain_congr c1 fun j _ hj => by
      have hn : ((0x301 : UInt16) + j.toUInt16).toNat = 0x301 + j := by simp [UInt16.toNat_add]; omega
      exact zeroSound_buf_eq r (by rw [hn]; omega) (by rw [hn]; omega)
  · exact Reader.chain_congr c2 fun j _ hj => by
      have hn : ((0x341 : UInt16) + j.toUInt16).toNat = 0x341 + j := by simp [UInt16.toNat_add]; omega
      exact zeroSound_buf_eq r (by rw [hn]; omega) (by rw [hn]; omega)

theorem core_bufP {dp : DemoP} {r : Ram} (h : OkRamCore dp r) (hp : inPlay r = true) :
    Committed 52 33 r ∧ Sel r := ⟨core_committed h hp, core_sel h hp⟩

theorem core_shufInv {dp : DemoP} {r : Ram} (h : OkRamCore dp r) (hp : inPlay r = true) :
    spec_shufInv.P r :=
  spec_from_zeroSound (by native_decide) (OkInv.ok_shufInv (withZeroSound_okRam_inPlay h hp) (withZeroSound_inPlay hp))

theorem core_bgcInv {dp : DemoP} {r : Ram} (h : OkRamCore dp r) (hp : inPlay r = true) :
    spec_bgcInv.P r :=
  spec_from_zeroSound (by native_decide) (OkInv.ok_bgcInv (withZeroSound_okRam_inPlay h hp) (withZeroSound_inPlay hp))

theorem core_whirl {dp : DemoP} {r : Ram} (h : OkRamCore dp r) (hp : inPlay r = true) :
    spec_whirl.P r :=
  spec_from_zeroSound (by native_decide) (OkInv.ok_whirl (withZeroSound_okRam_inPlay h hp) (withZeroSound_inPlay hp))

theorem core_cannons {dp : DemoP} {r : Ram} (h : OkRamCore dp r) (hp : inPlay r = true) :
    spec_cannons.P r :=
  spec_from_zeroSound (by native_decide) (OkInv.ok_cannons (withZeroSound_okRam_inPlay h hp) (withZeroSound_inPlay hp))

theorem core_6E4 {dp : DemoP} {r : Ram} (h : OkRamCore dp r) (hp : inPlay r = true) :
    r 0x6E4 = 4 := by
  have e := OkInv.ok_6E4 (withZeroSound_okRam_inPlay h hp) (withZeroSound_inPlay hp)
  rwa [withZeroSound_eq (a := 0x6E4) (by decide)] at e

/-- Entry predicate with `OkRamCore` in place of `OkRam`. -/
structure HandlerEntryOkCore (c : Plan.Core) : Prop where
  code : Smb.Abs.Code Smb.Sim.romB c.p
  bad : c.p.bad = false
  entryRegs : okEntryB (entryRegsOf c) c.p.ram = true
  okRam : OkRamCore bootDemo c.p.ram
  saved : Smb.Sim.ChainCase.SavedFrame c.p.ram

theorem handlerEntryOkCore_of_handlerEntryOk {c : Plan.Core} (h : HandlerEntryOk c) :
    HandlerEntryOkCore c :=
  ⟨h.code, h.bad, h.ok.1, okRamCore_of_okRam h.ok.2, h.saved⟩

theorem start_handlerEntryOkCore {c : Plan.Core} (hs : Start c) : HandlerEntryOkCore c :=
  handlerEntryOkCore_of_handlerEntryOk (start_handlerEntryOk hs)

theorem initial_core_ok {c : Plan.Core} (hs : Start c) :
    HandlerEntryOkCore c ∧ ∃ g, Smb.Model.Game.Abs c g ∧ Smb.Model.Game.Init g :=
  ⟨start_handlerEntryOkCore hs, Smb.Model.Game.initial_description hs⟩

#print axioms okRam_iff_core_and_sound
#print axioms core_committed
#print axioms initial_core_ok
end Smb.Sim.Leaf.Ok
