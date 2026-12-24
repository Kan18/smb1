import Smb.Hardware.FixHyp
import Smb.Hardware.ClockHyp

/-!
# `HPro`, `HRead`, `HWait`, `HEntry`

Each fixed instruction is run on the trace (`FixHyp.run_*`): its cycle kinds are known, all
calm (no read of `$2002`, no write of PPU register 0 or of the DMA port) but the last of the
two `sta $2000` and of `lda $2002`. The view is then followed cycle by cycle (`FixTV`), and the
frame position by `Clock`.
-/
namespace Smb.Hardware.FixProof
open Smb Ppu BodyRun FixRun FixTV FixHyp

theorem u32le {a b : UInt32} : a ≤ b ↔ a.toNat ≤ b.toNat := UInt32.le_iff_toNat_le
theorem u32eq {a b : UInt32} : a = b ↔ a.toNat = b.toNat := UInt32.toNat_inj.symm

theorem startT {o : Obs} {PC : UInt16} (ok : PpuOk o.w.nes) (hp : o.w.nes.prg = Smb.prg)
    (hd : o.w.nes.dmaPending = false) (hdd : o.w.nes.dead = 0) (hpc : o.w.nes.pc = PC) :
    Tr (tv o.w.nes) [] ⟨PC, o.w.nes.a, o.w.nes.x, o.w.nes.y, o.w.nes.s, o.w.nes.p⟩ o.hij o :=
  ⟨ok, Chain.nil _, by show (⟨o.w.nes.pc, o.w.nes.a, o.w.nes.x, o.w.nes.y, o.w.nes.s, o.w.nes.p⟩ : Regs) = _; rw [hpc],
    rfl, hp, hd, hdd⟩

theorem regs_pc (s : NES) : (Bus.regs s).pc = s.pc := rfl

theorem c7_iff (s : NES) : c7 s = true ↔ s.ctrl &&& 0x80 ≠ 0 := by simp [c7]
theorem c7_iff' (s : NES) : c7 s = false ↔ s.ctrl &&& 0x80 = 0 := by simp [c7]

syntax "calm_tac" : tactic
macro_rules
  | `(tactic| calm_tac) => `(tactic| repeat (first
      | exact calm_nil
      | refine calm_cons ?_ ?_
      | exact Calm.read _ (stack_rd _)
      | exact Calm.write _ _ (stack_wr _)
      | exact Calm.read _ (by unfold NotRd2; decide)
      | exact Calm.write _ _ (by unfold NotWr; decide)))

/-! ## The prologue -/

theorem pp_of_pro {s : NES} (i : Nat) (hi : i < 5) (h : ProOk i s) (ok : PpuOk s) :
    Pp (UInt32.ofNat (2500 + 12 * i)) (tv s) := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, _⟩ := h
  obtain ⟨b1, b2, _, b4⟩ := all_holds.bounds s ok
  have e : (UInt32.ofNat (2500 + 12 * i)).toNat = 2500 + 12 * i := by
    rw [UInt32.toNat_ofNat']; omega
  refine ⟨⟨h1, h2, (c7_iff s).mp h3, h4, h8, h9, h11, ?_, ?_, ?_, b2⟩, h5⟩
  · show (342 : UInt32) ≤ s.fpos; rw [u32le]; exact h6
  · show s.fpos ≤ _; rw [u32le, e]; exact h7
  · show s.suppressVbl = false
    cases hs : s.suppressVbl
    · rfl
    · have := b4 hs; unfold fp at h6; rw [this] at h6; simp at h6

theorem pro_of {s : NES} {B : UInt32} (i : Nat) (hpc : s.pc = proPC i) (h : Pp B (tv s))
    (hB : B.toNat ≤ 2500 + 12 * i) (hp : s.prg = Smb.prg) (ha : i = 4 → s.a &&& 0x80 = 0) : ProOk i s := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩, h12⟩ := h
  refine ⟨hpc, h1, h2, (c7_iff s).mpr h3, h4, h12, ?_, ?_, h5, h6, hp, h7, ha⟩
  · have : (342 : UInt32) ≤ s.fpos := h8
    rw [u32le] at this; exact this
  · have : s.fpos ≤ B := h9
    rw [u32le] at this; unfold fp; omega

/-- Calm cycles in the prologue. -/
theorem pp_chain {f : UInt32} {v v' : TV} {L : List Kind} (hL : ∀ k ∈ L, Calm k) (hc : Chain L v v')
    (h : Pp f v) (hf : f.toNat ≤ 2548) (hn : L.length ≤ 4) :
    ∃ B', B'.toNat ≤ f.toNat + 3 * L.length ∧ Pp B' v' := by
  obtain ⟨B', e, h'⟩ := chainI (I := Pp) 7000 (by decide) pp_step L f v v' hL hc h
    (by have : (7000 : UInt32).toNat = 7000 := rfl; omega)
  exact ⟨B', by omega, h'⟩

theorem hPro : HPro := by
  intro o i hi hR hP
  have ok := PpuReach.reach_ok hR
  have hpp := pp_of_pro i hi hP ok
  have hf : (UInt32.ofNat (2500 + 12 * i)).toNat = 2500 + 12 * i := by
    rw [UInt32.toNat_ofNat']; omega
  obtain ⟨hpc, _, _, _, _, _, _, _, hd, hdd, hp, _, ha⟩ := hP
  have go : ∀ (PC : UInt16), o.w.nes.pc = PC →
      Tr (tv o.w.nes) [] ⟨PC, o.w.nes.a, o.w.nes.x, o.w.nes.y, o.w.nes.s, o.w.nes.p⟩ o.hij o :=
    fun PC e => startT ok hp hd hdd e
  match i, hi with
  | 0, _ =>
    obtain ⟨r, hr, _, hc, hreg, hh, hp', _, _⟩ := (run_8082 (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    obtain ⟨B', hB, hq⟩ := pp_chain (by calm_tac) hc hpp (by omega) (by simp)
    simp only [List.length_cons, List.length_nil] at hB
    have hpc' : (TapeSim.stepQ.run o).2.w.nes.pc = proPC 1 := (congrArg Regs.pc hreg).trans (by rw [hr]; decide)
    exact ⟨hq.2, hh, hq.1.2.2.2.2.2.2.1, fun _ => pro_of 1 hpc' hq (by omega) hp' (fun h => absurd h (by decide)), fun h => absurd h (by decide)⟩
  | 1, _ =>
    obtain ⟨r, hr, _, hc, hreg, hh, hp', _, _⟩ := (run_8085 (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    obtain ⟨B', hB, hq⟩ := pp_chain (by calm_tac) hc hpp (by omega) (by simp)
    simp only [List.length_cons, List.length_nil] at hB
    have hpc' : (TapeSim.stepQ.run o).2.w.nes.pc = proPC 2 := (congrArg Regs.pc hreg).trans (by rw [hr]; decide)
    exact ⟨hq.2, hh, hq.1.2.2.2.2.2.2.1, fun _ => pro_of 2 hpc' hq (by omega) hp' (fun h => absurd h (by decide)), fun h => absurd h (by decide)⟩
  | 2, _ =>
    obtain ⟨r, hr, _, hc, hreg, hh, hp', _, _⟩ := (run_8087 (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    obtain ⟨B', hB, hq⟩ := pp_chain (by calm_tac) hc hpp (by omega) (by simp)
    simp only [List.length_cons, List.length_nil] at hB
    have hpc' : (TapeSim.stepQ.run o).2.w.nes.pc = proPC 3 := (congrArg Regs.pc hreg).trans (by rw [hr]; decide)
    exact ⟨hq.2, hh, hq.1.2.2.2.2.2.2.1, fun _ => pro_of 3 hpc' hq (by omega) hp' (fun h => absurd h (by decide)), fun h => absurd h (by decide)⟩
  | 3, _ =>
    obtain ⟨r, ⟨hr, hra⟩, _, hc, hreg, hh, hp', _, _⟩ :=
      (run_808a (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    obtain ⟨B', hB, hq⟩ := pp_chain (by calm_tac) hc hpp (by omega) (by simp)
    simp only [List.length_cons, List.length_nil] at hB
    have hpc' : (TapeSim.stepQ.run o).2.w.nes.pc = proPC 4 := (congrArg Regs.pc hreg).trans (by rw [hr]; decide)
    have ha' : (TapeSim.stepQ.run o).2.w.nes.a &&& 0x80 = 0 := by rw [show (TapeSim.stepQ.run o).2.w.nes.a = r.a from congrArg Regs.a hreg]; exact hra
    exact ⟨hq.2, hh, hq.1.2.2.2.2.2.2.1, fun _ => pro_of 4 hpc' hq (by omega) hp' (fun _ => ha'), fun h => absurd h (by decide)⟩
  | 4, _ =>
    obtain ⟨r, _, _, hc, hreg, hh, hp', _, _⟩ := (run_808c (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    have hc' : Chain ([.read 32908, .read 32909, .read 32910] ++ [.write 8192 o.w.nes.a]) (tv o.w.nes)
        (tv (TapeSim.stepQ.run o).2.w.nes) := hc
    obtain ⟨vm, c1, c2⟩ := snoc_inv hc'
    obtain ⟨B', hB, hq⟩ := pp_chain (by calm_tac) c1 hpp (by omega) (by simp)
    simp only [List.length_cons, List.length_nil] at hB
    have hB7 : B' ≤ 7000 := by rw [u32le]; have : (7000 : UInt32).toNat = 7000 := rfl; omega
    obtain ⟨e1, e2, e3, e4, _, e6⟩ := lift (Q := fun v' => v'.ctrl &&& 0x80 = 0 ∧ v'.nmiPending = false ∧
      v'.nmiPolled = false ∧ v'.dead = 0 ∧ v'.dmaPending = false ∧ v'.frameDone = false)
      (pv_ctrl B' o.w.nes.a (ha rfl) hB7 vm hq.1) c2
    exact ⟨e3, hh, e6, fun h => absurd h (by decide), fun _ => ⟨(c7_iff' _).mpr e1, e2, e4, hp', e3⟩⟩

/-! ## Shared facts -/

theorem kc0 {s : NES} (ok : PpuOk s) (hf : s.frameDone = false) : Clock.KC (tv s) 0 (tv s) := by
  obtain ⟨_, E, _, h2, h3⟩ := Clock.start ok hf
  have : E = 0 := by simp only at h2; omega
  subst this; exact h3 (by simp)

/-- After a short chain from a frame's inside, a state with `vbl` set has not ended the frame. -/
theorem noEnd {v0 v : TV} {E : Nat} (h : Clock.KC v0 E v) (hE : 3 * E < 342) (hv : v.vbl = true → 342 ≤ v.fpos)
    (hvb : v.vbl = true) : v.frameDone = false := by
  cases hfd : v.frameDone
  · rfl
  · have a := (h.2.2.2 hfd).1
    have b := hv hvb
    rw [u32le] at b; have : (342 : UInt32).toNat = 342 := rfl; omega

theorem noCtrl_dma {l : List Kind} {pg : UInt8} (h : ∀ k ∈ l, DmaKind 0x8178 pg k) : ∀ k ∈ l, NoCtrl k :=
  fun k hk => dma_noCtrl (h k hk)

theorem noCtrl_app {l1 l2 : List Kind} (h1 : ∀ k ∈ l1, NoCtrl k) (h2 : ∀ k ∈ l2, NoCtrl k) :
    ∀ k ∈ l1 ++ l2, NoCtrl k := by
  intro k hk; rcases List.mem_append.mp hk with e | e
  · exact h1 k e
  · exact h2 k e

/-! ## The tail's `lda $2002` -/

theorem hRead : HRead := by
  intro o hR hf hB hpc
  have ok := PpuReach.reach_ok hR
  obtain ⟨hc7, hpend, hdd, hp, _⟩ := hB
  obtain ⟨b1, b2, _, b4⟩ := all_holds.bounds _ ok
  have hRv : Rv (tv o.w.nes) := ⟨(c7_iff' _).mp hc7, hpend, hdd, b4, b2⟩
  have hT : TrD (tv o.w.nes) ⟨0x8178, o.w.nes.a, o.w.nes.x, o.w.nes.y, o.w.nes.s, o.w.nes.p⟩ o.hij o :=
    ⟨ok, rfl, by show (⟨o.w.nes.pc, o.w.nes.a, o.w.nes.x, o.w.nes.y, o.w.nes.s, o.w.nes.p⟩ : Regs) = _; rw [hpc],
      rfl, hp, hdd⟩
  obtain ⟨v0, l, r, hv0, hl, hlen, hr, ok', hc, hreg, hh, hp', hd', hdd'⟩ := (run_8178 (h := o.hij) _ _ _ _ _).h o hT
  have hRv0 : Rv v0 := by rcases hv0 with rfl | rfl <;> exact hRv
  have hk0 : Clock.KC (tv o.w.nes) 0 v0 := by rcases hv0 with rfl | rfl <;> exact kc0 ok hf
  have hk := Clock.chain hk0 hc (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hk
  rw [show l ++ [Kind.read 33145, .read 33146, .read 8194] = (l ++ [.read 33145, .read 33146]) ++ [.read 8194] by simp] at hc
  obtain ⟨vm, c1, c2⟩ := snoc_inv hc
  have hm : Rv vm := chainK (K := NoCtrl) (fun k v v' hk h hc => rv_step 0 k v v' hk (by decide) h hc) _ _ _
    (noCtrl_app (noCtrl_dma hl) (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> exact .read _)) c1 hRv0
  obtain ⟨⟨e1, e2, e3, _, _⟩, e6, e7⟩ := rv_end (.read _) hm c2
  have e8 := lift (Q := fun v' => v'.vbl = true → v'.fpos = 342) (rv_2002 vm hm) c2
  dsimp only
  have hpq : (TapeSim.stepQ.run o).2.w.nes.pc = 0x817B := (congrArg Regs.pc hreg).trans hr
  have f342 : (TapeSim.stepQ.run o).2.w.nes.vbl = true → fp (TapeSim.stepQ.run o).2.w.nes = 342 := fun h => by unfold fp; exact congrArg UInt32.toNat (e8 h)
  refine ⟨e6, hh, ⟨hd', hdd', hp', fun _ => ⟨(c7_iff' _).mpr e1, e2, e7⟩, fun h => absurd h (by decide),
    fun h => Bool.noConfusion (h.symm.trans e2), fun h => by rw [f342 h]; decide, e6, fun h => Bool.noConfusion (h.symm.trans e7),
    fun h => Bool.noConfusion (h.symm.trans e2), fun h _ => by rw [f342 h]; decide, fun h => absurd h (by decide)⟩,
    hpq, fun hv => ?_⟩
  cases hfd : (TapeSim.stepQ.run o).2.w.nes.frameDone
  · left
    have a := (hk.2.2.1 hfd).1
    have b := f342 hv
    unfold fp at b ⊢; simp only [tv] at a; omega
  · right; rfl

/-! ## The wait -/

syntax "un_tac" : tactic
macro_rules
  | `(tactic| un_tac) => `(tactic| (simp only [u32le, u32eq, UInt32.reduceToNat, fp] at *; omega))

theorem w0_of {s : NES} {p : Nat} (hp : p < 3) (h : WaitF p s) (ok : PpuOk s) :
    W0' (UInt32.ofNat (2000 + 12 * p)) (tv s) := by
  obtain ⟨h1, h2, _, h4, _, _, _, h8, _, _, h11, _⟩ := h
  obtain ⟨_, b2, b3, b4⟩ := all_holds.bounds s ok
  obtain ⟨c, pn, ln⟩ := h4 hp
  have e : (UInt32.ofNat (2000 + 12 * p)).toNat = 2000 + 12 * p := by
    rw [UInt32.toNat_ofNat']; omega
  refine ⟨by rw [u32le, e]; show 342 ≤ _; omega, h1, h2, (c7_iff' s).mp c, pn, ln, h8,
    fun hv => ⟨(b3 hv).1, ?_⟩, b4, b2⟩
  have := h11 hv pn
  rw [if_pos hp] at this
  show s.fpos ≤ _
  rw [u32le, e]; exact this

theorem wv_of {s : NES} {p : Nat} (hp : 3 ≤ p) (h : WaitF p s) (ok : PpuOk s) : Wv' 2400 (tv s) := by
  obtain ⟨h1, h2, _, _, h5, h6, h7, h8, h9, h10, h11, _⟩ := h
  obtain ⟨_, b2, b3, b4⟩ := all_holds.bounds s ok
  refine ⟨by decide, h1, h2, (c7_iff s).mp (h5 hp).1, b4, b2, fun hv => (b3 hv).1, h9,
    fun hpol => (by rw [show s.nmiPolled = true from hpol] at h8; cases h8), fun hv hn => ?_,
    fun hpn => ⟨h6 hpn, h10 hpn, ?_⟩, fun hpn _ => ?_⟩
  · have a := h11 hv hn; rw [if_neg (by omega)] at a
    have b := (b3 hv).1
    show s.fpos = 342; un_tac
  · have a := h7 (h6 hpn); show s.fpos ≤ 2400; un_tac
  · have a := h7 (h6 hpn); show s.fpos ≤ 2400; un_tac

theorem waitF_w0 {s : NES} {p : Nat} {B : UInt32} (hp : p < 3) (h : W0' B (tv s)) (hB : B.toNat ≤ 2000 + 12 * p)
    (hpr : s.prg = prg) (ha : p = 2 → s.a &&& 0x80 ≠ 0) : WaitF p s := by
  obtain ⟨_, d1, d2, d3, d4, d5, d6, d7, _, _⟩ := h
  refine ⟨d1, d2, hpr, fun _ => ⟨(c7_iff' s).mpr d3, d4, d5⟩, fun h => absurd h (by omega),
    fun hn => Bool.noConfusion (hn.symm.trans d4), fun hv => ?_, d6,
    fun hl => Bool.noConfusion (hl.symm.trans d5), fun hn => Bool.noConfusion (hn.symm.trans d4),
    fun hv _ => ?_, ha⟩
  · have a := (d7 hv).2; change s.fpos ≤ B at a; un_tac
  · rw [if_pos hp]; have a := (d7 hv).2; change s.fpos ≤ B at a; un_tac

theorem waitF_wv {s : NES} {p : Nat} {B : UInt32} (hp : 3 ≤ p) (h : Wv B (tv s)) (hpol : s.nmiPolled = false)
    (hpr : s.prg = prg) : WaitF p s := by
  obtain ⟨d1, d2, d3, _, _, _, d7, _, d9, d10, d11⟩ := h
  refine ⟨d1, d2, hpr, fun h => absurd h (by omega), fun _ => ⟨(c7_iff s).mpr d3, fun _ => ?_⟩,
    fun hn => (d10 hn).1, fun hv => ?_, hpol, d7, fun hn => (d10 hn).2.1, fun hv hn => ?_,
    fun h => absurd h (by omega)⟩
  · cases hl : s.nmiLine
    · exact Or.inr rfl
    · exact Or.inl (d7 hl)
  · cases hn : s.nmiPending
    · have a := d9 hv hn; change s.fpos = 342 at a; un_tac
    · have a := d11 hn hpol; change s.fpos ≤ 2400 at a; un_tac
  · rw [if_neg (by omega)]; have a := d9 hv hn; change s.fpos = 342 at a; un_tac

theorem w0_chain {B : UInt32} {v v' : TV} {L : List Kind} (hL : ∀ k ∈ L, Calm k) (hc : Chain L v v')
    (h : W0' B v) (hB : B.toNat ≤ 2100) (hn : L.length ≤ 6) :
    ∃ B', B'.toNat ≤ B.toNat + 3 * L.length ∧ W0' B' v' := by
  obtain ⟨B', e, h'⟩ := chainI (I := W0') 7000 (by decide) w0_step L B v v' hL hc h
    (by have : (7000 : UInt32).toNat = 7000 := rfl; omega)
  exact ⟨B', by omega, h'⟩

theorem wv_chain {B : UInt32} {v v' : TV} {L : List Kind} (hL : ∀ k ∈ L, Calm k) (hc : Chain L v v')
    (h : Wv' B v) (hB : B.toNat ≤ 2500) (hn : L.length ≤ 6) :
    ∃ B', B'.toNat ≤ B.toNat + 3 * L.length ∧ Wv' B' v' := by
  obtain ⟨B', e, h'⟩ := chainI (I := Wv') 7000 (by decide) wv_step L B v v' hL hc h
    (by have : (7000 : UInt32).toNat = 7000 := rfl; omega)
  exact ⟨B', by omega, h'⟩

/-- `rti` or the idle `jmp`, after the store. -/
theorem waitV (o : Obs) (p : Nat) (hp3 : 3 ≤ p) (hp4 : p ≤ 4) (hR : Reach o.w.nes) (hf : o.w.nes.frameDone = false)
    (hW : WaitF p o.w.nes) (hpc : o.w.nes.pc = waitPC p) :
    ∃ (B' : UInt32) (E : Nat), B'.toNat ≤ 2418 ∧ E ≤ 6 ∧ Wv' B' (tv (TapeSim.stepQ.run o).2.w.nes) ∧
      Clock.KC (tv o.w.nes) E (tv (TapeSim.stepQ.run o).2.w.nes) ∧ PpuOk (TapeSim.stepQ.run o).2.w.nes ∧
      (TapeSim.stepQ.run o).2.w.nes.prg = prg ∧ (TapeSim.stepQ.run o).2.w.nes.dmaPending = false ∧
      (TapeSim.stepQ.run o).2.w.nes.dead = 0 ∧ (TapeSim.stepQ.run o).2.hij = o.hij ∧
      (p = 4 → (TapeSim.stepQ.run o).2.w.nes.pc = waitPC 4) := by
  have ok := PpuReach.reach_ok hR
  have hv := wv_of hp3 hW ok
  obtain ⟨hd, hdd, hp, _⟩ := hW
  have k0 := kc0 ok hf
  have go : ∀ (PC : UInt16), o.w.nes.pc = PC →
      Tr (tv o.w.nes) [] ⟨PC, o.w.nes.a, o.w.nes.x, o.w.nes.y, o.w.nes.s, o.w.nes.p⟩ o.hij o :=
    fun PC e => startT ok hp hd hdd e
  have h2400 : (2400 : UInt32).toNat = 2400 := rfl
  match p, hp3, hp4 with
  | 3, _, _ =>
    obtain ⟨r, _, ok', hc, _, hh, hp', hd', hdd'⟩ := (run_8181 (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    obtain ⟨B', hB, hq⟩ := wv_chain (by calm_tac) hc hv (by omega) (by simp)
    have hk := Clock.chain k0 hc (by simp)
    simp only [List.length_cons, List.length_nil] at hB hk
    exact ⟨B', _, by omega, by omega, hq, hk, ok', hp', hd', hdd', hh, fun h => absurd h (by decide)⟩
  | 4, _, _ =>
    obtain ⟨r, hr, ok', hc, hreg, hh, hp', hd', hdd'⟩ := (run_8057 (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    obtain ⟨B', hB, hq⟩ := wv_chain (by calm_tac) hc hv (by omega) (by simp)
    have hk := Clock.chain k0 hc (by simp)
    simp only [List.length_cons, List.length_nil] at hB hk
    exact ⟨B', _, by omega, by omega, hq, hk, ok', hp', hd', hdd', hh,
      fun _ => (congrArg Regs.pc hreg).trans (by rw [hr]; decide)⟩

theorem hWait : HWait := by
  intro o p hR hf hp4 hW hpc
  dsimp only
  have ok := PpuReach.reach_ok hR
  by_cases hp3 : 3 ≤ p
  · obtain ⟨B', E, _, _, hq, _, _, hp', _, _, hh, hpc'⟩ := waitV o p hp3 hp4 hR hf hW hpc
    refine ⟨hh, fun h => absurd h (by omega), fun hpol => ⟨waitF_wv (by omega) hq.2 hpol hp', fun hne => ?_⟩⟩
    have : p = 4 := by omega
    subst this; exact hpc' rfl
  have hw := w0_of (by omega) hW ok
  have hpa := hW.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hd, hdd, hp, _⟩ := hW
  have go : ∀ (PC : UInt16), o.w.nes.pc = PC →
      Tr (tv o.w.nes) [] ⟨PC, o.w.nes.a, o.w.nes.x, o.w.nes.y, o.w.nes.s, o.w.nes.p⟩ o.hij o :=
    fun PC e => startT ok hp hd hdd e
  match p, hp3 with
  | n + 3, h => exact absurd (by omega) h
  | 0, _ =>
    obtain ⟨r, hr, _, hc, hreg, hh, hp', _, _⟩ := (run_817b (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    obtain ⟨B', hB, hq⟩ := w0_chain (by calm_tac) hc hw (by rw [UInt32.toNat_ofNat']; omega) (by simp)
    rw [UInt32.toNat_ofNat'] at hB
    simp only [List.length_cons, List.length_nil] at hB
    exact ⟨hh, fun _ => hq.2.2.2.2.2.2.1, fun _ => ⟨waitF_w0 (p := 1) (by omega) hq (by omega) hp' (fun h => absurd h (by decide)),
      fun _ => (congrArg Regs.pc hreg).trans (by rw [hr]; decide)⟩⟩
  | 1, _ =>
    obtain ⟨r, ⟨hr, hra⟩, _, hc, hreg, hh, hp', _, _⟩ := (run_817c (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    obtain ⟨B', hB, hq⟩ := w0_chain (by calm_tac) hc hw (by rw [UInt32.toNat_ofNat']; omega) (by simp)
    rw [UInt32.toNat_ofNat'] at hB
    simp only [List.length_cons, List.length_nil] at hB
    have ha' : (TapeSim.stepQ.run o).2.w.nes.a &&& 0x80 ≠ 0 := by
      rw [show (TapeSim.stepQ.run o).2.w.nes.a = r.a from congrArg Regs.a hreg]; exact hra
    exact ⟨hh, fun _ => hq.2.2.2.2.2.2.1, fun _ => ⟨waitF_w0 (p := 2) (by omega) hq (by omega) hp' (fun _ => ha'),
      fun _ => (congrArg Regs.pc hreg).trans (by rw [hr]; decide)⟩⟩
  | 2, _ =>
    obtain ⟨r, hr, _, hc, hreg, hh, hp', _, _⟩ := (run_817e (v0 := tv o.w.nes) (h := o.hij) [] _ _ _ _ _).h o (go _ hpc)
    simp only [List.nil_append] at hc
    have hc' : Chain ([.read 33150, .read 33151, .read 33152] ++ [.write 8192 o.w.nes.a]) (tv o.w.nes)
        (tv (TapeSim.stepQ.run o).2.w.nes) := hc
    obtain ⟨vm, c1, c2⟩ := snoc_inv hc'
    obtain ⟨B', hB, hq⟩ := w0_chain (by calm_tac) c1 hw (by rw [UInt32.toNat_ofNat']; omega) (by simp)
    rw [UInt32.toNat_ofNat'] at hB
    simp only [List.length_cons, List.length_nil] at hB
    obtain ⟨e1, e2⟩ := lift (Q := fun v' => Wv (B' + 3) v' ∧ v'.nmiPolled = false)
      (w0_ctrl B' o.w.nes.a (hpa rfl) ⟨hq.1, by rw [u32le]; show _ ≤ 2397; omega⟩ vm hq.2) c2
    exact ⟨hh, fun _ => e2, fun hpol => ⟨waitF_wv (p := 3) (by omega) e1 hpol hp',
      fun _ => (congrArg Regs.pc hreg).trans (by rw [hr]; decide)⟩⟩

/-! ## The NMI -/

theorem hEntry : HEntry := by
  intro o p hR hf hp3 hp4 hW hpc
  dsimp only
  intro hqpc hpol
  obtain ⟨B', E, hB, hE, hq, hk, ok', hp', hd', hdd', _, _⟩ := waitV o p hp3 hp4 hR hf hW hpc
  have hpend : (TapeSim.stepQ.run o).2.w.nes.nmiPending = true := hq.2.2.2.2.2.2.2.2.1 hpol
  have hvb : (TapeSim.stepQ.run o).2.w.nes.vbl = true := (hq.2.2.2.2.2.2.2.2.2.2.1 hpend).1
  have hfq : (TapeSim.stepQ.run o).2.w.nes.frameDone = false :=
    noEnd hk (by omega) hq.2.2.2.2.2.2.1 hvb
  refine ⟨hfq, ?_⟩
  obtain ⟨v1, _, r, _, _, _, hc1, hr, ok2, hc2, hreg, _, hp2, hd2, hdd2⟩ :=
    (run_nmi (v0 := tv (TapeSim.stepQ.run o).2.w.nes) (h := (TapeSim.stepQ.run o).2.hij) [] _ _ _ _ _).h _
      (startT ok' hp' hd' hdd' hqpc)
  simp only [List.nil_append] at hc1
  obtain ⟨B2, e2, hw1⟩ := chainI (I := Wp) 7000 (by decide) wp_step _ B' _ _ (by calm_tac) hc1 ⟨hq, hpend⟩
    (by simp only [List.length_cons, List.length_nil]; have : (7000 : UInt32).toNat = 7000 := rfl; omega)
  simp only [List.length_cons, List.length_nil] at e2
  have hk1 := Clock.chain (kc0 ok' hfq) hc1 (by simp)
  have hf1 : v1.frameDone = false := noEnd hk1 (by simp) hw1.1.2.2.2.2.2.2.1 (hw1.1.2.2.2.2.2.2.2.2.2.2.1 hw1.2).1
  have hpv := wv_clear B2 (by rw [u32le]; show _ ≤ 7000; omega) v1 hw1.1.2 hw1.2 hf1
  have hc2' : Chain ([.write (256 ||| ((TapeSim.stepQ.run o).2.w.nes.s - 1 - 1).toUInt16) _, .read 65530] ++ [.read 65531])
      { v1 with nmiPending := false } (tv (CPU.nmi.run (TapeSim.stepQ.run o).2).2.w.nes) := hc2
  obtain ⟨vm, c1, c2⟩ := snoc_inv hc2'
  obtain ⟨B3, e3, hm⟩ := chainI (I := Pv) 7000 (by decide) pv_step _ B2 _ _ (by calm_tac) c1 hpv
    (by simp only [List.length_cons, List.length_nil]; have : (7000 : UInt32).toNat = 7000 := rfl; omega)
  simp only [List.length_cons, List.length_nil] at e3
  have hfin := lift (Q := fun v' => Pv (B3 + 3) v' ∧ v'.nmiPolled = false)
    (pv_read B3 65531 (by unfold NotRd2; decide) (by rw [u32le]; show _ ≤ 7000; omega) vm hm) c2
  have hpc2 : (CPU.nmi.run (TapeSim.stepQ.run o).2).2.w.nes.pc = proPC 0 := by
    rw [← regs_pc, hreg, hr]; decide
  have hB3 : (B3 + 3).toNat = B3.toNat + 3 := by rw [UInt32.toNat_add]; simp; omega
  exact pro_of 0 hpc2 hfin (by omega) hp2 (fun h => absurd h (by decide))

end Smb.Hardware.FixProof
