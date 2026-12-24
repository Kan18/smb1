import Smb.Sim.Leaf.Ok
import Smb.Sim.SpikeInv
/-!
# `Ok` implies parts of the play invariant

Each theorem: `OkRam dp r` (and, where the clause is guarded by play, `inPlay r`) gives one part of `InvP`.
The clause names are those of `Leaf/Ok.lean`. Proof pattern: take the
clause out of `okRamB`, read `rd c n` as the byte `c n`, and decide the byte facts.
-/
set_option linter.unusedSimpArgs false

namespace Smb.Sim.OkInv
open Smb.Sim.Leaf.Ok Smb.Sim Smb.Sim.Leaf

/-- The clauses used here, out of `OkRam`. -/
theorem okc {dp : DemoP} {c : Ram} (h : OkRam dp c) :
    c_base c = true ∧ c_active c = true ∧ c_noCannon c = true ∧ c_soundBytes c = true ∧ c_ctrl778 c = true ∧
      c_mask779 c = true ∧ c_uploadMode c = true ∧ c_player c = true ∧ c_hardMode c = true ∧
      c_digits c = true := by
  simp only [OkRam, okRamB, Bool.and_eq_true] at h; simp [h]

/-- `inPlay` in the invariant's terms. -/
theorem play_of {c : Ram} (h : inPlay c = true) : d_play c = true ∧ d_demo c = false ∧ d_mo c = 1 := by
  simp only [inPlay, Bool.and_eq_true, beq_iff_eq] at h
  have a : c (UInt16.ofNat 1904) = 1 := h.1
  have b : c (UInt16.ofNat 1906) = 3 := h.2
  simp only [d_play, d_demo, d_mo, Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod, a, b]
  decide

/-- A byte bound read through `Int` values. -/
theorem byte_le {v : UInt8} {n : Nat} (h : decide (((v.toNat : Nat) : Int) ≤ (n : Int)) = true) : v.toNat ≤ n := by
  have := of_decide_eq_true h; omega

/-- **`i0E`** (clause `base`), in every mode. -/
theorem ok_i0E {dp : DemoP} {c : Ram} (h : OkRam dp c) : c 0x0E ≤ 12 := by
  have hb := (okc h).1
  simp only [c_base, Bool.and_eq_true, Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod, and_assoc] at hb
  obtain ⟨-, -, -, -, -, -, -, -, -, h14, -⟩ := hb
  have := byte_le (n := 12) h14
  exact UInt8.le_iff_toNat_le.mpr this

/-- **timerInv** (clause `digits`: `$134`–`$139` = 0), in every mode. -/
theorem ok_timerInv {dp : DemoP} {c : Ram} (h : OkRam dp c) : spec_timerInv.P c := by
  have hd := (okc h).2.2.2.2.2.2.2.2.2
  simp only [c_digits, allR, List.all_eq_true, List.mem_range] at hd
  have h3 := hd 3 (by decide)
  have h4 := hd 4 (by decide)
  simp [Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32] at h3 h4
  refine ⟨[], by simp [Spec.alts, spec_timerInv], ?_⟩
  simp [spec_timerInv, Abs.VS.mem]
  exact ⟨UInt8.toNat_inj.mp h3, UInt8.toNat_inj.mp h4⟩

/-- A byte fact from all 256 values. -/
theorem u8_all {P : UInt8 → Prop} (h : ∀ i : Fin 256, P (UInt8.ofNat i.val)) (v : UInt8) : P v := by
  have := h ⟨v.toNat, v.toNat_lt⟩; simpa using this

/-- `ctrl778`'s byte test is `S778`. -/
theorem b778 (v : UInt8) : (band ((v.toNat : Nat) : Int) 16 != 0 && band ((v.toNat : Nat) : Int) 168 == 0) = true →
    S778.mem v = true ∧ v < 0x80 :=
  u8_all (P := fun v => (band ((v.toNat : Nat) : Int) 16 != 0 && band ((v.toNat : Nat) : Int) 168 == 0) = true →
    S778.mem v = true ∧ v < 0x80) (by native_decide) v

theorem b779 (v : UInt8) : ([(0 : Int), 6, 30].contains ((v.toNat : Nat) : Int)) = true → S779.mem v = true :=
  u8_all (P := fun v => ([(0 : Int), 6, 30].contains ((v.toNat : Nat) : Int)) = true → S779.mem v = true) (by native_decide) v

theorem ctrl778_of {dp : DemoP} {c : Ram} (h : OkRam dp c) : S778.mem (c 0x778) = true ∧ c 0x778 < 0x80 := by
  have hc := (okc h).2.2.2.2.1
  simp only [c_ctrl778, Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod] at hc
  exact b778 _ hc

/-- **nmi778** (clause `ctrl778`), in every mode. -/
theorem ok_nmi778 {dp : DemoP} {c : Ram} (h : OkRam dp c) : c 0x778 < 0x80 := (ctrl778_of h).2

/-- **ctlInv** (clauses `ctrl778`, `mask779`), in every mode. -/
theorem ok_ctlInv {dp : DemoP} {c : Ram} (h : OkRam dp c) : spec_ctlInv.P c := by
  have hm := (okc h).2.2.2.2.2.1
  simp only [c_mask779, Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod] at hm
  refine ⟨[], by simp [Spec.alts, spec_ctlInv], ?_⟩
  simp only [spec_ctlInv, List.append_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨(ctrl778_of h).1, b779 _ hm⟩

theorem bsel (v : UInt8) : ([(0 : Int), 6].contains ((v.toNat : Nat) : Int)) = true → v = 0 ∨ v = 6 :=
  u8_all (P := fun v => ([(0 : Int), 6].contains ((v.toNat : Nat) : Int)) = true → v = 0 ∨ v = 6) (by native_decide) v

/-- **sel** (clause `uploadMode`), in play. -/
theorem ok_sel {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : Sel c := by
  have hu := (okc h).2.2.2.2.2.2.1
  have q := play_of hp
  simp only [c_uploadMode, q.1, q.2.1, Bool.or_false, Bool.not_true, Bool.false_or] at hu
  simp only [Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod] at hu
  exact bsel _ hu

theorem ble1 (v : UInt8) : decide (((v.toNat : Nat) : Int) ≤ 1) = true → ([0, 1] : List UInt8).contains v = true :=
  u8_all (P := fun v => decide (((v.toNat : Nat) : Int) ≤ 1) = true → ([0, 1] : List UInt8).contains v = true) (by native_decide) v

theorem beq0 (v : UInt8) : (((v.toNat : Nat) : Int) == 0) = true → ([0] : List UInt8).contains v = true :=
  u8_all (P := fun v => (((v.toNat : Nat) : Int) == 0) = true → ([0] : List UInt8).contains v = true) (by native_decide) v

/-- The `active` clause in play. -/
theorem active_of {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) :
    d_area c = true ∧ (Smb.Sim.Leaf.Ok.rd c 920 == 0) = true ∧ decide (Smb.Sim.Leaf.Ok.rd c 1006 ≤ 1) = true := by
  have ha := (okc h).2.1
  have q := play_of hp
  simp only [c_active, q.1, q.2.1, Bool.or_false, Bool.not_true, Bool.false_or, Bool.and_eq_true] at ha
  exact ⟨ha.1.1.1.1.1.1, ha.1.1.1.1.1.2, ha.1.2⟩

/-- **bgcInv** (clauses `active`, `player`, `base`), in play. -/
theorem ok_bgcInv {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : spec_bgcInv.P c := by
  obtain ⟨-, h398, h3ee⟩ := active_of h hp
  have hpl := (okc h).2.2.2.2.2.2.2.1
  have hb := (okc h).1
  simp only [c_player, Bool.and_eq_true] at hpl
  have h753 := hpl.1
  simp only [c_base, Bool.and_eq_true] at hb
  have h754 := hb.1.1.1.1.1.1.1.1.2
  simp only [Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod] at h398 h3ee h753 h754
  refine ⟨[], by simp [Spec.alts, spec_bgcInv], ?_⟩
  simp only [spec_bgcInv, List.append_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨ble1 _ h3ee, ble1 _ h753, beq0 _ h398, ble1 _ h754⟩

theorem area_74E {c : Ram} (h : d_area c = true) : Smb.Sim.Leaf.Ok.rd c 1870 = 1 ∨ Smb.Sim.Leaf.Ok.rd c 1870 = 2 := by
  simp only [d_area, kAREA, lev, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

theorem b12 (v : UInt8) : (((v.toNat : Nat) : Int) = 1 ∨ ((v.toNat : Nat) : Int) = 2) → ([1, 2] : List UInt8).contains v = true :=
  u8_all (P := fun v => (((v.toNat : Nat) : Int) = 1 ∨ ((v.toNat : Nat) : Int) = 2) → ([1, 2] : List UInt8).contains v = true) (by native_decide) v

/-- **whirl** (clause `active`'s `area`), in play. -/
theorem ok_whirl {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : spec_whirl.P c := by
  have ha := area_74E (active_of h hp).1
  simp only [Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod] at ha
  refine ⟨[], by simp [Spec.alts, spec_whirl], ?_⟩
  simp only [spec_whirl, List.append_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact b12 _ ha

/-- `spec_cannons`'s case sets: `$00`–`$32` (0) and `$34`–`$FF` (1). -/
def sAB (k : Nat) : Abs.VS :=
  if k = 0 then .set ((List.range 51).map UInt8.ofNat) else .set ((List.range 204).map fun n => UInt8.ofNat (n + 52))

theorem cannons_cases : spec_cannons.cases =
    [[(0x016, sAB 0), (0x017, sAB 0), (0x018, sAB 0)],
     [(0x016, sAB 0), (0x017, sAB 0), (0x018, sAB 1)],
     [(0x016, sAB 0), (0x017, sAB 1), (0x018, sAB 0)],
     [(0x016, sAB 0), (0x017, sAB 1), (0x018, sAB 1)],
     [(0x016, sAB 1), (0x017, sAB 0), (0x018, sAB 0)],
     [(0x016, sAB 1), (0x017, sAB 0), (0x018, sAB 1)],
     [(0x016, sAB 1), (0x017, sAB 1), (0x018, sAB 0)],
     [(0x016, sAB 1), (0x017, sAB 1), (0x018, sAB 1)]] := by
  rfl

theorem bAB (v : UInt8) : ¬ v.toNat = 51 → (sAB 0).mem v = true ∨ (sAB 1).mem v = true :=
  u8_all (P := fun v => ¬ v.toNat = 51 → (sAB 0).mem v = true ∨ (sAB 1).mem v = true) (by native_decide) v

/-- **cannons** (clauses `noCannon`, `hardMode`, `active`'s `area`), in play. -/
theorem ok_cannons {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : spec_cannons.P c := by
  have h74 := area_74E (active_of h hp).1
  have hn := (okc h).2.2.1
  have hh := (okc h).2.2.2.2.2.2.2.2.1
  simp only [c_noCannon, allR, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hn
  obtain ⟨hz, hne⟩ := hn
  have z0 := hz 0 (by decide); have z1 := hz 1 (by decide); have z2 := hz 2 (by decide)
  have z3 := hz 3 (by decide); have z4 := hz 4 (by decide); have z5 := hz 5 (by decide)
  have n0 := hne 0 (by decide); have n1 := hne 1 (by decide); have n2 := hne 2 (by decide)
  simp [c_hardMode, Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32] at hh z0 z1 z2 z3 z4 z5 n0 n1 n2
  simp only [Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod] at h74
  have e0 : c 1131 = 0 := UInt8.toNat_inj.mp z0
  have e1 : c 1132 = 0 := UInt8.toNat_inj.mp z1
  have e2 : c 1133 = 0 := UInt8.toNat_inj.mp z2
  have e3 : c 1134 = 0 := UInt8.toNat_inj.mp z3
  have e4 : c 1135 = 0 := UInt8.toNat_inj.mp z4
  have e5 : c 1136 = 0 := UInt8.toNat_inj.mp z5
  have pre : ∀ x ∈ spec_cannons.pre, x.2.mem (c x.1) = true := by
    simp only [spec_cannons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨b12 _ h74, ?_, ?_, ?_, ?_, ?_, ?_, ble1 _ hh⟩ <;>
      simp [Abs.VS.mem, show (0x46B : UInt16) = 1131 from rfl, show (0x46C : UInt16) = 1132 from rfl,
        show (0x46D : UInt16) = 1133 from rfl, show (0x46E : UInt16) = 1134 from rfl,
        show (0x46F : UInt16) = 1135 from rfl, show (0x470 : UInt16) = 1136 from rfl, e0, e1, e2, e3, e4, e5]
  have k0 := bAB (c 22) (by omega)
  have k1 := bAB (c 23) (by omega)
  have k2 := bAB (c 24) (by omega)
  have fin : ∀ i j k : Nat, (sAB i).mem (c 0x16) = true → (sAB j).mem (c 0x17) = true → (sAB k).mem (c 0x18) = true →
      [(0x016, sAB i), (0x017, sAB j), (0x018, sAB k)] ∈ spec_cannons.alts → spec_cannons.P c :=
    fun i j k hi hj hk hm => ⟨_, hm, fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact pre x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hi
        · exact hj
        · exact hk⟩
  rcases k0 with a | a <;> rcases k1 with b | b <;> rcases k2 with d | d <;>
    exact fin _ _ _ a b d (by simp [Spec.alts, cannons_cases])

/-- The sound sets: the one-hot bytes and 0 (`pw`), the same without `$40` (`pw'`), `$10`–`$31` (`s7C7`). -/
def pw : Abs.VS := .set [0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80]
def pw' : Abs.VS := .set [0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x80]
def s7C7 : Abs.VS := .set ((List.range 34).map fun n => UInt8.ofNat (n + 16))
def sF6 : Abs.VS := .set [0x00, 0xF9, 0xFA, 0xFB, 0xFC, 0xFD, 0xFE]

theorem sound_shape : spec_sound.pre = [(0x0F6, sF6), (0x0FB, pw), (0x0FC, pw)] ∧
    spec_sound.cases = [[(0x7C7, s7C7), (0x0F4, pw), (0x7B1, pw), (0x7C5, pw)],
      [(0x7C7, .set [0]), (0x0F4, .set [0]), (0x7B1, pw'), (0x7C5, pw)],
      [(0x7C7, .set [0]), (0x0F4, .set [0]), (0x7B1, pw), (0x7C5, .set [0])]] := ⟨rfl, rfl⟩

theorem bpw (v : UInt8) : ([(0 : Int), 1, 2, 4, 8, 16, 32, 64, 128].contains ((v.toNat : Nat) : Int)) = true →
    pw.mem v = true ∧ (v ≠ 0x40 → pw'.mem v = true) :=
  u8_all (P := fun v => ([(0 : Int), 1, 2, 4, 8, 16, 32, 64, 128].contains ((v.toNat : Nat) : Int)) = true →
    pw.mem v = true ∧ (v ≠ 0x40 → pw'.mem v = true)) (by native_decide) v

theorem bF6 (v : UInt8) : ((((v.toNat : Nat) : Int) == 0) || (decide (((v.toNat : Nat) : Int) ≥ 249) &&
    decide (((v.toNat : Nat) : Int) ≤ 254))) = true → sF6.mem v = true :=
  u8_all (P := fun v => ((((v.toNat : Nat) : Int) == 0) || (decide (((v.toNat : Nat) : Int) ≥ 249) &&
    decide (((v.toNat : Nat) : Int) ≤ 254))) = true → sF6.mem v = true) (by native_decide) v

theorem b7C7 (v : UInt8) : decide (((v.toNat : Nat) : Int) ≤ 49) = true → decide (16 ≤ ((v.toNat : Nat) : Int)) = true →
    s7C7.mem v = true :=
  u8_all (P := fun v => decide (((v.toNat : Nat) : Int) ≤ 49) = true → decide (16 ≤ ((v.toNat : Nat) : Int)) = true →
    s7C7.mem v = true) (by native_decide) v

theorem bz (v : UInt8) : ((v.toNat : Nat) : Int) = 0 → (Abs.VS.set [0]).mem v = true :=
  u8_all (P := fun v => ((v.toNat : Nat) : Int) = 0 → (Abs.VS.set [0]).mem v = true) (by native_decide) v

/-- **sound** (clauses `sound`'s `ground` part, `soundBytes`), in every mode. -/
theorem ok_sound {dp : DemoP} {c : Ram} (h : OkRam dp c) : spec_sound.P c := by
  have hs : c_sound c = true := by
    simp only [OkRam, okRamB, Bool.and_eq_true] at h; simp [h]
  have hb := (okc h).2.2.2.1
  simp only [c_sound, b_sound_ok, Bool.and_eq_true] at hs
  obtain ⟨⟨-, hg⟩, -⟩ := hs
  simp only [c_soundBytes, Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨hl, hF6⟩ := hb
  have hF4 := hl 244 (by simp); have hFB := hl 251 (by simp); have hFC := hl 252 (by simp)
  have h7B1 := hl 1969 (by simp); have h7C5 := hl 1989 (by simp)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hg
  simp only [Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32, Int.reduceMod, Int.reduceToNat, Nat.reduceMod] at hg hF4 hFB hFC h7B1 h7C5 hF6
  have pre : ∀ x ∈ spec_sound.pre, x.2.mem (c x.1) = true := by
    rw [sound_shape.1]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨bF6 _ hF6, (bpw _ hFB).1, (bpw _ hFC).1⟩
  have fin : ∀ cs, cs ∈ spec_sound.alts → (∀ x ∈ cs, x.2.mem (c x.1) = true) → spec_sound.P c :=
    fun cs hm hc => ⟨cs, hm, fun x hx => (List.mem_append.mp hx).elim (pre x) (hc x)⟩
  have alts : spec_sound.alts = spec_sound.cases := by simp [Spec.alts, sound_shape.2]
  rw [alts, sound_shape.2] at fin
  obtain ⟨hle, h16 | ⟨⟨h0, hF40⟩, hor⟩⟩ := hg
  · refine fin [(0x7C7, s7C7), (0x0F4, pw), (0x7B1, pw), (0x7C5, pw)] (by simp) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨b7C7 _ hle h16, (bpw _ hF4).1, (bpw _ h7B1).1, (bpw _ h7C5).1⟩
  · rcases hor with hn | hz
    · refine fin [(0x7C7, .set [0]), (0x0F4, .set [0]), (0x7B1, pw'), (0x7C5, pw)] (by simp) ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨bz _ h0, bz _ hF40, (bpw _ h7B1).2 (fun e => hn (by rw [e]; rfl)), (bpw _ h7C5).1⟩
    · refine fin [(0x7C7, .set [0]), (0x0F4, .set [0]), (0x7B1, pw), (0x7C5, .set [0])] (by simp) ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨bz _ h0, bz _ hF40, (bpw _ h7B1).1, bz _ hz⟩

theorem shufT_head (k : Nat) (hk : k ≤ 2) : (shufT.getD k []).getD 0 0 = 4 := by
  obtain h | h | h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals subst h; rfl

/-- **gfxInv's `$6E4 = 4`** (clause `shuffle`, in play: the palette rotation is running, so `$6E4` is its table's
first entry, 4 in all three tables). `gfxInv`'s other cell `$711` is not invariant (E6). -/
theorem ok_6E4 {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : c 0x6E4 = 4 := by
  have hs : c_shuffle c = true := by
    simp only [OkRam, okRamB, Bool.and_eq_true] at h; simp [h]
  have q := play_of hp
  simp only [c_shuffle, b_shuffle_ok, q.1, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨hle, -⟩, hzr⟩, hp2⟩ := hs
  rcases hzr with hz | ⟨⟨-, hall⟩, -⟩
  · rcases hp2 with h0 | ⟨h0, -⟩
    · exact absurd h0 (by decide)
    · rw [hz] at h0; cases h0
  · have hk : (Smb.Sim.Leaf.Ok.rd c 1760).toNat ≤ 2 := by have := of_decide_eq_true hle; omega
    have h0 := List.all_eq_true.mp hall 0 (by simp)
    rw [shufT_head _ hk] at h0
    simp [Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32] at h0
    exact UInt8.toNat_inj.mp (show (c 1764).toNat = 4 by omega)

/-- **shufInv** (clause `shuffle`, in play: `hi1` and the rotation row of `$6E0`). -/
theorem ok_shufInv {dp : DemoP} {c : Ram} (h : OkRam dp c) (hp : inPlay c = true) : spec_shufInv.P c := by
  have hs : c_shuffle c = true := by
    simp only [OkRam, okRamB, Bool.and_eq_true] at h; simp [h]
  have q := play_of hp
  simp only [c_shuffle, b_shuffle_ok, q.1, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨hle, -⟩, hzr⟩, hp2⟩ := hs
  rcases hp2 with h0 | ⟨hnz, hi1⟩
  · exact absurd h0 (by decide)
  rcases hzr with hz | ⟨⟨-, hall⟩, h6F3⟩
  · rw [hz] at hnz; cases hnz
  have hk : (Smb.Sim.Leaf.Ok.rd c 1760).toNat ≤ 2 := by have := of_decide_eq_true hle; omega
  have hnn : 0 ≤ Smb.Sim.Leaf.Ok.rd c 1760 := by simp [Smb.Sim.Leaf.Ok.rd]
  have hA : spec_shufInv.alts = spec_spr1.cases := rfl
  have hlen : spec_spr1.cases.length = 3 := rfl
  obtain e | e | e : Smb.Sim.Leaf.Ok.rd c 1760 = 0 ∨ Smb.Sim.Leaf.Ok.rd c 1760 = 1 ∨ Smb.Sim.Leaf.Ok.rd c 1760 = 2 := by
    omega
  · rw [e] at hall h6F3
    simp [shufT, List.all_cons, List.range, List.range.loop, Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32] at hall h6F3 hi1 e
    refine ⟨spec_spr1.cases[0]'(by rw [hlen]; decide), by rw [hA]; exact List.getElem_mem _, ?_⟩
    simp [spec_spr1, spec_shufInv, Abs.VS.mem, ← UInt8.toNat_inj]
    omega
  · rw [e] at hall h6F3
    simp [shufT, List.all_cons, List.range, List.range.loop, Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32] at hall h6F3 hi1 e
    refine ⟨spec_spr1.cases[1]'(by rw [hlen]; decide), by rw [hA]; exact List.getElem_mem _, ?_⟩
    simp [spec_spr1, spec_shufInv, Abs.VS.mem, ← UInt8.toNat_inj]
    omega
  · rw [e] at hall h6F3
    simp [shufT, List.all_cons, List.range, List.range.loop, Smb.Sim.Leaf.Ok.rd, Smb.Sim.Leaf.Ok.u32] at hall h6F3 hi1 e
    refine ⟨spec_spr1.cases[2]'(by rw [hlen]; decide), by rw [hA]; exact List.getElem_mem _, ?_⟩
    simp [spec_spr1, spec_shufInv, Abs.VS.mem, ← UInt8.toNat_inj]
    omega

end Smb.Sim.OkInv
