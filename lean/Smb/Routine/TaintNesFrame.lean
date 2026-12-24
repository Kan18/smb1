import Smb.Routine.TaintNesExec0
import Smb.Routine.TaintNesExec1
import Smb.Routine.TaintNesExec2
import Smb.Routine.TaintNesExec3
import Smb.Routine.BootPrefix

/-!
# Whole frames on the tainted machine

`absStep` runs one instruction of a `TN` with `CPU.step`; when that would read `$4016` it forks on
bit 0 of the representative's `pad0` and `sh0` (`forks`), so each branch's read is exact. `mergeAll`
joins states equal outside RAM and the pad fields, tainting the RAM cells where they differ.
`absFrame` runs whole frames this way from a list of states, for every input byte at once.

`absFrame_sound`: if `c` agrees with some state of `L` and `absFrame L = some L'`, then for every
input byte `b`, `NES.frame b 0 c` agrees with some state of `L'`.
-/
namespace Smb.Routine.TaintNes
open Smb

set_option maxRecDepth 20000

namespace TSim

theorem exec (op : UInt8) : TSim (CPU.exec (σ := NES) op) (CPU.exec (σ := TN) op) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := op
  match n, hn with
  | 0, _ => exact exec_00
  | 1, _ => exact exec_01
  | 2, _ => exact exec_02
  | 3, _ => exact exec_03
  | 4, _ => exact exec_04
  | 5, _ => exact exec_05
  | 6, _ => exact exec_06
  | 7, _ => exact exec_07
  | 8, _ => exact exec_08
  | 9, _ => exact exec_09
  | 10, _ => exact exec_0a
  | 11, _ => exact exec_0b
  | 12, _ => exact exec_0c
  | 13, _ => exact exec_0d
  | 14, _ => exact exec_0e
  | 15, _ => exact exec_0f
  | 16, _ => exact exec_10
  | 17, _ => exact exec_11
  | 18, _ => exact exec_12
  | 19, _ => exact exec_13
  | 20, _ => exact exec_14
  | 21, _ => exact exec_15
  | 22, _ => exact exec_16
  | 23, _ => exact exec_17
  | 24, _ => exact exec_18
  | 25, _ => exact exec_19
  | 26, _ => exact exec_1a
  | 27, _ => exact exec_1b
  | 28, _ => exact exec_1c
  | 29, _ => exact exec_1d
  | 30, _ => exact exec_1e
  | 31, _ => exact exec_1f
  | 32, _ => exact exec_20
  | 33, _ => exact exec_21
  | 34, _ => exact exec_22
  | 35, _ => exact exec_23
  | 36, _ => exact exec_24
  | 37, _ => exact exec_25
  | 38, _ => exact exec_26
  | 39, _ => exact exec_27
  | 40, _ => exact exec_28
  | 41, _ => exact exec_29
  | 42, _ => exact exec_2a
  | 43, _ => exact exec_2b
  | 44, _ => exact exec_2c
  | 45, _ => exact exec_2d
  | 46, _ => exact exec_2e
  | 47, _ => exact exec_2f
  | 48, _ => exact exec_30
  | 49, _ => exact exec_31
  | 50, _ => exact exec_32
  | 51, _ => exact exec_33
  | 52, _ => exact exec_34
  | 53, _ => exact exec_35
  | 54, _ => exact exec_36
  | 55, _ => exact exec_37
  | 56, _ => exact exec_38
  | 57, _ => exact exec_39
  | 58, _ => exact exec_3a
  | 59, _ => exact exec_3b
  | 60, _ => exact exec_3c
  | 61, _ => exact exec_3d
  | 62, _ => exact exec_3e
  | 63, _ => exact exec_3f
  | 64, _ => exact exec_40
  | 65, _ => exact exec_41
  | 66, _ => exact exec_42
  | 67, _ => exact exec_43
  | 68, _ => exact exec_44
  | 69, _ => exact exec_45
  | 70, _ => exact exec_46
  | 71, _ => exact exec_47
  | 72, _ => exact exec_48
  | 73, _ => exact exec_49
  | 74, _ => exact exec_4a
  | 75, _ => exact exec_4b
  | 76, _ => exact exec_4c
  | 77, _ => exact exec_4d
  | 78, _ => exact exec_4e
  | 79, _ => exact exec_4f
  | 80, _ => exact exec_50
  | 81, _ => exact exec_51
  | 82, _ => exact exec_52
  | 83, _ => exact exec_53
  | 84, _ => exact exec_54
  | 85, _ => exact exec_55
  | 86, _ => exact exec_56
  | 87, _ => exact exec_57
  | 88, _ => exact exec_58
  | 89, _ => exact exec_59
  | 90, _ => exact exec_5a
  | 91, _ => exact exec_5b
  | 92, _ => exact exec_5c
  | 93, _ => exact exec_5d
  | 94, _ => exact exec_5e
  | 95, _ => exact exec_5f
  | 96, _ => exact exec_60
  | 97, _ => exact exec_61
  | 98, _ => exact exec_62
  | 99, _ => exact exec_63
  | 100, _ => exact exec_64
  | 101, _ => exact exec_65
  | 102, _ => exact exec_66
  | 103, _ => exact exec_67
  | 104, _ => exact exec_68
  | 105, _ => exact exec_69
  | 106, _ => exact exec_6a
  | 107, _ => exact exec_6b
  | 108, _ => exact exec_6c
  | 109, _ => exact exec_6d
  | 110, _ => exact exec_6e
  | 111, _ => exact exec_6f
  | 112, _ => exact exec_70
  | 113, _ => exact exec_71
  | 114, _ => exact exec_72
  | 115, _ => exact exec_73
  | 116, _ => exact exec_74
  | 117, _ => exact exec_75
  | 118, _ => exact exec_76
  | 119, _ => exact exec_77
  | 120, _ => exact exec_78
  | 121, _ => exact exec_79
  | 122, _ => exact exec_7a
  | 123, _ => exact exec_7b
  | 124, _ => exact exec_7c
  | 125, _ => exact exec_7d
  | 126, _ => exact exec_7e
  | 127, _ => exact exec_7f
  | 128, _ => exact exec_80
  | 129, _ => exact exec_81
  | 130, _ => exact exec_82
  | 131, _ => exact exec_83
  | 132, _ => exact exec_84
  | 133, _ => exact exec_85
  | 134, _ => exact exec_86
  | 135, _ => exact exec_87
  | 136, _ => exact exec_88
  | 137, _ => exact exec_89
  | 138, _ => exact exec_8a
  | 139, _ => exact exec_8b
  | 140, _ => exact exec_8c
  | 141, _ => exact exec_8d
  | 142, _ => exact exec_8e
  | 143, _ => exact exec_8f
  | 144, _ => exact exec_90
  | 145, _ => exact exec_91
  | 146, _ => exact exec_92
  | 147, _ => exact exec_93
  | 148, _ => exact exec_94
  | 149, _ => exact exec_95
  | 150, _ => exact exec_96
  | 151, _ => exact exec_97
  | 152, _ => exact exec_98
  | 153, _ => exact exec_99
  | 154, _ => exact exec_9a
  | 155, _ => exact exec_9b
  | 156, _ => exact exec_9c
  | 157, _ => exact exec_9d
  | 158, _ => exact exec_9e
  | 159, _ => exact exec_9f
  | 160, _ => exact exec_a0
  | 161, _ => exact exec_a1
  | 162, _ => exact exec_a2
  | 163, _ => exact exec_a3
  | 164, _ => exact exec_a4
  | 165, _ => exact exec_a5
  | 166, _ => exact exec_a6
  | 167, _ => exact exec_a7
  | 168, _ => exact exec_a8
  | 169, _ => exact exec_a9
  | 170, _ => exact exec_aa
  | 171, _ => exact exec_ab
  | 172, _ => exact exec_ac
  | 173, _ => exact exec_ad
  | 174, _ => exact exec_ae
  | 175, _ => exact exec_af
  | 176, _ => exact exec_b0
  | 177, _ => exact exec_b1
  | 178, _ => exact exec_b2
  | 179, _ => exact exec_b3
  | 180, _ => exact exec_b4
  | 181, _ => exact exec_b5
  | 182, _ => exact exec_b6
  | 183, _ => exact exec_b7
  | 184, _ => exact exec_b8
  | 185, _ => exact exec_b9
  | 186, _ => exact exec_ba
  | 187, _ => exact exec_bb
  | 188, _ => exact exec_bc
  | 189, _ => exact exec_bd
  | 190, _ => exact exec_be
  | 191, _ => exact exec_bf
  | 192, _ => exact exec_c0
  | 193, _ => exact exec_c1
  | 194, _ => exact exec_c2
  | 195, _ => exact exec_c3
  | 196, _ => exact exec_c4
  | 197, _ => exact exec_c5
  | 198, _ => exact exec_c6
  | 199, _ => exact exec_c7
  | 200, _ => exact exec_c8
  | 201, _ => exact exec_c9
  | 202, _ => exact exec_ca
  | 203, _ => exact exec_cb
  | 204, _ => exact exec_cc
  | 205, _ => exact exec_cd
  | 206, _ => exact exec_ce
  | 207, _ => exact exec_cf
  | 208, _ => exact exec_d0
  | 209, _ => exact exec_d1
  | 210, _ => exact exec_d2
  | 211, _ => exact exec_d3
  | 212, _ => exact exec_d4
  | 213, _ => exact exec_d5
  | 214, _ => exact exec_d6
  | 215, _ => exact exec_d7
  | 216, _ => exact exec_d8
  | 217, _ => exact exec_d9
  | 218, _ => exact exec_da
  | 219, _ => exact exec_db
  | 220, _ => exact exec_dc
  | 221, _ => exact exec_dd
  | 222, _ => exact exec_de
  | 223, _ => exact exec_df
  | 224, _ => exact exec_e0
  | 225, _ => exact exec_e1
  | 226, _ => exact exec_e2
  | 227, _ => exact exec_e3
  | 228, _ => exact exec_e4
  | 229, _ => exact exec_e5
  | 230, _ => exact exec_e6
  | 231, _ => exact exec_e7
  | 232, _ => exact exec_e8
  | 233, _ => exact exec_e9
  | 234, _ => exact exec_ea
  | 235, _ => exact exec_eb
  | 236, _ => exact exec_ec
  | 237, _ => exact exec_ed
  | 238, _ => exact exec_ee
  | 239, _ => exact exec_ef
  | 240, _ => exact exec_f0
  | 241, _ => exact exec_f1
  | 242, _ => exact exec_f2
  | 243, _ => exact exec_f3
  | 244, _ => exact exec_f4
  | 245, _ => exact exec_f5
  | 246, _ => exact exec_f6
  | 247, _ => exact exec_f7
  | 248, _ => exact exec_f8
  | 249, _ => exact exec_f9
  | 250, _ => exact exec_fa
  | 251, _ => exact exec_fb
  | 252, _ => exact exec_fc
  | 253, _ => exact exec_fd
  | 254, _ => exact exec_fe
  | 255, _ => exact exec_ff
  | n + 256, h => exact absurd h (by omega)

theorem stepTail (op : UInt8) : TSim (CPU.stepTail (σ := NES) op) (CPU.stepTail (σ := TN) op) := by
  unfold CPU.stepTail
  refine TSim.bind (exec op) (fun _ => ?_)
  tsim_tac

theorem step : TSim (CPU.step (σ := NES)) (CPU.step (σ := TN)) := by
  unfold CPU.step
  exact TSim.bind fetch stepTail

end TSim

/-! ## Joining states -/

/-- Equal outside RAM and the pad fields. A cheap key first. -/
def sameCore (a b : NES) : Bool :=
  a.pc == b.pc && a.cyc == b.cyc && a.a == b.a && a.x == b.x && a.y == b.y && a.p == b.p && a.s == b.s &&
    a.fpos == b.fpos && decide (graft b a = a)

def joinTaint (t u : TN) : ByteArray :=
  ByteArray.mk ((List.range 0x800).map (fun i =>
    if t.taint.get! i == 0 && u.taint.get! i == 0 && t.n.ram.get! i == u.n.ram.get! i then (0 : UInt8) else 1)).toArray

def canJoin (t u : TN) : Bool :=
  sameCore t.n u.n && t.n.ram.size == 0x800 && u.n.ram.size == 0x800

def join (t u : TN) : TN :=
  if decide (t.taint = u.taint) && decide (t.n.ram = u.n.ram) then ⟨t.n, t.taint, false, false⟩ else ⟨t.n, joinTaint t u, false, false⟩

theorem joinTaint_size (t u : TN) : (joinTaint t u).size = 0x800 := by
  simp [joinTaint, ByteArray.size]

theorem joinTaint_get (t u : TN) (i : Nat) (hi : i < 0x800) : (joinTaint t u).get! i =
    if t.taint.get! i == 0 && u.taint.get! i == 0 && t.n.ram.get! i == u.n.ram.get! i then (0 : UInt8) else 1 := by
  simp [joinTaint, ByteArray.get!, hi]

theorem agree_join {t u : TN} {c : NES} (hj : canJoin t u = true) (h : Agree t c ∨ Agree u c) :
    Agree (join t u) c := by
  simp only [canJoin, sameCore, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
  obtain ⟨⟨hcore, hts⟩, hus⟩ := hj
  have hg : graft u.n t.n = t.n := hcore.2
  unfold join
  split
  · rename_i heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
    obtain ⟨htt, hrr⟩ := heq
    rcases h with h | h
    · exact ⟨h.gr, hts, h.csize, h.tsize, h.ram, fun h => nomatch h⟩
    · refine ⟨?_, hts, h.csize, by show t.taint.size = _; rw [htt]; exact h.tsize, fun i hi ht => ?_, fun h => nomatch h⟩
      · show graft t.n c = c
        rw [← hg]; exact h.gr
      · show c.ram.get! i = t.n.ram.get! i
        rw [hrr]; exact h.ram i hi (by change t.taint.get! i = 0 at ht; rw [htt] at ht; exact ht)
  rcases h with h | h
  · refine ⟨h.gr, hts, h.csize, joinTaint_size t u, fun i hi ht => ?_, fun h => nomatch h⟩
    change (joinTaint t u).get! i = 0 at ht
    rw [joinTaint_get t u i hi] at ht
    split at ht
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact h.ram i hi hc.1.1
    · exact absurd ht (by decide)
  · refine ⟨?_, hts, h.csize, joinTaint_size t u, fun i hi ht => ?_, fun h => nomatch h⟩
    · show graft t.n c = c
      rw [← hg]; exact h.gr
    · change (joinTaint t u).get! i = 0 at ht
      rw [joinTaint_get t u i hi] at ht
      split at ht
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        show c.ram.get! i = t.n.ram.get! i
        rw [hc.2]; exact h.ram i hi hc.1.2
      · exact absurd ht (by decide)

/-- With `strict`, join only states with the same RAM and taint: nothing is lost. -/
def canJoinS (strict : Bool) (t u : TN) : Bool :=
  canJoin t u && (!strict || (decide (t.n.ram = u.n.ram) && decide (t.taint = u.taint)))

theorem canJoin_of_S {strict : Bool} {t u : TN} (h : canJoinS strict t u = true) : canJoin t u = true := by
  simp only [canJoinS, Bool.and_eq_true] at h; exact h.1

def insertJ (strict : Bool) (t : TN) : List TN → List TN
  | [] => [t]
  | u :: L => if canJoinS strict u t then join u t :: L else u :: insertJ strict t L

theorem insertJ_sound (strict : Bool) (t : TN) (c : NES) : ∀ L : List TN, ((∃ u ∈ L, Agree u c) ∨ Agree t c) →
    ∃ u ∈ insertJ strict t L, Agree u c := by
  intro L
  induction L with
  | nil =>
    rintro (⟨u, hu, _⟩ | h)
    · cases hu
    · exact ⟨t, List.mem_singleton_self _, h⟩
  | cons u L ih =>
    intro h
    simp only [insertJ]
    split
    · rename_i hj
      rcases h with ⟨v, hv, hav⟩ | h
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨_, List.mem_cons_self .., agree_join (canJoin_of_S hj) (Or.inl hav)⟩
        · exact ⟨v, List.mem_cons_of_mem _ hv, hav⟩
      · exact ⟨_, List.mem_cons_self .., agree_join (canJoin_of_S hj) (Or.inr h)⟩
    · rcases h with ⟨v, hv, hav⟩ | h
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨v, List.mem_cons_self .., hav⟩
        · obtain ⟨w, hw, haw⟩ := ih (Or.inl ⟨v, hv, hav⟩)
          exact ⟨w, List.mem_cons_of_mem _ hw, haw⟩
      · obtain ⟨w, hw, haw⟩ := ih (Or.inr h)
        exact ⟨w, List.mem_cons_of_mem _ hw, haw⟩

/-- A key that equal states share: sorting by it puts joinable states next to each other. -/
def keyNat (t : TN) : Nat :=
  ((((t.n.cyc.toNat * 65536 + t.n.pc.toNat) * 256 + t.n.a.toNat) * 256 + t.n.p.toNat) * 256 + t.n.x.toNat) * 256 +
    t.n.y.toNat

/-- Join each state into the previous one when possible. -/
def mergeAdj (strict : Bool) (L : List TN) : List TN :=
  L.foldl (fun acc t => match acc with
    | u :: rest => if canJoinS strict u t then join u t :: rest else t :: acc
    | [] => [t]) []

theorem mergeAdj_sound (strict : Bool) (c : NES) : ∀ (L acc : List TN), ((∃ t ∈ acc, Agree t c) ∨ ∃ t ∈ L, Agree t c) →
    ∃ t ∈ L.foldl (fun acc t => match acc with
      | u :: rest => if canJoinS strict u t then join u t :: rest else t :: acc
      | [] => [t]) acc, Agree t c := by
  intro L
  induction L with
  | nil =>
    intro acc h
    rcases h with h | ⟨t, ht, _⟩
    · exact h
    · cases ht
  | cons t L ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    have step : ∀ acc : List TN, ((∃ u ∈ acc, Agree u c) ∨ Agree t c) →
        ∃ u ∈ (match acc with
          | u :: rest => if canJoinS strict u t then join u t :: rest else t :: acc
          | [] => [t]), Agree u c := by
      intro acc h
      cases acc with
      | nil =>
        rcases h with ⟨u, hu, _⟩ | h
        · cases hu
        · exact ⟨t, List.mem_singleton_self _, h⟩
      | cons u rest =>
        dsimp only
        split
        · rename_i hj
          rcases h with ⟨v, hv, hav⟩ | h
          · rcases List.mem_cons.mp hv with rfl | hv
            · exact ⟨_, List.mem_cons_self .., agree_join (canJoin_of_S hj) (Or.inl hav)⟩
            · exact ⟨v, List.mem_cons_of_mem _ hv, hav⟩
          · exact ⟨_, List.mem_cons_self .., agree_join (canJoin_of_S hj) (Or.inr h)⟩
        · rcases h with ⟨v, hv, hav⟩ | h
          · exact ⟨v, List.mem_cons_of_mem _ hv, hav⟩
          · exact ⟨t, List.mem_cons_self .., h⟩
    rcases h with h | ⟨u, hu, hau⟩
    · exact Or.inl (step acc (Or.inl h))
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inl (step acc (Or.inr hau))
      · exact Or.inr ⟨u, hu, hau⟩

def mergeAllS (strict : Bool) (L : List TN) : List TN :=
  mergeAdj strict (L.mergeSort (fun a b => decide (keyNat a ≤ keyNat b)))

abbrev mergeAll (L : List TN) : List TN := mergeAllS false L

theorem mergeAllS_sound (strict : Bool) (c : NES) (L : List TN) (h : ∃ t ∈ L, Agree t c) :
    ∃ t ∈ mergeAllS strict L, Agree t c := by
  obtain ⟨t, ht, hat⟩ := h
  exact mergeAdj_sound strict c _ [] (Or.inr ⟨t, List.mem_mergeSort.mpr ht, hat⟩)

theorem mergeAll_sound (c : NES) (L : List TN) (h : ∃ t ∈ L, Agree t c) : ∃ t ∈ mergeAll L, Agree t c :=
  mergeAllS_sound false c L h

/-! ## One instruction -/

/-- `t` standing for exactly `s`. -/
def TN.ofNES (s : NES) : TN := ⟨s, ByteArray.mk (Array.replicate 0x800 0), false, false⟩

theorem agree_ofNES (s : NES) (h : s.ram.size = 0x800) : Agree (TN.ofNES s) s where
  gr := rfl
  nsize := h
  csize := h
  tsize := rfl
  ram := fun _ _ _ => rfl
  io := fun h => nomatch h

theorem agree_with {t : TN} {c : NES} (h : Agree t c) (b io : Bool) (hio : io = true → Bits c t.n) :
    Agree { t with bad := b, ioOk := io } c :=
  ⟨h.gr, h.nsize, h.csize, h.tsize, h.ram, hio⟩

def runStep (t : TN) : TN := (CPU.step.run { t with bad := false }).2

theorem runStep_sound {t : TN} {c : NES} (h : Agree t c) (hb : (runStep t).bad = false) :
    Agree (runStep t) (CPU.step.run c).2 :=
  (TSim.step.2 c { t with bad := false } (agree_with h false t.ioOk h.io) hb).2

/-- Fix bit 0 of the representative's `pad0` and `sh0`. -/
def setBits (t : TN) (p q : UInt8) : TN :=
  { t with ioOk := true, n := { t.n with pad0 := (t.n.pad0 &&& 0xFE) ||| p, sh0 := (t.n.sh0 &&& 0xFE) ||| q } }

def forks (t : TN) : List TN := [setBits t 0 0, setBits t 0 1, setBits t 1 0, setBits t 1 1]

theorem bit_cases (v : UInt8) : v &&& 1 = 0 ∨ v &&& 1 = 1 := by bv_decide
theorem bit_set (u v : UInt8) : ((u &&& 0xFE) ||| (v &&& 1)) &&& 1 = v &&& 1 := by bv_decide

theorem agree_setBits {t : TN} {c : NES} (h : Agree t c) :
    Agree (setBits t (c.pad0 &&& 1) (c.sh0 &&& 1)) c :=
  ⟨h.gr, h.nsize, h.csize, h.tsize, h.ram, fun _ => ⟨(bit_set _ _).symm, (bit_set _ _).symm⟩⟩

theorem agree_fork {t : TN} {c : NES} (h : Agree t c) : ∃ t' ∈ forks t, Agree t' c := by
  refine ⟨_, ?_, agree_setBits h⟩
  rcases bit_cases c.pad0 with hp | hp <;> rcases bit_cases c.sh0 with hq | hq <;>
    simp [forks, hp, hq]

/-- Fix tainted cell `i` of the representative to `v`. -/
def cellFix (t : TN) (i : Nat) (v : UInt8) : TN :=
  { t with n := { t.n with ram := t.n.ram.set! i v }, taint := t.taint.set! i 0 }

/-- Taint cell `i` again, and forget the representative's value there. -/
def retaint (i : Nat) (t : TN) : TN :=
  { t with taint := t.taint.set! i 1, n := { t.n with ram := t.n.ram.set! i 0 } }

theorem agree_cellFix {t : TN} {c : NES} (h : Agree t c) (i : Nat) (hi : i < 0x800) :
    Agree (cellFix t i (c.ram.get! i)) c := by
  refine ⟨h.gr, ?_, h.csize, ?_, fun j hj ht => ?_, h.io⟩
  · show (t.n.ram.set! i _).size = _; rw [ByteArray.size_set!]; exact h.nsize
  · show (t.taint.set! i 0).size = _; rw [ByteArray.size_set!]; exact h.tsize
  · show c.ram.get! j = (t.n.ram.set! i (c.ram.get! i)).get! j
    by_cases hij : i = j
    · subst hij; rw [ByteArray.get!_set!_self _ _ _ (by rw [h.nsize]; exact hi)]
    · rw [ByteArray.get!_set!_ne _ _ _ _ hij]
      change (t.taint.set! i 0).get! j = 0 at ht
      rw [ByteArray.get!_set!_ne _ _ _ _ hij] at ht
      exact h.ram j hj ht

theorem agree_retaint {t : TN} {c : NES} (h : Agree t c) (i : Nat) : Agree (retaint i t) c := by
  refine ⟨h.gr, ?_, h.csize, ?_, fun j hj ht => ?_, h.io⟩
  · show (t.n.ram.set! i 0).size = _; rw [ByteArray.size_set!]; exact h.nsize
  · show (t.taint.set! i 1).size = _; rw [ByteArray.size_set!]; exact h.tsize
  · change (t.taint.set! i 1).get! j = 0 at ht
    show c.ram.get! j = (t.n.ram.set! i 0).get! j
    by_cases hij : i = j
    · subst hij; rw [ByteArray.get!_set!_self _ _ _ (by rw [h.tsize]; exact hj)] at ht; exact absurd ht (by decide)
    · rw [ByteArray.get!_set!_ne _ _ _ _ hij] at ht
      rw [ByteArray.get!_set!_ne _ _ _ _ hij]; exact h.ram j hj ht

def taintedCells (t : TN) : List Nat := (List.range 0x800).filter (fun i => t.taint.get! i != 0)

/-- Fork on every value of tainted cell `i`, step, and taint the cell again. -/
def cellForks (t : TN) (i : Nat) : List TN :=
  (List.range 256).map (fun v => retaint i (runStep { cellFix t i (UInt8.ofNat v) with ioOk := false }))

/-- The first tainted cell whose fixing makes the step exact. -/
def findCell (t : TN) : List Nat → Option Nat
  | [] => none
  | i :: is => if (runStep { cellFix t i 0 with ioOk := false }).bad = false then some i else findCell t is

theorem findCell_mem (t : TN) : ∀ (l : List Nat) (i : Nat), findCell t l = some i → i ∈ l := by
  intro l
  induction l with
  | nil => intro i h; cases h
  | cons j l ih =>
    intro i h
    simp only [findCell] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih i h)

def cellStep (t : TN) (i : Nat) : Option (List TN) :=
  if (cellForks t i).all (fun r => r.bad == false) then some (mergeAllS true (cellForks t i)) else none

theorem mem_taintedCells {t : TN} {i : Nat} (h : i ∈ taintedCells t) : i < 0x800 := by
  unfold taintedCells at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem cellStep_sound {t : TN} {c : NES} (h : Agree t c) {i : Nat} (hi : i < 0x800) {L : List TN}
    (hs : cellStep t i = some L) : ∃ t' ∈ L, Agree t' (CPU.step.run c).2 := by
  unfold cellStep at hs
  split at hs
  · rename_i hall
    simp only [Option.some.injEq] at hs
    subst hs
    have hf := agree_cellFix h i hi
    have hv : (c.ram.get! i).toNat < 256 := (c.ram.get! i).toNat_lt
    have hmem : retaint i (runStep { cellFix t i (UInt8.ofNat (c.ram.get! i).toNat) with ioOk := false }) ∈
        cellForks t i := List.mem_map_of_mem (List.mem_range.mpr hv)
    rw [UInt8.ofNat_toNat] at hmem
    have hb : (runStep { cellFix t i (c.ram.get! i) with ioOk := false }).bad = false := by
      have := List.all_eq_true.mp hall _ hmem
      simp only [retaint, beq_iff_eq] at this
      exact this
    exact mergeAllS_sound true _ _ ⟨_, hmem, agree_retaint
      (runStep_sound (agree_with hf _ false (fun h => nomatch h)) hb) i⟩
  · cases hs

/-- One instruction: exactly when possible, else forked on the controller bit, else on a tainted cell. -/
def absStep (t : TN) : Option (List TN) :=
  let r := runStep { t with ioOk := false }
  if r.bad = false then some [r]
  else
    let rs := (forks t).map runStep
    if rs.all (fun r => r.bad == false) then some rs else
    match findCell t (taintedCells t) with
    | none => none
    | some i => cellStep t i

theorem absStep_sound {t : TN} {c : NES} (h : Agree t c) {L : List TN} (hs : absStep t = some L) :
    ∃ t' ∈ L, Agree t' (CPU.step.run c).2 := by
  unfold absStep at hs
  dsimp only at hs
  split at hs
  · rename_i hb
    cases hs
    exact ⟨_, List.mem_singleton_self _, runStep_sound (agree_with h t.bad false (fun h => nomatch h)) hb⟩
  · split at hs
    · rename_i hall
      cases hs
      obtain ⟨t', hm, ha⟩ := agree_fork h
      have hb : (runStep t').bad = false := by
        have := List.all_eq_true.mp hall (runStep t') (List.mem_map_of_mem hm)
        simpa using this
      exact ⟨runStep t', List.mem_map_of_mem hm, runStep_sound ha hb⟩
    · split at hs
      · cases hs
      · rename_i i hi
        exact cellStep_sound h (mem_taintedCells (findCell_mem t _ i hi)) hs

/-! ## Frames -/

def stepOne (t : TN) : Option (List TN) := if t.n.frameDone then some [t] else absStep t

def stepAll : List TN → Option (List TN)
  | [] => some []
  | t :: L => match stepOne t, stepAll L with
    | some r, some rs => some (r ++ rs)
    | _, _ => none

theorem frameDone_eq {t : TN} {c : NES} (h : Agree t c) : c.frameDone = t.n.frameDone := by
  rw [← h.gr]

theorem stepAll_cons (t : TN) (L L' : List TN) (h : stepAll (t :: L) = some L') :
    ∃ r rs, stepOne t = some r ∧ stepAll L = some rs ∧ L' = r ++ rs := by
  simp only [stepAll] at h
  split at h
  · rename_i r rs h1 h2; cases h; exact ⟨r, rs, h1, h2, rfl⟩
  · cases h

theorem stepAll_sound (c : NES) : ∀ (L L' : List TN), stepAll L = some L' → (∃ t ∈ L, Agree t c) →
    ∃ t ∈ L', Agree t (if c.frameDone then c else (CPU.step.run c).2) := by
  intro L
  induction L with
  | nil => intro L' _ h; obtain ⟨_, ht, _⟩ := h; cases ht
  | cons t L ih =>
    intro L' hs h
    obtain ⟨r, rs, hr, hrs, rfl⟩ := stepAll_cons t L L' hs
    rcases h with ⟨u, hu, hau⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · by_cases hd : u.n.frameDone = true
      · simp only [stepOne, hd, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        have : c.frameDone = true := by rw [frameDone_eq hau]; exact hd
        simp only [this, ↓reduceIte]
        exact ⟨u, List.mem_append_left _ (List.mem_singleton_self _), hau⟩
      · simp only [stepOne, hd, Bool.false_eq_true, ↓reduceIte] at hr
        have : c.frameDone = false := by rw [frameDone_eq hau]; simpa using hd
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨w, hw, haw⟩ := absStep_sound hau hr
        exact ⟨w, List.mem_append_left _ hw, haw⟩
    · obtain ⟨w, hw, haw⟩ := ih rs hrs ⟨u, hu, hau⟩
      exact ⟨w, List.mem_append_right _ hw, haw⟩

/-- States are joined only outside `ReadJoypads` (`$8E5C`–`$8E91`), where the paths of the controller's
bits must stay apart until the stack and registers stop telling them apart. -/
def mergeOk (t : TN) : Bool := !(0x8E5C ≤ t.n.pc && t.n.pc < 0x8E92)

def mergeSome (L : List TN) : List TN :=
  mergeAll (L.filter mergeOk) ++ mergeAllS true (L.filter (fun t => !mergeOk t))

theorem mergeSome_sound (c : NES) (L : List TN) (h : ∃ t ∈ L, Agree t c) : ∃ t ∈ mergeSome L, Agree t c := by
  obtain ⟨t, ht, hat⟩ := h
  by_cases hm : mergeOk t = true
  · obtain ⟨u, hu, hau⟩ := mergeAll_sound c (L.filter mergeOk) ⟨t, List.mem_filter.mpr ⟨ht, hm⟩, hat⟩
    exact ⟨u, List.mem_append_left _ hu, hau⟩
  · obtain ⟨u, hu, hau⟩ := mergeAllS_sound true c (L.filter (fun t => !mergeOk t))
      ⟨t, List.mem_filter.mpr ⟨ht, by simpa using hm⟩, hat⟩
    exact ⟨u, List.mem_append_right _ hu, hau⟩

def goA : Nat → List TN → Option (List TN)
  | 0, _ => none
  | n + 1, L => if L.all (fun t => t.n.frameDone) then some L else do
    let L' ← stepAll L
    goA n (mergeSome L')

theorem frame_go_done (c : NES) (hd : c.frameDone = true) : ∀ n, n ≠ 0 → NES.frame.go n c = c
  | 0, h => absurd rfl h
  | n + 1, _ => by simp [NES.frame.go, hd]

theorem goA_ne_zero {n : Nat} {L L' : List TN} (h : goA n L = some L') : n ≠ 0 := by
  rintro rfl; cases h

theorem goA_sound (c : NES) : ∀ (n : Nat) (L L' : List TN), goA n L = some L' → (∃ t ∈ L, Agree t c) →
    ∃ t ∈ L', Agree t (NES.frame.go n c) := by
  intro n
  induction n generalizing c with
  | zero => intro L L' h; cases h
  | succ n ih =>
    intro L L' hg h
    simp only [goA] at hg
    split at hg
    · rename_i hall
      cases hg
      obtain ⟨t, ht, hat⟩ := h
      have hd : c.frameDone = true := by
        rw [frameDone_eq hat]; exact List.all_eq_true.mp hall t ht
      simp only [NES.frame.go, hd, ↓reduceIte]
      exact ⟨t, ht, hat⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨L1, h1, h2⟩ := hg
      have hm := mergeSome_sound _ L1 (stepAll_sound c L L1 h1 h)
      have := ih _ _ _ h2 hm
      by_cases hd : c.frameDone = true
      · simp only [hd, ↓reduceIte] at this
        rw [frame_go_done c hd n (goA_ne_zero h2)] at this
        simp only [NES.frame.go, hd, ↓reduceIte]
        exact this
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at this
        simp only [NES.frame.go, hd, Bool.false_eq_true, ↓reduceIte]
        exact this

/-- The frame's setup on the representative (`NES.frame` also sets `pad0`, which is free). -/
def prepT (t : TN) : TN := { t with ioOk := false, n := { t.n with pad1 := 0, polls := 0, frameDone := false } }

def absFrame (L : List TN) : Option (List TN) := goA NES.frameFuel (mergeAll (L.map prepT))

theorem absFrame_sound {L L' : List TN} (h : absFrame L = some L') (b : UInt8) {c : NES}
    (hc : ∃ t ∈ L, Agree t c) : ∃ t ∈ L', Agree t (NES.frame b 0 c) := by
  obtain ⟨t, ht, hat⟩ := hc
  have hp : Agree (prepT t) { c with pad0 := b, pad1 := 0, polls := 0, frameDone := false } := by
    refine ⟨?_, hat.nsize, hat.csize, hat.tsize, hat.ram, fun h => nomatch h⟩
    show graft { t.n with pad1 := 0, polls := 0, frameDone := false } { c with pad0 := b, pad1 := 0, polls := 0, frameDone := false } = _
    conv => rhs; rw [← hat.gr]
  exact goA_sound _ _ _ _ h (mergeAll_sound _ _ ⟨_, List.mem_map_of_mem ht, hp⟩)

end Smb.Routine.TaintNes
