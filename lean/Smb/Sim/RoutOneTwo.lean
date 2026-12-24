import Smb.Data.ProofRom
import Smb.Sim.PipeRoutSeg
import Smb.Sim.HoleSeg

/-!
GameRoutines 1 and 2. Adapted from PipeRoutSeg (dispatch, tables, staged
composition), RoutExtraSeg (fixed exits), and the old Routine/PipeTrans
countdown via chgFlat. Old Opt2/PlainCompPlayers checks different entry
conditions and has no model RAM postcondition. Bytes from routine.py gen
B1C7 and B206 --until B0E9.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play
open Smb.Exec.Game

def vinePre (r : Ram) := ((r.set 0x758 8).set 0x1D 3).set 0x6FC 8
def vineExit (r : Ram) := chgAreaMode (r.set 0x752 2)
def vineApply (F : Fns) (r : Ram) :=
  if r 0xB5 = 0 ∧ r 0xCE < 0xE4 then vineExit r else ctrlPart F (vinePre r)

def sidePre (r : Ram) :=
  (r.set 0x57 (if sidePipeJoy r = 0 then 0 else 8)).set 0x6FC (sidePipeJoy r)

namespace RoutOneTwo
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private def pLine : String :=
  "p 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def vineCode : List UInt8 :=
  smbPrg% 0xB1C7 30

/-- `$B213`–`$B21E`. -/
def modeCode : List UInt8 :=
  smbPrg% 0xB213 12

def sideCode : List UInt8 :=
  smbPrg% 0xB206 45

theorem rom :
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x31C7 vineCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3213 modeCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3206 sideCode = true := by native_decide

def vineRam (f : Ram → Ram) (r : Ram) : Ram := fun i =>
  bif i == 4 then 0x4E else bif i == 5 then 0xB0 else bif i == 6 then 0xC7 else bif i == 7 then 0xB1 else
  bif i == 0x1F6 then 0x4E else bif i == 0x1F7 then 0xB0 else f r i

def sideRam (r : Ram) : Ram := fun i =>
  bif i == 4 then 0x4E else bif i == 5 then 0xB0 else bif i == 6 then 6 else bif i == 7 then 0xB2 else
  bif i == 0x1F4 then 0x31 else bif i == 0x1F5 then 0xB2 else
  bif i == 0x1F6 then 8 else bif i == 0x1F7 then 0xB2 else sidePre r i

set_option linter.unusedVariables false in
theorem rise_call (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hc0 : CodeAt prg 0x304A grCode)
    (hc1 : CodeAt prg 0x0E04 jumpEngineCode)
    (hc2 : CodeAt prg 0x30E6 autoCtrlCode)
    (hc3 : CodeAt prg 0x31C7 vineCode)
    (hI : (p &&& 4 == 0) = false) (hE : ram 0x0E = 1) (h : ¬ (ram 0xB5 = 0 ∧ ram 0xCE < 0xE4)) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) 0xB0E9 (m + 45)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo 0xB0E9 (j + m)).run ⟨⟨0xB0E9, a', x', y', 0xF7, p'⟩, vineRam vinePre ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, autoCtrlCode, vineCode, UInt16.reduceAdd] at hc0 hc1 hc2 hc3
  generalize hrun : ((CPU.runTo (σ := Plain) 0xB0E9 (m + 45)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hc0, hc1, hc2, hc3, hI, hE, h] until [0xB0E9, 0xB1DD]
  all_goals
    intros; clear hc0 hc1 hc2 hc3; subst hrun; subst_vars
    first | (exfalso; bv_decide (config := { enums := false })) | call_finish [vineRam, vinePre, Ram.set]

set_option linter.unusedVariables false in
theorem exit_call (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hc0 : CodeAt prg 0x304A grCode)
    (hc1 : CodeAt prg 0x0E04 jumpEngineCode)
    (hc2 : CodeAt prg 0x31C7 vineCode)
    (hc3 : CodeAt prg 0x3213 modeCode)
    (hI : (p &&& 4 == 0) = false) (hE : ram 0x0E = 1) (hb : ram 0xB5 = 0) (hy : ram 0xCE < 0xE4) (h8 : ram 0x1F8 = 0xF5) (h9 : ram 0x1F9 = 0xAE) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) 0xAEF6 (m + 45)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo 0xAEF6 (j + m)).run ⟨⟨0xAEF6, a', x', y', 0xF9, p'⟩, vineRam vineExit ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, vineCode, modeCode, UInt16.reduceAdd] at hc0 hc1 hc2 hc3
  generalize hrun : ((CPU.runTo (σ := Plain) 0xAEF6 (m + 45)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hc0, hc1, hc2, hc3, hI, hE, hb, hy, h8, h9] until [0xAEF6, 0xB1D1]
  all_goals
    intros; clear hc0 hc1 hc2 hc3; subst hrun; subst_vars
    first | (exfalso; bv_decide (config := { enums := false })) | call_finish [vineRam, vineExit, chgAreaMode, Ram.set]

set_option linter.unusedVariables false in
theorem side_call (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hc0 : CodeAt prg 0x304A grCode)
    (hc1 : CodeAt prg 0x0E04 jumpEngineCode)
    (hc2 : CodeAt prg 0x30E6 autoCtrlCode)
    (hc3 : CodeAt prg 0x3206 sideCode)
    (hI : (p &&& 4 == 0) = false) (hE : ram 0x0E = 2) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) 0xB0E9 (m + 45)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo 0xB0E9 (j + m)).run ⟨⟨0xB0E9, a', x', y', 0xF3, p'⟩, sideRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, autoCtrlCode, sideCode, UInt16.reduceAdd] at hc0 hc1 hc2 hc3
  generalize hrun : ((CPU.runTo (σ := Plain) 0xB0E9 (m + 45)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hc0, hc1, hc2, hc3, hI, hE] until [0xB0E9]
  all_goals
    intros; clear hc0 hc1 hc2 hc3; subst hrun; subst_vars
    first | (exfalso; bv_decide (config := { enums := false })) | call_finish [sideRam, sidePre, sidePipeJoy, Ram.set]

set_option linter.unusedVariables false in
theorem tail_call (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hc0 : CodeAt prg 0x3206 sideCode)
    (hI : (p &&& 4 == 0) = false) (h6 : ram 0x1F6 = 8) (h7 : ram 0x1F7 = 0xB2) (h8 : ram 0x1F8 = 0xF5) (h9 : ram 0x1F9 = 0xAE) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) 0xAEF6 (m + 45)).run ⟨⟨0xB232, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo 0xAEF6 (j + m)).run ⟨⟨0xAEF6, a', x', y', 0xF9, p'⟩, chgFlat 2 ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, sideCode, UInt16.reduceAdd] at hc0
  generalize hrun : ((CPU.runTo (σ := Plain) 0xAEF6 (m + 45)).run ⟨⟨0xB232, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hc0, hI, h6, h7, h8, h9] until [0xAEF6]
  all_goals
    intros; clear hc0; subst hrun; subst_vars
    first | (exfalso; bv_decide (config := { enums := false })) | call_finish [chgFlat]


/-- The certificate can be chosen separately for each input RAM. This permits
splitting the 255 nonzero high bytes without exceeding the value-set cap. -/
def checked (a : UInt16) (s : UInt8) (b : UInt16) (cfg : Config.C) (cs : Cells) : Bool :=
  let T := cfg.tableWith G0 Smb.prg
  checkM Slice.rom cfg.exitFn cfg.protFn G0 T && cfg.exit == [b] && cfg.prot.isEmpty &&
    entryIn G0 T { topBox a s with cells := cs } && allBoxes T segBoxOk &&
    (List.range 65536).all (fun n => !(!(T.at n.toUInt16).isEmpty) || dV [a,b] n.toUInt16)

def Covered (a : UInt16) (s : UInt8) (b : UInt16) (r : Ram) : Prop :=
  ∃ cfg cs, checked a s b cfg cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true

theorem piece (fuel : Nat) {a b : UInt16} {s u : UInt8} {P Q : Plan.Core → Prop} {f : Ram → Ram}
    (pre : ∀ c, P c → At a s c ∧ Covered a s b c.p.ram)
    (call : ∀ c, P c → Code Slice.rom c.p → (c.p.regs.p &&& 4 == 0) = false →
      ∃ j A X Y p cyc, ((CPU.runTo (σ := Plain) b (0 + fuel)).run
        ⟨⟨a, c.p.regs.a, c.p.regs.x, c.p.regs.y, s, c.p.regs.p⟩, c.p.ram, c.p.prg, c.p.cyc, c.p.bad⟩).2 =
        ((CPU.runTo b (j + 0)).run ⟨⟨b,A,X,Y,u,p⟩, f c.p.ram, c.p.prg,cyc,c.p.bad⟩).2 ∧ (p &&& 4 == 0) = false)
    (post : ∀ c d, P c → At b u d → d.p.ram = f c.p.ram → Q d) : Run P [a,b] b Q := by
  intro δ _ t ht
  obtain ⟨hat, cfg, cs, ok, mem⟩ := pre _ ht
  simp only [checked, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨chk, ex⟩, prot⟩, ent⟩, boxes⟩, dom⟩ := ok
  have h : SegOk (fun c => P c ∧ ∀ d ∈ cs, d.2.mem (c.p.ram d.1) = true)
      (fun x => !((cfg.tableWith G0 Smb.prg).at x).isEmpty) b (fun _ d => Q d) := by
    refine seg_of_box chk (fun x hx => by simp [Config.C.exitFn, ex, hx]) ent boxes ?_ ?_
    · rintro c ⟨h,hm⟩
      have atc := (pre c h).1
      refine ⟨atc.code, atc.nmiOff, ⟨atc.pc, atc.sp, rfl,rfl,rfl,pI_mem _ atc.i,atc.i,atc.bad,hm,fun _ => rfl,?_⟩⟩
      intro i hi; simp [Config.C.protFn, Config.inR, prot] at hi
    intro δ' _ v hv k hk hkk hb hc hn
    have ha := (pre _ hv.1).1
    obtain ⟨j,A,X,Y,p,cyc,he,hi⟩ := call _ hv.1 ha.code (beq_false_of_ne ha.i)
    change ((CPU.runTo (σ := Plain) b (0 + fuel)).run
      ⟨⟨a,v.p.regs.a,v.p.regs.x,v.p.regs.y,s,v.p.regs.p⟩,v.p.ram,v.p.prg,v.p.cyc,v.p.bad⟩).2 =
      ((CPU.runTo b (j + 0)).run ⟨⟨b,A,X,Y,u,p⟩,f v.p.ram,v.p.prg,cyc,v.p.bad⟩).2 at he
    rw [← plain_eta' v.p ha.pc ha.sp, runTo_at b (j + 0) _ rfl] at he
    have hp := post_of_call v he rfl ha.bad hk hkk
    refine post _ _ hv.1 ⟨hkk,hc,hb,?_,hn,?_⟩ ?_
    · show (Plan.Mach.run k v).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hi
    · show (Plan.Mach.run k v).p.regs.s = _; rw [hp]
    · show (Plan.Mach.run k v).p.ram = _; rw [hp]; rfl
  exact seg_mono h (dom_of_all dom) (fun _ _ _ h => h) δ t ⟨ht,mem⟩

def cfg (line : String) := Config.parse (line ++ "track 1e0 1ff\ntrack 0 f\ntrack b5\ntrack ce\n" ++ pLine)
def rng (l h : Nat) : VS := .set ((List.range (h-l+1)).map fun n => (n+l).toUInt8)

theorem rng_mem {l h : Nat} {v : UInt8} (hl : l ≤ v.toNat) (hh : v.toNat ≤ h) :
    (rng l h).mem v = true := by
  simp only [rng, VS.mem, List.contains_iff_mem, List.mem_map, List.mem_range]
  refine ⟨v.toNat-l, by omega, ?_⟩
  rw [Nat.sub_add_cancel hl]; exact UInt8.ofNat_toNat

theorem low_ok : checked 0xB04A 0xF7 0xB0E9
    (cfg "entry B04A F7\nexit B0E9\ncell e 1\ncell b5 1-7f\n")
    [(0xe, .set [0x1]), (0xb5, rng 0x1 0x7f)] = true := by native_decide

theorem high_ok : checked 0xB04A 0xF7 0xB0E9
    (cfg "entry B04A F7\nexit B0E9\ncell e 1\ncell b5 80-ff\n")
    [(0xe, .set [0x1]), (0xb5, rng 0x80 0xff)] = true := by native_decide

theorem edge_ok : checked 0xB04A 0xF7 0xB0E9
    (cfg "entry B04A F7\nexit B0E9\ncell e 1\ncell b5 0\ncell ce e4-ff\n")
    [(0xe, .set [0x1]), (0xb5, .set [0x0]), (0xce, rng 0xe4 0xff)] = true := by native_decide

theorem end_ok : checked 0xB04A 0xF7 0xAEF6
    (cfg "entry B04A F7\nexit AEF6\ncell e 1\ncell b5 0\ncell ce 0-e3\ncell 1f8 f5\ncell 1f9 ae\n")
    [(0xe, .set [0x1]), (0xb5, .set [0x0]), (0xce, rng 0x0 0xe3), (0x1f8, .set [0xf5]), (0x1f9, .set [0xae])] = true := by native_decide

theorem side_ok : checked 0xB04A 0xF7 0xB0E9
    (cfg "entry B04A F7\nexit B0E9\ncell e 2\n")
    [(0xe, .set [0x2])] = true := by native_decide

theorem tail_ok : checked 0xB232 0xF5 0xAEF6
    (cfg "entry B232 F5\nexit AEF6\ncell 1f6 8\ncell 1f7 b2\ncell 1f8 f5\ncell 1f9 ae\n")
    [(0x1f6, .set [0x8]), (0x1f7, .set [0xb2]), (0x1f8, .set [0xf5]), (0x1f9, .set [0xae])] = true := by native_decide


theorem rise_cover {r : Ram} (he : r 14 = 1) (h : ¬ (r 0xB5 = 0 ∧ r 0xCE < 0xE4)) :
    Covered 0xB04A 0xF7 0xB0E9 r := by
  have hy := UInt8.toNat_lt (r 0xCE)
  have ht := UInt8.toNat_lt (r 0xB5)
  by_cases hb : r 0xB5 = 0
  · have : 228 ≤ (r 0xCE).toNat := UInt8.le_iff_toNat_le.mp (show (228 : UInt8) ≤ r 0xCE by revert h hb; bv_decide)
    refine ⟨_, _, edge_ok, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by simp [VS.mem, he], by simp [VS.mem,hb], rng_mem (by omega) (by omega)⟩
  have hp : 0 < (r 0xB5).toNat := UInt8.lt_iff_toNat_lt.mp (show (0 : UInt8) < r 0xB5 by revert hb; bv_decide)
  by_cases hl : (r 0xB5).toNat < 128
  · refine ⟨_, _, low_ok, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by simp [VS.mem,he], rng_mem (by omega) (by omega)⟩
  · refine ⟨_, _, high_ok, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by simp [VS.mem,he], rng_mem (by omega) (by omega)⟩

theorem vine_agree (f : Ram → Ram) (r : Ram) : Agree Junk (vineRam f r) (f r) := by
  intro i hi
  simp only [Junk] at hi
  unfold vineRam
  bv_decide

theorem vine_stage {I : Ram → Prop} {r : Ram} {f : Ram → Ram} {pc : UInt16} {s : UInt8}
    {c d : Plan.Core} (h : Stage I r 0xB04A 0xF7 c) (hd : At pc s d)
    (he : d.p.ram = vineRam f c.p.ram) (hk : FnKeeps I f) (hr : RespM f)
    (hs : s = 0xF7 ∨ s = 0xF9) (hf : f = vinePre ∨ f = vineExit) :
    Stage I (f r) pc s d := by
  have hag : Agree Junk d.p.ram (f c.p.ram) := by rw [he]; exact vine_agree _ _
  refine ⟨hd, (agreeM_of_agree hag).trans (hr _ _ h.agree), hk _ _ h.inv hag, ?_⟩
  rw [he]
  have fr := h.frm
  rcases hs with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp [FrameOk, frameS, vineRam, vinePre, vineExit, chgAreaMode, Ram.set] at fr ⊢ <;> (first | exact fr | exact fr.2.2)

theorem vinePre_resp : RespM vinePre := by
  intro r t h i hi
  simp only [vinePre, Ram.set, h i hi]

theorem vineExit_resp : RespM vineExit := by
  intro r t h i hi
  have hn : i ≠ 0x774 := by intro e; subst i; cases hi
  simp only [vineExit, chgAreaMode, Ram.set, hn, ite_false, h i hi]

theorem vine_rise {I : Ram → Prop} (hk : FnKeeps I vinePre) (r : Ram) (he : r 14 = 1)
    (h : ¬ (r 0xB5 = 0 ∧ r 0xCE < 0xE4)) :
    StSeg I r 0xB04A 0xF7 (vinePre r) 0xB0E9 0xF7 := by
  have input : ∀ c, Stage I r 0xB04A 0xF7 c →
      c.p.ram 14 = 1 ∧ ¬ (c.p.ram 0xB5 = 0 ∧ c.p.ram 0xCE < 0xE4) := by
    intro c hp
    rw [hp.agree 14 mc, hp.agree 0xB5 mc, hp.agree 0xCE mc]; exact ⟨he,h⟩
  refine piece 45 (f := vineRam vinePre) (u := 0xF7)
    (fun c hp => ⟨hp.here,rise_cover (input c hp).1 (input c hp).2⟩) ?_
    (fun _ _ hp hd eq => vine_stage hp hd eq hk vinePre_resp (.inl rfl) (.inl rfl))
  intro c hp hc hi
  obtain ⟨g,j,_,a,_⟩ := rom_pipeRout
  exact rise_call 0 _ _ _ _ _ _ _ _
    (codeAt_rom hc g (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc j (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc a (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rom.1 (Nat.le_of_ble_eq_true rfl))
    hi (input c hp).1 (input c hp).2

theorem vine_end {I : Ram → Prop} (hk : FnKeeps I vineExit) (r : Ram) (he : r 14 = 1)
    (h : r 0xB5 = 0 ∧ r 0xCE < 0xE4) :
    StSeg I r 0xB04A 0xF7 (vineExit r) 0xAEF6 0xF9 := by
  have input : ∀ c, Stage I r 0xB04A 0xF7 c →
      c.p.ram 14 = 1 ∧ c.p.ram 0xB5 = 0 ∧ c.p.ram 0xCE < 0xE4 ∧
      c.p.ram 0x1F8 = 0xF5 ∧ c.p.ram 0x1F9 = 0xAE := by
    intro c hp
    rw [hp.agree 14 mc, hp.agree 0xB5 mc, hp.agree 0xCE mc]
    exact ⟨he,h.1,h.2,hp.frm (0x1F8,0xF5) (by decide),hp.frm (0x1F9,0xAE) (by decide)⟩
  refine piece 45 (s := 0xF7) (f := vineRam vineExit) (u := 0xF9) ?_ ?_
    (fun _ _ hp hd eq => vine_stage hp hd eq hk vineExit_resp (.inr rfl) (.inr rfl))
  · intro c hp
    obtain ⟨e,b,y,l,u⟩ := input c hp
    refine ⟨hp.here,_,_,end_ok,?_⟩
    have hy : (c.p.ram 0xCE).toNat < 228 := UInt8.lt_iff_toNat_lt.mp y
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by simp [VS.mem,e], by simp [VS.mem,b], rng_mem (by omega) (by omega),
      by simp [VS.mem,l], by simp [VS.mem,u]⟩
  intro c hp hc hi
  obtain ⟨e,b,y,l,u⟩ := input c hp
  obtain ⟨g,j,_⟩ := rom_pipeRout
  exact exit_call 0 _ _ _ _ _ _ _ _
    (codeAt_rom hc g (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc j (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc rom.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc rom.2.1 (Nat.le_of_ble_eq_true rfl))
    hi e b y l u

end RoutOneTwo

theorem done_rout1 {I E₀ E₁ E₂ : Ram → Prop} {F : Fns} (H : Hyps I E₀ E₁ E₂ F)
    (hp : FnKeeps I vinePre) (hx : FnKeeps I vineExit) (r : Ram) (he : r 14 = 1) :
    RunC (Stage I r 0xB04A 0xF7) VR 0xAEF6 (Stage I (vineApply F r) 0xAEF6 0xF9) := by
  unfold vineApply
  split
  · exact (Run.toC (RoutOneTwo.vine_end hx r he (by assumption))).dom (by decide)
  · exact ((Run.toC (RoutOneTwo.vine_rise hp r he (by assumption))).then
      (ctrl_run H (vinePre r))).dom (by decide)

#print axioms done_rout1
end Smb.Sim
