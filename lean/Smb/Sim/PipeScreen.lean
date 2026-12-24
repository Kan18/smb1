import Smb.Model.Game.PipeScreenRows
import Smb.Routine.ParserSliceGlue
import Smb.Slice.Frame41
import Smb.Model.Game.BonusCoinLink

namespace Smb.Sim.PipeScreen
open Smb.Abs Smb.Plan Smb.Movement Smb.Slice Smb.Routine.ParserSlice
open Smb.Model.Game.PipeScreen Smb.Model.Game Smb.Model.Play

private def referenceTile (a : Nat) : UInt8 :=
  let offset := a - (if a < 0x5D0 then 0x500 else 0x5D0)
  Smb.Goal.BonusRoom.bonusMap.tile (offset%16 + (if a < 0x5D0 then 0 else 16)) (offset/16)

private def column (a : Nat) : Nat := ((a-0x500)%208)%16 + (if a < 0x5D0 then 0 else 16)

def columnsDone (k : Nat) : Nat := 2 * min 12 (k-5)
def roomByte (k a : Nat) : UInt8 := if column a < columnsDone k then referenceTile a else 0

def stageKey (k : Nat) : UInt8 × UInt8 × UInt8 :=
  if k < 5 then (1,([1,2,3,4,6] : List UInt8).getD k 0,11)
  else if k < 17 then (1,8,(16-k).toUInt8)
  else if k < 21 then (1,(k-8).toUInt8,0xFF)
  else if k = 21 then (2,12,0xFF) else (3,12,0xFF)

def key (r : Ram) := (r 0x772, r 0x73C, r 0x71E)

/-- The actual shell cut has Z set and N clear from the AND on the pause bit.
Check both carry, overflow and decimal-bit values; interrupts masked, U set. -/
def statuses : List UInt8 := ((List.range 128).map Nat.toUInt8).filter (fun p => p &&& 6 == 6)

def checkRow (k : Nat) (row : Row) (p : UInt8) : Bool :=
  let m := result row p
  let before := stageKey k
  let input : Ram := fun a =>
    if a == 0x772 then before.1 else if a == 0x73C then before.2.1 else if a == 0x71E then before.2.2 else 0
  kChk Slice.rom 0x8178 row.fuel (machine row p) &&
    key (output m input) == stageKey (k+1) &&
    (List.range 416).all fun j =>
      let a := (0x500+j).toUInt16
      (if m.known a then m.get a else roomByte k (0x500+j)) == roomByte (k+1) (0x500+j)

theorem checked : (List.range 22).all (fun k => statuses.all (checkRow k rows[k]!)) = true := by
  native_decide

variable {δ : Type} [Device δ]

/-- The checked interpreter follows physical instructions on every device.
The very first tail hit is exactly at the checked fuel. -/
theorem walk (rom : Ram) (stop : UInt16) (n : Nat) (m : KS) (t : Plan.Mach δ)
    (h : KM rom m t.p) (r : Ram) (fr : KFrame m r t.p)
    (c : kChk rom stop n m = true) :
    let out := Plan.Mach.run n t
    KM rom (kRun rom n m) out.p ∧ KFrame (kRun rom n m) r out.p ∧
      out.p.regs.pc = stop ∧ out.ctrl = t.ctrl ∧ ∀ i < n, (Plan.Mach.run i t).p.regs.pc ≠ stop := by
  induction n generalizing m t with
  | zero => exact ⟨h,fr,h.pc.trans (beq_iff_eq.mp c),rfl,fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨⟨ok,away⟩,rest⟩ := (by simpa only [kChk,Bool.and_eq_true,bne_iff_ne] using c :
      (kOK rom m = true ∧ m.regs.pc ≠ stop) ∧ kChk rom stop n (kStep rom m) = true)
    have hp := kSim_step rom h ok
    have eq := Smb.Mach.step_p t hp.bad
    have ctrl := Smb.Mach.step_ctrl t hp.bad
    have hf := kFrame_step h fr ok
    rw [← eq] at hp hf
    obtain ⟨post,frame,pc,ctl,early⟩ := ih _ _ hp hf rest
    exact ⟨post,frame,pc,ctl.trans ctrl,fun i hi => by
      cases i with
      | zero => exact fun e => away (h.pc.symm.trans e)
      | succ j => exact early j (by omega)⟩

/-- Input condition at the shared game-mode dispatch. Unlisted addresses
and all three data registers have arbitrary values. -/
structure Admitted (row : Row) (s : Plain) : Prop where
  pc : s.regs.pc = 0x8175
  sp : s.regs.s = 0xFB
  status : s.regs.p ∈ statuses
  code : Code Slice.rom s
  good : s.bad = false
  cells : ∀ a v, (a,v) ∈ row.cells → s.ram (a &&& 0x7FF) = v

theorem admitted_machine {row : Row} {s : Plain} (h : Admitted row s) :
    KM Slice.rom (machine row s.regs.p) s := by
  refine { pc := h.pc, s := h.sp, p := rfl, a := fun hx => Bool.noConfusion hx,
           x := fun hx => Bool.noConfusion hx, y := fun hx => Bool.noConfusion hx, code := h.code,
           bad := h.good, ram := ?_ }
  intro i hi
  obtain ⟨a,d,mem,addr,val⟩ := ramOfL_spec row.cells i hi
  change s.ram (i &&& 0x7FF) = (ramOfL row.cells).getD _ 0
  rw [val,← addr]; exact h.cells _ _ mem

private theorem mask_small {a : UInt16} (lo : a < 0x800) : a &&& 0x7FF = a := by
  revert lo; bv_decide

def RoomAt (k : Nat) (r : Ram) : Prop :=
  ∀ j < 416, r (0x500+j).toUInt16 = roomByte k (0x500+j)

/-- Exact RAM, room contents and charge-relevant rank fields at the NMI
tail of each of the 22 successive game-dispatch bodies. -/
theorem body (k : Fin 22) (t : Plan.Mach δ) (h : Admitted rows[k.val]! t.p)
    (rank : key t.p.ram = stageKey k) (room : RoomAt k t.p.ram) :
    let row := rows[k.val]!
    let out := Plan.Mach.run row.fuel t
    let m := result row t.p.regs.p
    out.p.regs.pc = 0x8178 ∧ out.p.bad = false ∧ out.ctrl = t.ctrl ∧
      (∀ i < row.fuel, (Plan.Mach.run i t).p.regs.pc ≠ 0x8178) ∧
      (∀ a : UInt16, a < 0x800 → out.p.ram a = output m t.p.ram a) ∧
      key out.p.ram = stageKey (k+1 : Nat) ∧ RoomAt (k+1 : Nat) out.p.ram := by
  let row := rows[k.val]!
  let p := t.p.regs.p
  let m := result row p
  have pass := List.all_eq_true.mp (List.all_eq_true.mp checked k.val (List.mem_range.mpr k.isLt)) p h.status
  obtain ⟨⟨ok,keyOk⟩,bytes⟩ := (by simpa only [checkRow,Bool.and_eq_true,beq_iff_eq] using pass :
    (kChk Slice.rom 0x8178 row.fuel (machine row p) = true ∧
      key (output m (fun a => if a == 0x772 then (stageKey k).1 else if a == 0x73C then (stageKey k).2.1
        else if a == 0x71E then (stageKey k).2.2 else 0)) = stageKey (k.val+1)) ∧ _)
  obtain ⟨post,frame,pc,ctrl,early⟩ := walk Slice.rom _ _ _ t (admitted_machine h) t.p.ram (fun _ _ => rfl) ok
  have eq (a : UInt16) (lo : a < 0x800) :
      (Plan.Mach.run row.fuel t).p.ram a = output m t.p.ram a := by
    have mask := mask_small lo
    by_cases knows : m.known a = true
    · have hit : (Plan.Mach.run row.fuel t).p.ram (a &&& 0x7FF) = m.get a := post.ram a knows
      rw [mask] at hit; simpa [output,knows] using hit
    · have no : m.known a = false := by simpa using knows
      simpa [output,no,mask] using frame a no
  refine ⟨pc,post.bad,ctrl,early,eq,?_,?_⟩
  · change key (Plan.Mach.run row.fuel t).p.ram = _
    rw [← keyOk]
    have h1 := congrArg Prod.fst rank
    have h2 := congrArg (fun v : UInt8 × UInt8 × UInt8 => v.2.1) rank
    have h3 := congrArg (fun v : UInt8 × UInt8 × UInt8 => v.2.2) rank
    change t.p.ram 0x772 = _ at h1
    change t.p.ram 0x73C = _ at h2
    change t.p.ram 0x71E = _ at h3
    simp [key,eq _ (by decide : (0x772:UInt16) < 0x800),eq _ (by decide : (0x73C:UInt16) < 0x800),
      eq _ (by decide : (0x71E:UInt16) < 0x800),output,h1,h2,h3]
  · intro j hj
    have lo : (0x500+j).toUInt16 < 0x800 := by
      rw [UInt16.lt_iff_toNat_lt]; change (0x500+j)%65536 < 0x800; omega
    have b := List.all_eq_true.mp bytes j (List.mem_range.mpr hj)
    change (Plan.Mach.run row.fuel t).p.ram _ = _
    rw [eq _ lo]; change (if m.known _ then _ else _) = _
    rw [room _ hj]; exact beq_iff_eq.mp b

#print axioms body
end Smb.Sim.PipeScreen
