import Smb.Hardware.BodyExec0
import Smb.Hardware.BodyExec1
import Smb.Hardware.BodyExec2
import Smb.Hardware.BodyExec3
import Smb.Hardware.PpuReach
import Smb.Hardware.Hyp
import Std.Tactic.BVDecide

/-!
# `HBody`

`BodyExec*` takes every opcode but the twelve absolute read-modify-writes from `A` to `B`. For
those twelve:

* stage `C` (the invariant, hijack flag, `dead = 0`, ROM) holds after any of them, which
  is the first half of `HBody`;
* when the instruction starts in ROM, its operand bytes are ROM (or RAM, after a wrap at
  `$FFFF`), so its effective address is the one `RmwCtrlN` computes; when that is not PPU
  register 0, both writes keep `A`.
-/
namespace Smb.Hardware.BodyRun
open Smb
set_option maxRecDepth 20000

def C (h : Bool) (P : ByteArray) (o : Obs) : Prop :=
  Ppu.PpuOk o.w.nes ∧ o.hij = h ∧ o.w.nes.dead = 0 ∧ o.w.nes.prg = P

/-- A byte of RAM or ROM, given both. -/
def memR (R P : ByteArray) (a : UInt16) : UInt8 :=
  if a < 0x2000 then R.get! (a &&& 0x7FF).toNat else P.get! (a &&& 0x7FFF).toNat

/-- `A`, with the RAM, `x` and `pc` fixed. -/
def F (h : Bool) (P R : ByteArray) (X : UInt8) (p : UInt16) (o : Obs) : Prop :=
  A h P o ∧ o.w.nes.ram = R ∧ o.w.nes.x = X ∧ o.w.nes.pc = p

/-- The addresses an instruction starting in ROM fetches from: ROM, or RAM after a wrap. -/
def Fetchable (p : UInt16) : Prop := p < 0x2000 ∨ 0x8000 ≤ p

theorem bc {h : Bool} {P : ByteArray} {o : Obs} (x : B h P o) : C h P o :=
  ⟨x.1, x.2.2.2.1, x.2.2.2.2⟩

theorem ac {h : Bool} {P : ByteArray} {o : Obs} (x : A h P o) : C h P o := bc (ab x)

namespace Run
variable {h : Bool} {P : ByteArray}

theorem mono {α : Type} {m : StateM Obs α} {Pre Pre' Post Post' : Obs → Prop} (hm : Run m Pre Post)
    (h1 : ∀ x, Pre' x → Pre x) (h2 : ∀ x, Post x → Post' x) : Run m Pre' Post' :=
  ⟨fun x hx => h2 _ (hm.h x (h1 x hx))⟩

theorem bindV {α β : Type} {m : StateM Obs α} {f : α → StateM Obs β} {Pre Post : Obs → Prop}
    {Mid : α → Obs → Prop} (hm : ∀ x, Pre x → Mid (m.run x).1 (m.run x).2)
    (hf : ∀ a, Run (f a) (Mid a) Post) : Run (m >>= f) Pre Post :=
  ⟨fun x hx => (hf (m.run x).1).h _ (hm x hx)⟩

theorem modRegsC (f : Regs → Regs) : Run (CPU.modRegs (σ := Obs) f) (C h P) (C h P) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, h1, h2, h3⟩ => ?_⟩
  obtain ⟨⟨o1, _⟩, _⟩ := Ppu.all_holds.free n (f (Bus.regs n)) false 0 ok
  exact ⟨o1, h1, h2, h3⟩

theorem unsupportedC : Run (CPU.unsupported (σ := Obs)) (C h P) (C h P) := by
  refine ⟨fun ⟨⟨n, fl⟩, log, hij, cn⟩ ⟨ok, h1, h2, h3⟩ => ?_⟩
  obtain ⟨_, ⟨o1, _⟩, _⟩ := Ppu.all_holds.free n (Bus.regs n) false 0 ok
  exact ⟨o1, h1, h2, h3⟩

theorem wrC (a : UInt16) (b : UInt8) : Run (CPU.wr (σ := Obs) a b) (C h P) (C h P) := by
  refine ⟨fun ⟨⟨n, f⟩, log, hij, cn⟩ ⟨ok, h1, h2, h3⟩ => ?_⟩
  obtain ⟨_, w2, _, _, _, w6⟩ := Keep.wrS_f n a b h2
  exact ⟨(Ppu.all_holds.write n a b ok).1, h1, w6, by show (NES.wrS n a b).prg = P; rw [w2]; exact h3⟩

theorem wrAC (a : UInt16) (b : UInt8) : Run (CPU.wr (σ := Obs) a b) (A h P) (C h P) :=
  mono (wrAB a b) (fun _ x => x) (fun _ x => bc x)

theorem fetchA : Run (CPU.fetch (σ := Obs)) (A h P) (A h P) := by
  unfold CPU.fetch
  exact Run.bind Run.getRegs (fun _ => Run.bind (modRegsA _) (fun _ => rdA _))
theorem fetch16A : Run (CPU.fetch16 (σ := Obs)) (A h P) (A h P) := by
  unfold CPU.fetch16
  exact Run.bind fetchA (fun _ => Run.bind fetchA (fun _ => Run.pure _))
theorem aAbsA : Run (CPU.aAbs (σ := Obs)) (A h P) (A h P) := fetch16A
theorem aAbsXA : Run (CPU.aAbsX (σ := Obs) true) (A h P) (A h P) := by
  unfold CPU.aAbsX CPU.aAbsI CPU.dummyRdIf
  refine Run.bind Run.getRegs (fun _ => Run.bind fetch16A (fun _ => Run.bind ?_ (fun _ => Run.pure _)))
  split
  · exact Run.bind (rdA _) (fun _ => Run.pure _)
  · exact Run.pure _

theorem shiftS {S : Obs → Prop} (hm : ∀ f, Run (CPU.modRegs (σ := Obs) f) S S) (k : Nat) (v : UInt8) :
    Run (CPU.shiftOp (σ := Obs) k v) S S := by
  unfold CPU.shiftOp CPU.setNZ
  refine Run.bind Run.getRegs (fun _ => ?_)
  split <;> dsimp only <;> first
    | exact Run.bind (hm _) (fun _ => Run.bind (hm _) (fun _ => Run.pure _))
    | exact Run.bind (hm _) (fun _ => Run.pure _)

theorem fetchV (R : ByteArray) (X : UInt8) (p : UInt16) (hp : Fetchable p) :
    ∀ x, F h P R X p x → (fun v o => v = memR R P p ∧ F h P R X (p + 1) o)
      ((CPU.fetch (σ := Obs)).run x).1 ((CPU.fetch (σ := Obs)).run x).2 := by
  intro ⟨⟨n, f⟩, log, hij, cn⟩ ⟨hA, hR, hX, hpc⟩
  have hA' := (fetchA (h := h) (P := P)).h _ hA
  dsimp only at hR hX hpc
  subst hR hX hpc
  let n' : NES := Bus.setRegs n { Bus.regs n with pc := n.pc + 1 }
  have e1 : ((CPU.fetch (σ := Obs)).run ⟨⟨n, f⟩, log, hij, cn⟩).1 = (NES.rdS n' n.pc).1 := rfl
  have e2 : ((CPU.fetch (σ := Obs)).run ⟨⟨n, f⟩, log, hij, cn⟩).2.w.nes = (NES.rdS n' n.pc).2 := rfl
  have hr := Keep.rdS_f n' n.pc
  have hg := Keep.rdS_regs n' n.pc
  have hP : n'.prg = P := hA.2.2.2.2
  refine ⟨?_, hA', ?_, ?_, ?_⟩
  · rw [e1]
    unfold memR
    rcases hp with hp | hp
    · rw [if_pos hp, hr.2.2.2.2.2.2.1 hp]; rfl
    · have : ¬ n.pc < 0x2000 := by bv_decide (config := { enums := false })
      rw [if_neg this, hr.2.2.2.2.2.2.2 hp, hP]
  · rw [e2, hr.1]; rfl
  · rw [e2]; exact congrArg Regs.x hg
  · rw [e2]; exact congrArg Regs.pc hg

/-- The tail of `stepQ`. -/
theorem tailC : Run (do if (← CPU.getRegs (σ := Obs)).p &&& CPU.FI == 0 then CPU.unsupported) (C h P) (C h P) :=
  Run.bind Run.getRegs (fun _ => Run.ite unsupportedC (Run.pure _))

theorem tailB : Run (do if (← CPU.getRegs (σ := Obs)).p &&& CPU.FI == 0 then CPU.unsupported) (B h P) (B h P) :=
  Run.bind Run.getRegs (fun _ => Run.ite unsupportedB (Run.pure _))


theorem pre_fact {α : Type} {m : StateM Obs α} {c : Prop} {Pre Post : Obs → Prop} (hm : c → Run m Pre Post) :
    Run m (fun o => c ∧ Pre o) Post :=
  ⟨fun x hx => (hm hx.1).h x hx.2⟩

/-- A read-modify-write, in the body: it stays in `C`. -/
theorem rmwC (a : UInt16) (k : Nat) : Run (CPU.rmw (σ := Obs) a k) (A h P) (C h P) := by
  unfold CPU.rmw
  exact Run.bind (rdA a) (fun v => Run.bind (wrAC a v) (fun _ => Run.bind (shiftS modRegsC k v) (fun _ => wrC _ _)))

/-- A read-modify-write of an address that is not PPU register 0 keeps `A`. -/
theorem rmwA (a : UInt16) (k : Nat) (hc : ¬ NesNmi.CtrlA a) : Run (CPU.rmw (σ := Obs) a k) (A h P) (A h P) := by
  unfold CPU.rmw
  exact Run.bind (rdA a) (fun v => Run.bind (wrA a v hc) (fun _ => Run.bind (shiftS modRegsA k v) (fun _ => wrA _ _ hc)))

theorem rmwC_0e : Run (CPU.exec (σ := Obs) 0x0E) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsA (fun a => rmwC a 0)
theorem rmwC_1e : Run (CPU.exec (σ := Obs) 0x1E) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsXA (fun a => rmwC a 0)
theorem rmwC_2e : Run (CPU.exec (σ := Obs) 0x2E) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsA (fun a => rmwC a 2)
theorem rmwC_3e : Run (CPU.exec (σ := Obs) 0x3E) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsXA (fun a => rmwC a 2)
theorem rmwC_4e : Run (CPU.exec (σ := Obs) 0x4E) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsA (fun a => rmwC a 1)
theorem rmwC_5e : Run (CPU.exec (σ := Obs) 0x5E) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsXA (fun a => rmwC a 1)
theorem rmwC_6e : Run (CPU.exec (σ := Obs) 0x6E) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsA (fun a => rmwC a 3)
theorem rmwC_7e : Run (CPU.exec (σ := Obs) 0x7E) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsXA (fun a => rmwC a 3)
theorem rmwC_ce : Run (CPU.exec (σ := Obs) 0xCE) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsA (fun a => rmwC a 5)
theorem rmwC_de : Run (CPU.exec (σ := Obs) 0xDE) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsXA (fun a => rmwC a 5)
theorem rmwC_ee : Run (CPU.exec (σ := Obs) 0xEE) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsA (fun a => rmwC a 4)
theorem rmwC_fe : Run (CPU.exec (σ := Obs) 0xFE) (A h P) (C h P) := by
  simp (config := {decide := true}) only [CPU.exec]; exact Run.bind aAbsXA (fun a => rmwC a 4)

theorem execC (op : UInt8) : Run (CPU.exec (σ := Obs) op) (A h P) (C h P) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := op
  match n, hn with
  | 0, _ => exact Run.mono (exec_00 h P) (fun _ x => x) (fun _ x => bc x)
  | 1, _ => exact Run.mono (exec_01 h P) (fun _ x => x) (fun _ x => bc x)
  | 2, _ => exact Run.mono (exec_02 h P) (fun _ x => x) (fun _ x => bc x)
  | 3, _ => exact Run.mono (exec_03 h P) (fun _ x => x) (fun _ x => bc x)
  | 4, _ => exact Run.mono (exec_04 h P) (fun _ x => x) (fun _ x => bc x)
  | 5, _ => exact Run.mono (exec_05 h P) (fun _ x => x) (fun _ x => bc x)
  | 6, _ => exact Run.mono (exec_06 h P) (fun _ x => x) (fun _ x => bc x)
  | 7, _ => exact Run.mono (exec_07 h P) (fun _ x => x) (fun _ x => bc x)
  | 8, _ => exact Run.mono (exec_08 h P) (fun _ x => x) (fun _ x => bc x)
  | 9, _ => exact Run.mono (exec_09 h P) (fun _ x => x) (fun _ x => bc x)
  | 10, _ => exact Run.mono (exec_0a h P) (fun _ x => x) (fun _ x => bc x)
  | 11, _ => exact Run.mono (exec_0b h P) (fun _ x => x) (fun _ x => bc x)
  | 12, _ => exact Run.mono (exec_0c h P) (fun _ x => x) (fun _ x => bc x)
  | 13, _ => exact Run.mono (exec_0d h P) (fun _ x => x) (fun _ x => bc x)
  | 14, _ => exact rmwC_0e
  | 15, _ => exact Run.mono (exec_0f h P) (fun _ x => x) (fun _ x => bc x)
  | 16, _ => exact Run.mono (exec_10 h P) (fun _ x => x) (fun _ x => bc x)
  | 17, _ => exact Run.mono (exec_11 h P) (fun _ x => x) (fun _ x => bc x)
  | 18, _ => exact Run.mono (exec_12 h P) (fun _ x => x) (fun _ x => bc x)
  | 19, _ => exact Run.mono (exec_13 h P) (fun _ x => x) (fun _ x => bc x)
  | 20, _ => exact Run.mono (exec_14 h P) (fun _ x => x) (fun _ x => bc x)
  | 21, _ => exact Run.mono (exec_15 h P) (fun _ x => x) (fun _ x => bc x)
  | 22, _ => exact Run.mono (exec_16 h P) (fun _ x => x) (fun _ x => bc x)
  | 23, _ => exact Run.mono (exec_17 h P) (fun _ x => x) (fun _ x => bc x)
  | 24, _ => exact Run.mono (exec_18 h P) (fun _ x => x) (fun _ x => bc x)
  | 25, _ => exact Run.mono (exec_19 h P) (fun _ x => x) (fun _ x => bc x)
  | 26, _ => exact Run.mono (exec_1a h P) (fun _ x => x) (fun _ x => bc x)
  | 27, _ => exact Run.mono (exec_1b h P) (fun _ x => x) (fun _ x => bc x)
  | 28, _ => exact Run.mono (exec_1c h P) (fun _ x => x) (fun _ x => bc x)
  | 29, _ => exact Run.mono (exec_1d h P) (fun _ x => x) (fun _ x => bc x)
  | 30, _ => exact rmwC_1e
  | 31, _ => exact Run.mono (exec_1f h P) (fun _ x => x) (fun _ x => bc x)
  | 32, _ => exact Run.mono (exec_20 h P) (fun _ x => x) (fun _ x => bc x)
  | 33, _ => exact Run.mono (exec_21 h P) (fun _ x => x) (fun _ x => bc x)
  | 34, _ => exact Run.mono (exec_22 h P) (fun _ x => x) (fun _ x => bc x)
  | 35, _ => exact Run.mono (exec_23 h P) (fun _ x => x) (fun _ x => bc x)
  | 36, _ => exact Run.mono (exec_24 h P) (fun _ x => x) (fun _ x => bc x)
  | 37, _ => exact Run.mono (exec_25 h P) (fun _ x => x) (fun _ x => bc x)
  | 38, _ => exact Run.mono (exec_26 h P) (fun _ x => x) (fun _ x => bc x)
  | 39, _ => exact Run.mono (exec_27 h P) (fun _ x => x) (fun _ x => bc x)
  | 40, _ => exact Run.mono (exec_28 h P) (fun _ x => x) (fun _ x => bc x)
  | 41, _ => exact Run.mono (exec_29 h P) (fun _ x => x) (fun _ x => bc x)
  | 42, _ => exact Run.mono (exec_2a h P) (fun _ x => x) (fun _ x => bc x)
  | 43, _ => exact Run.mono (exec_2b h P) (fun _ x => x) (fun _ x => bc x)
  | 44, _ => exact Run.mono (exec_2c h P) (fun _ x => x) (fun _ x => bc x)
  | 45, _ => exact Run.mono (exec_2d h P) (fun _ x => x) (fun _ x => bc x)
  | 46, _ => exact rmwC_2e
  | 47, _ => exact Run.mono (exec_2f h P) (fun _ x => x) (fun _ x => bc x)
  | 48, _ => exact Run.mono (exec_30 h P) (fun _ x => x) (fun _ x => bc x)
  | 49, _ => exact Run.mono (exec_31 h P) (fun _ x => x) (fun _ x => bc x)
  | 50, _ => exact Run.mono (exec_32 h P) (fun _ x => x) (fun _ x => bc x)
  | 51, _ => exact Run.mono (exec_33 h P) (fun _ x => x) (fun _ x => bc x)
  | 52, _ => exact Run.mono (exec_34 h P) (fun _ x => x) (fun _ x => bc x)
  | 53, _ => exact Run.mono (exec_35 h P) (fun _ x => x) (fun _ x => bc x)
  | 54, _ => exact Run.mono (exec_36 h P) (fun _ x => x) (fun _ x => bc x)
  | 55, _ => exact Run.mono (exec_37 h P) (fun _ x => x) (fun _ x => bc x)
  | 56, _ => exact Run.mono (exec_38 h P) (fun _ x => x) (fun _ x => bc x)
  | 57, _ => exact Run.mono (exec_39 h P) (fun _ x => x) (fun _ x => bc x)
  | 58, _ => exact Run.mono (exec_3a h P) (fun _ x => x) (fun _ x => bc x)
  | 59, _ => exact Run.mono (exec_3b h P) (fun _ x => x) (fun _ x => bc x)
  | 60, _ => exact Run.mono (exec_3c h P) (fun _ x => x) (fun _ x => bc x)
  | 61, _ => exact Run.mono (exec_3d h P) (fun _ x => x) (fun _ x => bc x)
  | 62, _ => exact rmwC_3e
  | 63, _ => exact Run.mono (exec_3f h P) (fun _ x => x) (fun _ x => bc x)
  | 64, _ => exact Run.mono (exec_40 h P) (fun _ x => x) (fun _ x => bc x)
  | 65, _ => exact Run.mono (exec_41 h P) (fun _ x => x) (fun _ x => bc x)
  | 66, _ => exact Run.mono (exec_42 h P) (fun _ x => x) (fun _ x => bc x)
  | 67, _ => exact Run.mono (exec_43 h P) (fun _ x => x) (fun _ x => bc x)
  | 68, _ => exact Run.mono (exec_44 h P) (fun _ x => x) (fun _ x => bc x)
  | 69, _ => exact Run.mono (exec_45 h P) (fun _ x => x) (fun _ x => bc x)
  | 70, _ => exact Run.mono (exec_46 h P) (fun _ x => x) (fun _ x => bc x)
  | 71, _ => exact Run.mono (exec_47 h P) (fun _ x => x) (fun _ x => bc x)
  | 72, _ => exact Run.mono (exec_48 h P) (fun _ x => x) (fun _ x => bc x)
  | 73, _ => exact Run.mono (exec_49 h P) (fun _ x => x) (fun _ x => bc x)
  | 74, _ => exact Run.mono (exec_4a h P) (fun _ x => x) (fun _ x => bc x)
  | 75, _ => exact Run.mono (exec_4b h P) (fun _ x => x) (fun _ x => bc x)
  | 76, _ => exact Run.mono (exec_4c h P) (fun _ x => x) (fun _ x => bc x)
  | 77, _ => exact Run.mono (exec_4d h P) (fun _ x => x) (fun _ x => bc x)
  | 78, _ => exact rmwC_4e
  | 79, _ => exact Run.mono (exec_4f h P) (fun _ x => x) (fun _ x => bc x)
  | 80, _ => exact Run.mono (exec_50 h P) (fun _ x => x) (fun _ x => bc x)
  | 81, _ => exact Run.mono (exec_51 h P) (fun _ x => x) (fun _ x => bc x)
  | 82, _ => exact Run.mono (exec_52 h P) (fun _ x => x) (fun _ x => bc x)
  | 83, _ => exact Run.mono (exec_53 h P) (fun _ x => x) (fun _ x => bc x)
  | 84, _ => exact Run.mono (exec_54 h P) (fun _ x => x) (fun _ x => bc x)
  | 85, _ => exact Run.mono (exec_55 h P) (fun _ x => x) (fun _ x => bc x)
  | 86, _ => exact Run.mono (exec_56 h P) (fun _ x => x) (fun _ x => bc x)
  | 87, _ => exact Run.mono (exec_57 h P) (fun _ x => x) (fun _ x => bc x)
  | 88, _ => exact Run.mono (exec_58 h P) (fun _ x => x) (fun _ x => bc x)
  | 89, _ => exact Run.mono (exec_59 h P) (fun _ x => x) (fun _ x => bc x)
  | 90, _ => exact Run.mono (exec_5a h P) (fun _ x => x) (fun _ x => bc x)
  | 91, _ => exact Run.mono (exec_5b h P) (fun _ x => x) (fun _ x => bc x)
  | 92, _ => exact Run.mono (exec_5c h P) (fun _ x => x) (fun _ x => bc x)
  | 93, _ => exact Run.mono (exec_5d h P) (fun _ x => x) (fun _ x => bc x)
  | 94, _ => exact rmwC_5e
  | 95, _ => exact Run.mono (exec_5f h P) (fun _ x => x) (fun _ x => bc x)
  | 96, _ => exact Run.mono (exec_60 h P) (fun _ x => x) (fun _ x => bc x)
  | 97, _ => exact Run.mono (exec_61 h P) (fun _ x => x) (fun _ x => bc x)
  | 98, _ => exact Run.mono (exec_62 h P) (fun _ x => x) (fun _ x => bc x)
  | 99, _ => exact Run.mono (exec_63 h P) (fun _ x => x) (fun _ x => bc x)
  | 100, _ => exact Run.mono (exec_64 h P) (fun _ x => x) (fun _ x => bc x)
  | 101, _ => exact Run.mono (exec_65 h P) (fun _ x => x) (fun _ x => bc x)
  | 102, _ => exact Run.mono (exec_66 h P) (fun _ x => x) (fun _ x => bc x)
  | 103, _ => exact Run.mono (exec_67 h P) (fun _ x => x) (fun _ x => bc x)
  | 104, _ => exact Run.mono (exec_68 h P) (fun _ x => x) (fun _ x => bc x)
  | 105, _ => exact Run.mono (exec_69 h P) (fun _ x => x) (fun _ x => bc x)
  | 106, _ => exact Run.mono (exec_6a h P) (fun _ x => x) (fun _ x => bc x)
  | 107, _ => exact Run.mono (exec_6b h P) (fun _ x => x) (fun _ x => bc x)
  | 108, _ => exact Run.mono (exec_6c h P) (fun _ x => x) (fun _ x => bc x)
  | 109, _ => exact Run.mono (exec_6d h P) (fun _ x => x) (fun _ x => bc x)
  | 110, _ => exact rmwC_6e
  | 111, _ => exact Run.mono (exec_6f h P) (fun _ x => x) (fun _ x => bc x)
  | 112, _ => exact Run.mono (exec_70 h P) (fun _ x => x) (fun _ x => bc x)
  | 113, _ => exact Run.mono (exec_71 h P) (fun _ x => x) (fun _ x => bc x)
  | 114, _ => exact Run.mono (exec_72 h P) (fun _ x => x) (fun _ x => bc x)
  | 115, _ => exact Run.mono (exec_73 h P) (fun _ x => x) (fun _ x => bc x)
  | 116, _ => exact Run.mono (exec_74 h P) (fun _ x => x) (fun _ x => bc x)
  | 117, _ => exact Run.mono (exec_75 h P) (fun _ x => x) (fun _ x => bc x)
  | 118, _ => exact Run.mono (exec_76 h P) (fun _ x => x) (fun _ x => bc x)
  | 119, _ => exact Run.mono (exec_77 h P) (fun _ x => x) (fun _ x => bc x)
  | 120, _ => exact Run.mono (exec_78 h P) (fun _ x => x) (fun _ x => bc x)
  | 121, _ => exact Run.mono (exec_79 h P) (fun _ x => x) (fun _ x => bc x)
  | 122, _ => exact Run.mono (exec_7a h P) (fun _ x => x) (fun _ x => bc x)
  | 123, _ => exact Run.mono (exec_7b h P) (fun _ x => x) (fun _ x => bc x)
  | 124, _ => exact Run.mono (exec_7c h P) (fun _ x => x) (fun _ x => bc x)
  | 125, _ => exact Run.mono (exec_7d h P) (fun _ x => x) (fun _ x => bc x)
  | 126, _ => exact rmwC_7e
  | 127, _ => exact Run.mono (exec_7f h P) (fun _ x => x) (fun _ x => bc x)
  | 128, _ => exact Run.mono (exec_80 h P) (fun _ x => x) (fun _ x => bc x)
  | 129, _ => exact Run.mono (exec_81 h P) (fun _ x => x) (fun _ x => bc x)
  | 130, _ => exact Run.mono (exec_82 h P) (fun _ x => x) (fun _ x => bc x)
  | 131, _ => exact Run.mono (exec_83 h P) (fun _ x => x) (fun _ x => bc x)
  | 132, _ => exact Run.mono (exec_84 h P) (fun _ x => x) (fun _ x => bc x)
  | 133, _ => exact Run.mono (exec_85 h P) (fun _ x => x) (fun _ x => bc x)
  | 134, _ => exact Run.mono (exec_86 h P) (fun _ x => x) (fun _ x => bc x)
  | 135, _ => exact Run.mono (exec_87 h P) (fun _ x => x) (fun _ x => bc x)
  | 136, _ => exact Run.mono (exec_88 h P) (fun _ x => x) (fun _ x => bc x)
  | 137, _ => exact Run.mono (exec_89 h P) (fun _ x => x) (fun _ x => bc x)
  | 138, _ => exact Run.mono (exec_8a h P) (fun _ x => x) (fun _ x => bc x)
  | 139, _ => exact Run.mono (exec_8b h P) (fun _ x => x) (fun _ x => bc x)
  | 140, _ => exact Run.mono (exec_8c h P) (fun _ x => x) (fun _ x => bc x)
  | 141, _ => exact Run.mono (exec_8d h P) (fun _ x => x) (fun _ x => bc x)
  | 142, _ => exact Run.mono (exec_8e h P) (fun _ x => x) (fun _ x => bc x)
  | 143, _ => exact Run.mono (exec_8f h P) (fun _ x => x) (fun _ x => bc x)
  | 144, _ => exact Run.mono (exec_90 h P) (fun _ x => x) (fun _ x => bc x)
  | 145, _ => exact Run.mono (exec_91 h P) (fun _ x => x) (fun _ x => bc x)
  | 146, _ => exact Run.mono (exec_92 h P) (fun _ x => x) (fun _ x => bc x)
  | 147, _ => exact Run.mono (exec_93 h P) (fun _ x => x) (fun _ x => bc x)
  | 148, _ => exact Run.mono (exec_94 h P) (fun _ x => x) (fun _ x => bc x)
  | 149, _ => exact Run.mono (exec_95 h P) (fun _ x => x) (fun _ x => bc x)
  | 150, _ => exact Run.mono (exec_96 h P) (fun _ x => x) (fun _ x => bc x)
  | 151, _ => exact Run.mono (exec_97 h P) (fun _ x => x) (fun _ x => bc x)
  | 152, _ => exact Run.mono (exec_98 h P) (fun _ x => x) (fun _ x => bc x)
  | 153, _ => exact Run.mono (exec_99 h P) (fun _ x => x) (fun _ x => bc x)
  | 154, _ => exact Run.mono (exec_9a h P) (fun _ x => x) (fun _ x => bc x)
  | 155, _ => exact Run.mono (exec_9b h P) (fun _ x => x) (fun _ x => bc x)
  | 156, _ => exact Run.mono (exec_9c h P) (fun _ x => x) (fun _ x => bc x)
  | 157, _ => exact Run.mono (exec_9d h P) (fun _ x => x) (fun _ x => bc x)
  | 158, _ => exact Run.mono (exec_9e h P) (fun _ x => x) (fun _ x => bc x)
  | 159, _ => exact Run.mono (exec_9f h P) (fun _ x => x) (fun _ x => bc x)
  | 160, _ => exact Run.mono (exec_a0 h P) (fun _ x => x) (fun _ x => bc x)
  | 161, _ => exact Run.mono (exec_a1 h P) (fun _ x => x) (fun _ x => bc x)
  | 162, _ => exact Run.mono (exec_a2 h P) (fun _ x => x) (fun _ x => bc x)
  | 163, _ => exact Run.mono (exec_a3 h P) (fun _ x => x) (fun _ x => bc x)
  | 164, _ => exact Run.mono (exec_a4 h P) (fun _ x => x) (fun _ x => bc x)
  | 165, _ => exact Run.mono (exec_a5 h P) (fun _ x => x) (fun _ x => bc x)
  | 166, _ => exact Run.mono (exec_a6 h P) (fun _ x => x) (fun _ x => bc x)
  | 167, _ => exact Run.mono (exec_a7 h P) (fun _ x => x) (fun _ x => bc x)
  | 168, _ => exact Run.mono (exec_a8 h P) (fun _ x => x) (fun _ x => bc x)
  | 169, _ => exact Run.mono (exec_a9 h P) (fun _ x => x) (fun _ x => bc x)
  | 170, _ => exact Run.mono (exec_aa h P) (fun _ x => x) (fun _ x => bc x)
  | 171, _ => exact Run.mono (exec_ab h P) (fun _ x => x) (fun _ x => bc x)
  | 172, _ => exact Run.mono (exec_ac h P) (fun _ x => x) (fun _ x => bc x)
  | 173, _ => exact Run.mono (exec_ad h P) (fun _ x => x) (fun _ x => bc x)
  | 174, _ => exact Run.mono (exec_ae h P) (fun _ x => x) (fun _ x => bc x)
  | 175, _ => exact Run.mono (exec_af h P) (fun _ x => x) (fun _ x => bc x)
  | 176, _ => exact Run.mono (exec_b0 h P) (fun _ x => x) (fun _ x => bc x)
  | 177, _ => exact Run.mono (exec_b1 h P) (fun _ x => x) (fun _ x => bc x)
  | 178, _ => exact Run.mono (exec_b2 h P) (fun _ x => x) (fun _ x => bc x)
  | 179, _ => exact Run.mono (exec_b3 h P) (fun _ x => x) (fun _ x => bc x)
  | 180, _ => exact Run.mono (exec_b4 h P) (fun _ x => x) (fun _ x => bc x)
  | 181, _ => exact Run.mono (exec_b5 h P) (fun _ x => x) (fun _ x => bc x)
  | 182, _ => exact Run.mono (exec_b6 h P) (fun _ x => x) (fun _ x => bc x)
  | 183, _ => exact Run.mono (exec_b7 h P) (fun _ x => x) (fun _ x => bc x)
  | 184, _ => exact Run.mono (exec_b8 h P) (fun _ x => x) (fun _ x => bc x)
  | 185, _ => exact Run.mono (exec_b9 h P) (fun _ x => x) (fun _ x => bc x)
  | 186, _ => exact Run.mono (exec_ba h P) (fun _ x => x) (fun _ x => bc x)
  | 187, _ => exact Run.mono (exec_bb h P) (fun _ x => x) (fun _ x => bc x)
  | 188, _ => exact Run.mono (exec_bc h P) (fun _ x => x) (fun _ x => bc x)
  | 189, _ => exact Run.mono (exec_bd h P) (fun _ x => x) (fun _ x => bc x)
  | 190, _ => exact Run.mono (exec_be h P) (fun _ x => x) (fun _ x => bc x)
  | 191, _ => exact Run.mono (exec_bf h P) (fun _ x => x) (fun _ x => bc x)
  | 192, _ => exact Run.mono (exec_c0 h P) (fun _ x => x) (fun _ x => bc x)
  | 193, _ => exact Run.mono (exec_c1 h P) (fun _ x => x) (fun _ x => bc x)
  | 194, _ => exact Run.mono (exec_c2 h P) (fun _ x => x) (fun _ x => bc x)
  | 195, _ => exact Run.mono (exec_c3 h P) (fun _ x => x) (fun _ x => bc x)
  | 196, _ => exact Run.mono (exec_c4 h P) (fun _ x => x) (fun _ x => bc x)
  | 197, _ => exact Run.mono (exec_c5 h P) (fun _ x => x) (fun _ x => bc x)
  | 198, _ => exact Run.mono (exec_c6 h P) (fun _ x => x) (fun _ x => bc x)
  | 199, _ => exact Run.mono (exec_c7 h P) (fun _ x => x) (fun _ x => bc x)
  | 200, _ => exact Run.mono (exec_c8 h P) (fun _ x => x) (fun _ x => bc x)
  | 201, _ => exact Run.mono (exec_c9 h P) (fun _ x => x) (fun _ x => bc x)
  | 202, _ => exact Run.mono (exec_ca h P) (fun _ x => x) (fun _ x => bc x)
  | 203, _ => exact Run.mono (exec_cb h P) (fun _ x => x) (fun _ x => bc x)
  | 204, _ => exact Run.mono (exec_cc h P) (fun _ x => x) (fun _ x => bc x)
  | 205, _ => exact Run.mono (exec_cd h P) (fun _ x => x) (fun _ x => bc x)
  | 206, _ => exact rmwC_ce
  | 207, _ => exact Run.mono (exec_cf h P) (fun _ x => x) (fun _ x => bc x)
  | 208, _ => exact Run.mono (exec_d0 h P) (fun _ x => x) (fun _ x => bc x)
  | 209, _ => exact Run.mono (exec_d1 h P) (fun _ x => x) (fun _ x => bc x)
  | 210, _ => exact Run.mono (exec_d2 h P) (fun _ x => x) (fun _ x => bc x)
  | 211, _ => exact Run.mono (exec_d3 h P) (fun _ x => x) (fun _ x => bc x)
  | 212, _ => exact Run.mono (exec_d4 h P) (fun _ x => x) (fun _ x => bc x)
  | 213, _ => exact Run.mono (exec_d5 h P) (fun _ x => x) (fun _ x => bc x)
  | 214, _ => exact Run.mono (exec_d6 h P) (fun _ x => x) (fun _ x => bc x)
  | 215, _ => exact Run.mono (exec_d7 h P) (fun _ x => x) (fun _ x => bc x)
  | 216, _ => exact Run.mono (exec_d8 h P) (fun _ x => x) (fun _ x => bc x)
  | 217, _ => exact Run.mono (exec_d9 h P) (fun _ x => x) (fun _ x => bc x)
  | 218, _ => exact Run.mono (exec_da h P) (fun _ x => x) (fun _ x => bc x)
  | 219, _ => exact Run.mono (exec_db h P) (fun _ x => x) (fun _ x => bc x)
  | 220, _ => exact Run.mono (exec_dc h P) (fun _ x => x) (fun _ x => bc x)
  | 221, _ => exact Run.mono (exec_dd h P) (fun _ x => x) (fun _ x => bc x)
  | 222, _ => exact rmwC_de
  | 223, _ => exact Run.mono (exec_df h P) (fun _ x => x) (fun _ x => bc x)
  | 224, _ => exact Run.mono (exec_e0 h P) (fun _ x => x) (fun _ x => bc x)
  | 225, _ => exact Run.mono (exec_e1 h P) (fun _ x => x) (fun _ x => bc x)
  | 226, _ => exact Run.mono (exec_e2 h P) (fun _ x => x) (fun _ x => bc x)
  | 227, _ => exact Run.mono (exec_e3 h P) (fun _ x => x) (fun _ x => bc x)
  | 228, _ => exact Run.mono (exec_e4 h P) (fun _ x => x) (fun _ x => bc x)
  | 229, _ => exact Run.mono (exec_e5 h P) (fun _ x => x) (fun _ x => bc x)
  | 230, _ => exact Run.mono (exec_e6 h P) (fun _ x => x) (fun _ x => bc x)
  | 231, _ => exact Run.mono (exec_e7 h P) (fun _ x => x) (fun _ x => bc x)
  | 232, _ => exact Run.mono (exec_e8 h P) (fun _ x => x) (fun _ x => bc x)
  | 233, _ => exact Run.mono (exec_e9 h P) (fun _ x => x) (fun _ x => bc x)
  | 234, _ => exact Run.mono (exec_ea h P) (fun _ x => x) (fun _ x => bc x)
  | 235, _ => exact Run.mono (exec_eb h P) (fun _ x => x) (fun _ x => bc x)
  | 236, _ => exact Run.mono (exec_ec h P) (fun _ x => x) (fun _ x => bc x)
  | 237, _ => exact Run.mono (exec_ed h P) (fun _ x => x) (fun _ x => bc x)
  | 238, _ => exact rmwC_ee
  | 239, _ => exact Run.mono (exec_ef h P) (fun _ x => x) (fun _ x => bc x)
  | 240, _ => exact Run.mono (exec_f0 h P) (fun _ x => x) (fun _ x => bc x)
  | 241, _ => exact Run.mono (exec_f1 h P) (fun _ x => x) (fun _ x => bc x)
  | 242, _ => exact Run.mono (exec_f2 h P) (fun _ x => x) (fun _ x => bc x)
  | 243, _ => exact Run.mono (exec_f3 h P) (fun _ x => x) (fun _ x => bc x)
  | 244, _ => exact Run.mono (exec_f4 h P) (fun _ x => x) (fun _ x => bc x)
  | 245, _ => exact Run.mono (exec_f5 h P) (fun _ x => x) (fun _ x => bc x)
  | 246, _ => exact Run.mono (exec_f6 h P) (fun _ x => x) (fun _ x => bc x)
  | 247, _ => exact Run.mono (exec_f7 h P) (fun _ x => x) (fun _ x => bc x)
  | 248, _ => exact Run.mono (exec_f8 h P) (fun _ x => x) (fun _ x => bc x)
  | 249, _ => exact Run.mono (exec_f9 h P) (fun _ x => x) (fun _ x => bc x)
  | 250, _ => exact Run.mono (exec_fa h P) (fun _ x => x) (fun _ x => bc x)
  | 251, _ => exact Run.mono (exec_fb h P) (fun _ x => x) (fun _ x => bc x)
  | 252, _ => exact Run.mono (exec_fc h P) (fun _ x => x) (fun _ x => bc x)
  | 253, _ => exact Run.mono (exec_fd h P) (fun _ x => x) (fun _ x => bc x)
  | 254, _ => exact rmwC_fe
  | 255, _ => exact Run.mono (exec_ff h P) (fun _ x => x) (fun _ x => bc x)
  | n + 256, hn => exact absurd hn (by omega)

theorem execB (op : UInt8) (hn : rmwAbs op = false ∧ rmwAbsX op = false) :
    Run (CPU.exec (σ := Obs) op) (A h P) (B h P) := by
  obtain ⟨⟨⟨n, hn'⟩⟩⟩ := op
  match n, hn' with
  | 0, _ => exact exec_00 h P
  | 1, _ => exact exec_01 h P
  | 2, _ => exact exec_02 h P
  | 3, _ => exact exec_03 h P
  | 4, _ => exact exec_04 h P
  | 5, _ => exact exec_05 h P
  | 6, _ => exact exec_06 h P
  | 7, _ => exact exec_07 h P
  | 8, _ => exact exec_08 h P
  | 9, _ => exact exec_09 h P
  | 10, _ => exact exec_0a h P
  | 11, _ => exact exec_0b h P
  | 12, _ => exact exec_0c h P
  | 13, _ => exact exec_0d h P
  | 14, _ => exact absurd (hn.1.symm.trans rfl) Bool.false_ne_true
  | 15, _ => exact exec_0f h P
  | 16, _ => exact exec_10 h P
  | 17, _ => exact exec_11 h P
  | 18, _ => exact exec_12 h P
  | 19, _ => exact exec_13 h P
  | 20, _ => exact exec_14 h P
  | 21, _ => exact exec_15 h P
  | 22, _ => exact exec_16 h P
  | 23, _ => exact exec_17 h P
  | 24, _ => exact exec_18 h P
  | 25, _ => exact exec_19 h P
  | 26, _ => exact exec_1a h P
  | 27, _ => exact exec_1b h P
  | 28, _ => exact exec_1c h P
  | 29, _ => exact exec_1d h P
  | 30, _ => exact absurd (hn.2.symm.trans rfl) Bool.false_ne_true
  | 31, _ => exact exec_1f h P
  | 32, _ => exact exec_20 h P
  | 33, _ => exact exec_21 h P
  | 34, _ => exact exec_22 h P
  | 35, _ => exact exec_23 h P
  | 36, _ => exact exec_24 h P
  | 37, _ => exact exec_25 h P
  | 38, _ => exact exec_26 h P
  | 39, _ => exact exec_27 h P
  | 40, _ => exact exec_28 h P
  | 41, _ => exact exec_29 h P
  | 42, _ => exact exec_2a h P
  | 43, _ => exact exec_2b h P
  | 44, _ => exact exec_2c h P
  | 45, _ => exact exec_2d h P
  | 46, _ => exact absurd (hn.1.symm.trans rfl) Bool.false_ne_true
  | 47, _ => exact exec_2f h P
  | 48, _ => exact exec_30 h P
  | 49, _ => exact exec_31 h P
  | 50, _ => exact exec_32 h P
  | 51, _ => exact exec_33 h P
  | 52, _ => exact exec_34 h P
  | 53, _ => exact exec_35 h P
  | 54, _ => exact exec_36 h P
  | 55, _ => exact exec_37 h P
  | 56, _ => exact exec_38 h P
  | 57, _ => exact exec_39 h P
  | 58, _ => exact exec_3a h P
  | 59, _ => exact exec_3b h P
  | 60, _ => exact exec_3c h P
  | 61, _ => exact exec_3d h P
  | 62, _ => exact absurd (hn.2.symm.trans rfl) Bool.false_ne_true
  | 63, _ => exact exec_3f h P
  | 64, _ => exact exec_40 h P
  | 65, _ => exact exec_41 h P
  | 66, _ => exact exec_42 h P
  | 67, _ => exact exec_43 h P
  | 68, _ => exact exec_44 h P
  | 69, _ => exact exec_45 h P
  | 70, _ => exact exec_46 h P
  | 71, _ => exact exec_47 h P
  | 72, _ => exact exec_48 h P
  | 73, _ => exact exec_49 h P
  | 74, _ => exact exec_4a h P
  | 75, _ => exact exec_4b h P
  | 76, _ => exact exec_4c h P
  | 77, _ => exact exec_4d h P
  | 78, _ => exact absurd (hn.1.symm.trans rfl) Bool.false_ne_true
  | 79, _ => exact exec_4f h P
  | 80, _ => exact exec_50 h P
  | 81, _ => exact exec_51 h P
  | 82, _ => exact exec_52 h P
  | 83, _ => exact exec_53 h P
  | 84, _ => exact exec_54 h P
  | 85, _ => exact exec_55 h P
  | 86, _ => exact exec_56 h P
  | 87, _ => exact exec_57 h P
  | 88, _ => exact exec_58 h P
  | 89, _ => exact exec_59 h P
  | 90, _ => exact exec_5a h P
  | 91, _ => exact exec_5b h P
  | 92, _ => exact exec_5c h P
  | 93, _ => exact exec_5d h P
  | 94, _ => exact absurd (hn.2.symm.trans rfl) Bool.false_ne_true
  | 95, _ => exact exec_5f h P
  | 96, _ => exact exec_60 h P
  | 97, _ => exact exec_61 h P
  | 98, _ => exact exec_62 h P
  | 99, _ => exact exec_63 h P
  | 100, _ => exact exec_64 h P
  | 101, _ => exact exec_65 h P
  | 102, _ => exact exec_66 h P
  | 103, _ => exact exec_67 h P
  | 104, _ => exact exec_68 h P
  | 105, _ => exact exec_69 h P
  | 106, _ => exact exec_6a h P
  | 107, _ => exact exec_6b h P
  | 108, _ => exact exec_6c h P
  | 109, _ => exact exec_6d h P
  | 110, _ => exact absurd (hn.1.symm.trans rfl) Bool.false_ne_true
  | 111, _ => exact exec_6f h P
  | 112, _ => exact exec_70 h P
  | 113, _ => exact exec_71 h P
  | 114, _ => exact exec_72 h P
  | 115, _ => exact exec_73 h P
  | 116, _ => exact exec_74 h P
  | 117, _ => exact exec_75 h P
  | 118, _ => exact exec_76 h P
  | 119, _ => exact exec_77 h P
  | 120, _ => exact exec_78 h P
  | 121, _ => exact exec_79 h P
  | 122, _ => exact exec_7a h P
  | 123, _ => exact exec_7b h P
  | 124, _ => exact exec_7c h P
  | 125, _ => exact exec_7d h P
  | 126, _ => exact absurd (hn.2.symm.trans rfl) Bool.false_ne_true
  | 127, _ => exact exec_7f h P
  | 128, _ => exact exec_80 h P
  | 129, _ => exact exec_81 h P
  | 130, _ => exact exec_82 h P
  | 131, _ => exact exec_83 h P
  | 132, _ => exact exec_84 h P
  | 133, _ => exact exec_85 h P
  | 134, _ => exact exec_86 h P
  | 135, _ => exact exec_87 h P
  | 136, _ => exact exec_88 h P
  | 137, _ => exact exec_89 h P
  | 138, _ => exact exec_8a h P
  | 139, _ => exact exec_8b h P
  | 140, _ => exact exec_8c h P
  | 141, _ => exact exec_8d h P
  | 142, _ => exact exec_8e h P
  | 143, _ => exact exec_8f h P
  | 144, _ => exact exec_90 h P
  | 145, _ => exact exec_91 h P
  | 146, _ => exact exec_92 h P
  | 147, _ => exact exec_93 h P
  | 148, _ => exact exec_94 h P
  | 149, _ => exact exec_95 h P
  | 150, _ => exact exec_96 h P
  | 151, _ => exact exec_97 h P
  | 152, _ => exact exec_98 h P
  | 153, _ => exact exec_99 h P
  | 154, _ => exact exec_9a h P
  | 155, _ => exact exec_9b h P
  | 156, _ => exact exec_9c h P
  | 157, _ => exact exec_9d h P
  | 158, _ => exact exec_9e h P
  | 159, _ => exact exec_9f h P
  | 160, _ => exact exec_a0 h P
  | 161, _ => exact exec_a1 h P
  | 162, _ => exact exec_a2 h P
  | 163, _ => exact exec_a3 h P
  | 164, _ => exact exec_a4 h P
  | 165, _ => exact exec_a5 h P
  | 166, _ => exact exec_a6 h P
  | 167, _ => exact exec_a7 h P
  | 168, _ => exact exec_a8 h P
  | 169, _ => exact exec_a9 h P
  | 170, _ => exact exec_aa h P
  | 171, _ => exact exec_ab h P
  | 172, _ => exact exec_ac h P
  | 173, _ => exact exec_ad h P
  | 174, _ => exact exec_ae h P
  | 175, _ => exact exec_af h P
  | 176, _ => exact exec_b0 h P
  | 177, _ => exact exec_b1 h P
  | 178, _ => exact exec_b2 h P
  | 179, _ => exact exec_b3 h P
  | 180, _ => exact exec_b4 h P
  | 181, _ => exact exec_b5 h P
  | 182, _ => exact exec_b6 h P
  | 183, _ => exact exec_b7 h P
  | 184, _ => exact exec_b8 h P
  | 185, _ => exact exec_b9 h P
  | 186, _ => exact exec_ba h P
  | 187, _ => exact exec_bb h P
  | 188, _ => exact exec_bc h P
  | 189, _ => exact exec_bd h P
  | 190, _ => exact exec_be h P
  | 191, _ => exact exec_bf h P
  | 192, _ => exact exec_c0 h P
  | 193, _ => exact exec_c1 h P
  | 194, _ => exact exec_c2 h P
  | 195, _ => exact exec_c3 h P
  | 196, _ => exact exec_c4 h P
  | 197, _ => exact exec_c5 h P
  | 198, _ => exact exec_c6 h P
  | 199, _ => exact exec_c7 h P
  | 200, _ => exact exec_c8 h P
  | 201, _ => exact exec_c9 h P
  | 202, _ => exact exec_ca h P
  | 203, _ => exact exec_cb h P
  | 204, _ => exact exec_cc h P
  | 205, _ => exact exec_cd h P
  | 206, _ => exact absurd (hn.1.symm.trans rfl) Bool.false_ne_true
  | 207, _ => exact exec_cf h P
  | 208, _ => exact exec_d0 h P
  | 209, _ => exact exec_d1 h P
  | 210, _ => exact exec_d2 h P
  | 211, _ => exact exec_d3 h P
  | 212, _ => exact exec_d4 h P
  | 213, _ => exact exec_d5 h P
  | 214, _ => exact exec_d6 h P
  | 215, _ => exact exec_d7 h P
  | 216, _ => exact exec_d8 h P
  | 217, _ => exact exec_d9 h P
  | 218, _ => exact exec_da h P
  | 219, _ => exact exec_db h P
  | 220, _ => exact exec_dc h P
  | 221, _ => exact exec_dd h P
  | 222, _ => exact absurd (hn.2.symm.trans rfl) Bool.false_ne_true
  | 223, _ => exact exec_df h P
  | 224, _ => exact exec_e0 h P
  | 225, _ => exact exec_e1 h P
  | 226, _ => exact exec_e2 h P
  | 227, _ => exact exec_e3 h P
  | 228, _ => exact exec_e4 h P
  | 229, _ => exact exec_e5 h P
  | 230, _ => exact exec_e6 h P
  | 231, _ => exact exec_e7 h P
  | 232, _ => exact exec_e8 h P
  | 233, _ => exact exec_e9 h P
  | 234, _ => exact exec_ea h P
  | 235, _ => exact exec_eb h P
  | 236, _ => exact exec_ec h P
  | 237, _ => exact exec_ed h P
  | 238, _ => exact absurd (hn.1.symm.trans rfl) Bool.false_ne_true
  | 239, _ => exact exec_ef h P
  | 240, _ => exact exec_f0 h P
  | 241, _ => exact exec_f1 h P
  | 242, _ => exact exec_f2 h P
  | 243, _ => exact exec_f3 h P
  | 244, _ => exact exec_f4 h P
  | 245, _ => exact exec_f5 h P
  | 246, _ => exact exec_f6 h P
  | 247, _ => exact exec_f7 h P
  | 248, _ => exact exec_f8 h P
  | 249, _ => exact exec_f9 h P
  | 250, _ => exact exec_fa h P
  | 251, _ => exact exec_fb h P
  | 252, _ => exact exec_fc h P
  | 253, _ => exact exec_fd h P
  | 254, _ => exact absurd (hn.2.symm.trans rfl) Bool.false_ne_true
  | 255, _ => exact exec_ff h P
  | n + 256, hn' => exact absurd hn' (by omega)

/-- `stepQ` in the body: it stays in `C`. -/
theorem stepC : Run (TapeSim.stepQ (σ := Obs)) (A h P) (C h P) :=
  Run.bind fetchA (fun op => Run.bind (execC op) (fun _ => tailC))

theorem absV (k : Nat) (R : ByteArray) (X : UInt8) (p : UInt16) (hp1 : Fetchable p) (hp2 : Fetchable (p + 1))
    (hc : ¬ NesNmi.CtrlA ((memR R P p).toUInt16 ||| ((memR R P (p + 1)).toUInt16 <<< 8))) :
    Run (CPU.aAbs >>= fun a => CPU.rmw (σ := Obs) a k) (F h P R X p) (A h P) := by
  unfold CPU.aAbs CPU.fetch16
  simp only [bind_assoc, pure_bind]
  refine bindV (Mid := fun v o => v = memR R P p ∧ F h P R X (p + 1) o) (fetchV R X p hp1) (fun lo => ?_)
  apply pre_fact; intro hlo
  refine bindV (Mid := fun v o => v = memR R P (p + 1) ∧ F h P R X (p + 1 + 1) o) (fetchV R X (p + 1) hp2) (fun hi => ?_)
  apply pre_fact; intro hhi
  subst hlo hhi
  exact mono (rmwA _ k hc) (fun _ x => x.1) (fun _ x => x)

theorem absXV (k : Nat) (R : ByteArray) (X : UInt8) (p : UInt16) (hp1 : Fetchable p) (hp2 : Fetchable (p + 1))
    (hc : ¬ NesNmi.CtrlA (((memR R P p).toUInt16 ||| ((memR R P (p + 1)).toUInt16 <<< 8)) + X.toUInt16)) :
    Run (CPU.aAbsX true >>= fun a => CPU.rmw (σ := Obs) a k) (F h P R X p) (A h P) := by
  unfold CPU.aAbsX CPU.aAbsI CPU.fetch16 CPU.dummyRdIf
  simp only [bind_assoc, pure_bind]
  refine bindV (Mid := fun r o => r.x = X ∧ F h P R X p o) (fun x hx => ⟨hx.2.2.1, hx⟩) (fun r => pre_fact fun hr => ?_)
  subst hr
  refine bindV (Mid := fun v o => v = memR R P p ∧ F h P R r.x (p + 1) o) (fetchV R r.x p hp1) (fun lo => ?_)
  apply pre_fact; intro hlo
  refine bindV (Mid := fun v o => v = memR R P (p + 1) ∧ F h P R r.x (p + 1 + 1) o) (fetchV R r.x (p + 1) hp2) (fun hi => ?_)
  apply pre_fact; intro hhi
  subst hlo hhi
  refine mono (Pre := A h P) ?_ (fun _ x => x.1) (fun _ x => x)
  split
  · simp only [bind_assoc, pure_bind]
    exact Run.bind (rdA _) (fun _ => rmwA _ k hc)
  · simp only [pure_bind]
    exact rmwA _ k hc

/-- `stepQ` in the body, from ROM, not a read-modify-write of PPU register 0: from `A` to `B`. -/
theorem stepB (R : ByteArray) (X : UInt8) (p : UInt16) (hp : 0x8000 ≤ p)
    (hnr : ¬ ((rmwAbs (memR R P p) = true ∧
        Plan.Mach.isCtrl ((memR R P (p + 1)).toUInt16 ||| ((memR R P (p + 2)).toUInt16 <<< 8)) = true) ∨
      (rmwAbsX (memR R P p) = true ∧
        Plan.Mach.isCtrl (((memR R P (p + 1)).toUInt16 ||| ((memR R P (p + 2)).toUInt16 <<< 8)) + X.toUInt16) = true))) :
    Run (TapeSim.stepQ (σ := Obs)) (F h P R X p) (B h P) := by
  have f1 : Fetchable (p + 1) := by unfold Fetchable; bv_decide (config := { enums := false })
  have f2 : Fetchable (p + 1 + 1) := by unfold Fetchable; bv_decide (config := { enums := false })
  have e2 : p + 1 + 1 = p + 2 := by bv_decide (config := { enums := false })
  have ctl : ∀ a : UInt16, ¬ Plan.Mach.isCtrl a = true → ¬ NesNmi.CtrlA a := by
    intro a h1 h2; apply h1; unfold Plan.Mach.isCtrl; unfold NesNmi.CtrlA at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨⟨h2.1, h2.2.1⟩, h2.2.2⟩
  unfold TapeSim.stepQ
  refine bindV (Mid := fun v o => v = memR R P p ∧ F h P R X (p + 1) o) (fetchV R X p (Or.inr hp)) (fun op => ?_)
  apply pre_fact; intro hop
  refine Run.bind ?_ (fun _ => tailB)
  rw [← e2] at hnr
  subst hop
  cases h1 : rmwAbs (memR R P p) <;> cases h2 : rmwAbsX (memR R P p)
  · exact mono (execB _ ⟨h1, h2⟩) (fun _ x => x.1) (fun _ x => x)
  · have hc := ctl _ (fun hc => hnr (Or.inr ⟨h2, hc⟩))
    generalize memR R P p = op at h1 h2
    simp only [rmwAbsX, Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with ((((h | h) | h) | h) | h) | h <;> subst h <;>
      exact mono (absXV _ R X _ f1 f2 hc) (fun _ x => x) (fun _ x => ab x)
  · have hc := ctl _ (fun hc => hnr (Or.inl ⟨h1, hc⟩))
    generalize memR R P p = op at h1 h2
    simp only [rmwAbs, Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with ((((h | h) | h) | h) | h) | h <;> subst h <;>
      exact mono (absV _ R X _ f1 f2 hc) (fun _ x => x) (fun _ x => ab x)
  · generalize memR R P p = op at h1 h2
    simp only [rmwAbs, rmwAbsX, Bool.or_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with ((((h | h) | h) | h) | h) | h <;> subst h <;> simp at h2

end Run

end Smb.Hardware.BodyRun

namespace Smb.Hardware
open Smb BodyRun

/-- **`HBody`.** -/
theorem hBody : HBody := by
  intro o hR _ hB
  obtain ⟨hc7, hpe, hd, hP, hpo⟩ := hB
  have hA : A o.hij prg o := by
    refine ⟨PpuReach.reach_ok hR, ⟨?_, hpe, hpo⟩, rfl, hd, hP⟩
    show o.w.nes.ctrl &&& 0x80 = 0
    simpa [c7] using hc7
  obtain ⟨_, q1, q2, q3⟩ := Run.stepC.h o hA
  refine ⟨q1, q2, q3, fun hpc hnr => ?_⟩
  have hF : F o.hij prg o.w.nes.ram o.w.nes.x o.w.nes.pc o := ⟨hA, rfl, rfl, rfl⟩
  have hm : memN o.w.nes = memR o.w.nes.ram prg := by funext a; unfold memN memR; rw [hP]
  have hnr' := hnr
  simp only [RmwCtrlN, hm] at hnr'
  obtain ⟨_, b1, b2, _⟩ := (Run.stepB (h := o.hij) (P := prg) o.w.nes.ram o.w.nes.x o.w.nes.pc hpc hnr').h o hF
  refine ⟨b1, fun hp => ?_⟩
  simpa [c7] using b2 hp

end Smb.Hardware
