import Smb.Level.Surface.EightClass

/-!
# `Eight 0 n` with `Fit8` is not empty

`someRam`: the RAM at the start of frame 1284 of a movie, played from power-on in an emulator: he is at pixel 3129, on his way up at height `$A6`. `eight_some`: the state of the machine
with this RAM and the cartridge is in the class. Everything is checked on the bytes.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Bound.SpeedLink (hc speedOk)

def someHex : String :=
  "0543b001ca92db920556800000800801000000000100310000000030000100000000000000000000000000000000000000000002000000000000000000000000" ++
  "000000000001020200000000000000000000000000000028f8f8000000000000000000000000000000000000000c0c0a0607070c00000a000000000000000000" ++
  "00000000000039c0c2b050f058000080000000000000000000000000000000fb0000000000000000020000000000000000000000000101010000000000000100" ++
  "0000000000000000000000000000a690b80000003000009000000000000000000000000000000090a6019f1300000006188000000101fa0f263c000000000000" ++
  "00000000000000000000000000b000000000000000000000660000000000009d0000000000000000000000000015000000000000000000000000000000000000" ++
  "000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff" ++
  "00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff" ++
  "00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000001df2ae091df25ff2c4ca92be9291af778115a55780" ++
  "18ff2358a6fc4070a6fc4078aefc4070aefc4078b6414070b6324078be434070be424078f8000000307e018f307f0197387e0197f8fc03c4f87003bcf87103c4" ++
  "f87203bcf87303c4f8f60266f8fb026ef8fc8328f8fcc330f8ef8328f8efc330f8860353f886035bf8000000f8000000f87e0194f87f019cf87e019cf8000000" ++
  "f8000000f8000000f8fc03b8f8fc03c0f87003b8f87103c0f87203b8f87303c0f8f60266f8fb026ef87e0192f87f019af87e019af8efc32df8000000f8000000" ++
  "f8000000f8000000f8000000f8000000f8fc03b6f8fc03bef87003b6f87103bef87203b6f87303bef8fc0323f8fc432bf8fc8323f8fcc32bf8ef8323f8efc32b" ++
  "00007a030307003f0c040f17170f0006240000020700000000000000000000000000000000000000000000000000000000000000000000000000000000000000" ++
  "0000859a24242424242424242424242424242424242424242433b5b7b5b700000000000000000000000000000000000000000000000000000000000000000000" ++
  "0000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000708f000051d10000000000a630000090000000" ++
  "0000000000000000000000000000000000f00000000000000400000000000000000000007000080051000a000000010001000000000000000000000000001001" ++
  "10808000000000000000000000000000000000000000280000000000000000700000000000000000000000000000000000000050000000000000000060000000" ++
  "00000000000000000000000000000000d80000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000" ++
  "00000000000000000000000000000000ff00000000000000000109090000000000000000000000000000000073ba7dc6ffffffff26c630cc0000000000000000" ++
  "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000" ++
  "00000000000024000000000000000000000000000000250000000000000000000000000000002500000000000000000000000000000025000000000000000000" ++
  "00000000000025000000000000000000000000000000250000000000000000000000000000002500000000000000000000000000000025000000000000000000" ++
  "00000000000025000000000000000000000000000000250000000000000000000000000000006100000000000052000054545454545454545454545454545454" ++
  "54545454545454545454545454545454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000" ++
  "00000000000000000000000061610000000000000000000000000061616100000000000000000000000061616161000000000000000000000061616161610000" ++
  "00000000000000006161616161610000000000000000006161616161616100000000001213006161616161616161000000000014156161616161616161610000" ++
  "54545454545454545454545454545454545454545454545454545454545454541300000000000000000000085454000000000000000000000000000000000000" ++
  "000000000000000000ff00000000000000000000048000000000000000000000015848380488a0b8d0e82840586824787c8084e8f0f828303840485083000003" ++
  "2801c828001c0101b028900002000000020000000001000000000b0cc9c8ff0424860100000d030100000c0062000060ffffff0000000000001d0b000c0900c9" ++
  "00000200000000000000830000000105c2000000017000000000020000000d00000200000100000000000000000000000100030000030000151e000000000006" ++
  "00001f0000000012001800000000000000000000000800000000000000000000000000000000004fed72a84d1d870000bc00000c060106020c06062700000000" ++
  "30b800000000001200000000000000000000000000000000000002070000000002070000000000000000000000010300000000000000000003070000000000a5"
def nib (c : Char) : UInt8 := if c.toNat < 58 then (c.toNat - 48).toUInt8 else (c.toNat - 87).toUInt8
def pairs : List Char → List UInt8
  | a :: b :: l => (nib a * 16 + nib b) :: pairs l
  | _ => []
def someBytes : Array UInt8 := (pairs someHex.toList).toArray
def someRam : Ram := fun a => someBytes.getD a.toNat 0

def rowOk (r : Ram) (t : Tie) : Bool := (t.rows.any fun row => row.all fun c => c.2.mem (r c.1)) && (!t.buf || Committed.committedB 52 33 r)
theorem rowOk_sound {r : Ram} {t : Tie} (h : rowOk r t = true) : RelOk t r := by
  simp only [rowOk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, fun b => Committed.committed_of_B (h.2.resolve_left (by rw [b]; decide))⟩

theorem some_glob : ((List.range 0x800).all fun n => (gAt late.G n.toUInt16).mem (someRam n.toUInt16)) = true := by native_decide
theorem some_rel : ((List.range late.rels.size).all fun n => rowOk someRam late.rels[n]!) = true := by native_decide
theorem late_small : late.G.size ≤ 0x800 := by native_decide

theorem some_mem : late.Mem someRam where
  base := by refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide
  glob a := by
    by_cases h : a < 0x800
    · have := List.all_eq_true.1 some_glob a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 h))
      rwa [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this
    · rw [gAt_out late_small h]; rfl
  rel n h := rowOk_sound (List.all_eq_true.1 some_rel n (List.mem_range.2 h))

theorem some_between : late.Between someRam := ⟨some_mem, .inl (by native_decide), by native_decide⟩

/-- All cells of a list, read off the bytes. -/
theorem some_has {l : Cells} (h : (l.all fun d => d.2.mem (someRam d.1)) = true) : Has l someRam := fun d hd => List.all_eq_true.1 h d hd

theorem some_herd (n : Nat) : Herd n n someRam where
  zero := .flag (some_has (by native_decide))
  one := .off (some_has (by native_decide))
  rest k hk := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> exact .inl (some_has (by native_decide))
  six := .inr (some_has (by native_decide))

theorem some_place : placeR someRam = 801040 := by native_decide

theorem some_fit : Fit8 someRam where
  airy := ⟨by native_decide, .fast (by native_decide), fun h => absurd h (by native_decide)⟩
  state := .inr (.inl (by native_decide))
  grounded _ := ⟨fun _ => by native_decide, fun h => absurd h (by native_decide)⟩
  speed := by native_decide
  edge := by native_decide
  world := by native_decide
  inside := ⟨by native_decide, by native_decide⟩
  page := by native_decide
  top h := absurd h (by native_decide)
  map h := by rw [some_place] at h; omega

/-- The state of the machine at the start of that frame's interrupt handler. -/
def someCore (c : Plan.Core) : Prop := c.p.ram = someRam ∧ c.p.regs.pc = 0x8082 ∧ c.p.regs.s = 0xFC ∧ c.p.bad = false ∧ c.p.regs.p = 0xA5 ∧ Code romB c.p

/-- **The class has members.** -/
theorem eight_some {c : Plan.Core} (h : someCore c) (n : Nat) : Eight 0 n c ∧ Fit8 c.p.ram := by
  obtain ⟨e, pc, sp, bad, p, code⟩ := h
  refine ⟨⟨⟨pc, sp, bad, by rw [p]; decide, code, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [e]
  · exact ⟨⟨by native_decide, by native_decide, by native_decide⟩, by native_decide⟩
  · rw [p]; native_decide
  · exact some_between
  · exact some_herd n
  · exact Trail.start ⟨by rw [some_place]; omega, fun _ => .inl (by rw [some_place]; omega)⟩
  · exact .inl (by native_decide)
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · rw [some_place]; omega
  · rw [some_place]; omega
  · exact some_fit

def someState : Plan.Core := ⟨⟨⟨0x8082, 0x95, 5, 0x0A, 0xFC, 0xA5⟩, someRam, fun a => romB (a ||| 0x8000), 0, false⟩, 0x95⟩
attribute [local irreducible] someRam romB in
theorem some_state : someCore someState := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun a h => ?_⟩
  exact congrArg romB (show a &&& 0x7FFF ||| 0x8000 = a by bv_decide)

/-- **`Eight 0 n` with `Fit8` is not empty.** -/
theorem eight_nonempty (n : Nat) : ∃ c : Plan.Core, Eight 0 n c ∧ Fit8 c.p.ram := ⟨_, eight_some some_state n⟩

#print axioms eight_nonempty

end Smb.Level.Surface.Steer
