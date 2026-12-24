import Smb.Level.Play.Checks

/-!
# A Mario who is hurt is small

No frame of `Area.Checks` says so. `Area.SmallChecks` lists what is run besides for an area: the tail of a frame that starts in normal control at any size, where `$756` is 0
when `SetPRout` makes `$0E` = $A (`strikeJoint`), and the heads of the injury with `$756` held. `SmallWalk*` and `SmallNear*` are the checks for the two areas of the surface.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

/-- `hitCut`; and `$0E` becomes $A only with `$756` at 0. -/
def strikeCut (g : Global) (vs : List UInt8) : Cut :=
  { hitCut g vs with pre := fun b => (hitCut g vs).pre b && (!b.a.mem 0xA || (known g b 0x756).sub (.set [0])) }

theorem puts_hit {A : Area} {vs : List UInt8} (h : A.puts (hitCells vs) = true) {a : UInt8} (ha : a ∈ vs) : A.puts (hitCells [a]) = true := by
  simp only [Area.puts, hitCells, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at h ⊢
  refine ⟨⟨⟨?_, h.1.1.2⟩, h.1.2⟩, h.2⟩
  have h := h.1.1.1
  revert h
  cases gAt A.G 0x0E with
  | top => simp [VS.sub]
  | set l => simp only [VS.sub, List.all_eq_true]; exact fun h u hu => h u (by rw [List.mem_singleton.1 hu]; exact ha)

/-- `SetPRout`, which makes him hurt only when he is small. -/
def strikeJoint (A : Area) (hl : A.limitsOk = true) (vs : List UInt8) (hf : A.puts (hitCells vs) = true) : Joint A where
  cut := strikeCut A.G vs
  eff r r' := Struck vs r r' ∧ (r' 0x0E = 0xA → r' 0x756 = 0)
  sound := by
    intro x c hpc hpre f _
    obtain ⟨hpre, hS⟩ := Bool.and_eq_true _ _ ▸ hpre
    have hh := f.hold
    have hp := hpre
    simp only [hitCut, Bool.and_eq_true] at hpre
    obtain ⟨⟨⟨⟨hpf, hlow⟩, hA⟩, hY⟩, hB⟩ := hpre
    have ma : c.p.regs.a ∈ vs := by simpa [VS.mem] using VS.sub_sound hA hh.a
    have small : c.p.regs.a = 0xA → c.p.ram 0x756 = 0 := fun e => by
      rcases Bool.or_eq_true _ _ ▸ hS with h | h
      · rw [← e, hh.a] at h; cases h
      · simpa [VS.mem] using VS.sub_sound h (known_mem hh 0x756)
    -- the same box with the one value that A has
    let y : Box := { x with a := .set [c.p.regs.a] }
    have fy : A.Fit y c := { f with hold := { hh with a := by simp [y, VS.mem] } }
    have py : (hitCut A.G [c.p.regs.a]).pre y = true := by
      simp only [hitCut, Bool.and_eq_true]
      refine ⟨⟨⟨⟨hpf, hlow⟩, by simp [y, VS.sub, VS.mem]⟩, hY⟩, ?_⟩
      rcases Bool.or_eq_true _ _ ▸ hB with h | h
      · refine Bool.or_eq_true _ _ ▸ .inl ?_
        have : c.p.regs.a ≠ 0xB := fun e => by rw [← e, hh.a] at h; cases h
        simpa [y, VS.mem] using fun e => this e.symm
      · exact Bool.or_eq_true _ _ ▸ .inr h
    refine ((hitJoint A hl [c.p.regs.a] (puts_hit hf ma)).sound (x := y) hpc py fy trivial).mono fun c' h => ?_
    obtain ⟨⟨z, hz, fz⟩, h, sv⟩ := h
    have h : Struck [c.p.regs.a] c.p.ram c'.p.ram := h
    have e : c'.p.ram 0x0E = c.p.regs.a := List.mem_singleton.1 h.1
    refine ⟨⟨z, ?_, fz⟩, ⟨⟨by rw [e]; exact ma, h.2⟩, fun e' => ?_⟩, sv⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
      exact List.mem_map.2 ⟨v, by rw [List.mem_singleton.1 hv]; exact ma, rfl⟩
    · exact (h.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide)).trans (small (e.symm.trans e'))

/-- `st`, and he is small. -/
def stSmall (st : Cells) : Cells := st ++ [(0x756, .set [0])]

section
variable {A : Area} {s0 top : Nat} (k : A.Kit s0 top)
/-- `tailBack`, with `strikeJoint` for the first hit. -/
def Area.Kit.tailHurts : List (Station A) := (.opt, strikeJoint A k.lim [9, 0xA, 0xB, 0xC] k.hitL, foes [0x70B] small) :: k.tailStill
end

/-- What is run for an area. -/
structure Area.SmallChecks {A : Area} {s0 top : Nat} (k : A.Kit s0 top) : Prop where
  tHurts : k.tail (lastBack k.downs) (foes [0x70B] []) k.tailHurts
  last : k.head (stSmall (stLast 0xA 0xC9)) (lastOpen k.downs) waiting (k.frozen waking)
  shrinkAnim : k.head (stSmall (stShrink due4)) (lastAnim k.downs) waiting (k.runs k.tickJ k.sizeJ [0x756])
  shrinkSize : k.head (stSmall (stShrink ago4)) (lastSize k.downs) waiting (k.runs k.tickJ k.sizeJ [0x756])
  hurt : k.head (stSmall stHurt) (lastStill k.downs) waiting (k.runs k.tickJ k.moveJ [0x756])

end Smb.Level.Play
