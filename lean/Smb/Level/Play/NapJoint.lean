import Smb.Level.Play.ClockPhase
import Smb.Level.Play.LockKit
import Smb.Level.Play.Drift

/-!
# The interval timers of the enemies in the slots 0 and 1

`$77F` goes down in every frame in which the timers run, and as it goes from 0 to `$14` the interval timers go down by one, `$796+k` among them, which says how long a trodden goomba stays flat. `napJoint` is the loop at `$8100`
as a cut, with both. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Room

/-- The interval timer of slot `k`. -/
def napT (k : Foe) : UInt16 := 0x796 + k.val.toUInt16

/-- From 1 to `$80` `$77F` goes down, and the interval timers stand. (It is at most `$14` as a rule, but nothing here needs it.) -/
def restRanges : List (UInt16 × UInt16) := [(0x77F, 0x794)]
def restCases : List (Cells × Cells) := (List.range 0x80).map fun i => ([(0x77F, .set [i.toUInt8 + 1])], [(0x77F, .set [i.toUInt8])])
/-- From any other value on it is set, and they go down. -/
def outV : VS := bytes fun u => u == 0 || 0x80 < u
def dropCases (a : UInt16) : List (Cells × Cells) := allBytes.map fun u => ([(0x77F, outV), (a, .set [u])], [(0x77F, .set [0x14]), (a, .set [lower u])])
def napHints : String := frameHints ++ "track 77f\ntrack 796 797\n"
def dropHints : String := frameHints ++ "track 796 797\n"
/-- The frames until `$77F` is set again. -/
def phaseOf (r : Ram) : Nat := if (r 0x77F).toNat ≤ 0x80 then (r 0x77F).toNat else 0
/-- The loop's checks. -/
structure NapOk (A : Area) : Prop where
  rest : A.casesOk napHints 0x8100 0x8119 0xFC restRanges restCases = true
  zero : A.casesOk dropHints 0x8100 0x8119 0xFC clockRanges (dropCases (napT 0)) = true
  one : A.casesOk dropHints 0x8100 0x8119 0xFC clockRanges (dropCases (napT 1)) = true

/-- **What the loop does to them.** -/
structure Napped (r r' : Ram) : Prop where
  timers : (phaseOf r ≠ 0 ∧ phaseOf r' + 1 = phaseOf r ∧ r' (napT 0) = r (napT 0) ∧ r' (napT 1) = r (napT 1)) ∨
    (phaseOf r = 0 ∧ phaseOf r' = 0x14 ∧ r' (napT 0) = lower (r (napT 0)) ∧ r' (napT 1) = lower (r (napT 1)))
  same : ∀ a, a < 0x800 → inRanges clockRanges a = false → r' a = r a

theorem rest_wide {a : UInt16} (h : inRanges clockRanges a = false) : inRanges restRanges a = false := by
  simp only [inRanges, clockRanges, restRanges, List.any_cons, List.any_nil, Bool.or_false] at *
  bv_decide

def napJoint (A : Area) (K : NapOk A) : Joint A where
  cut := timersCut
  eff := Napped
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [timersCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    have a0 : At 0x8100 0xFC c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    by_cases z : phaseOf c.p.ram = 0
    · have o : outV.mem (c.p.ram 0x77F) = true := by
        refine mem_bytes.2 ?_
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        unfold phaseOf at z
        split at z
        · exact .inl (UInt8.toNat_inj.1 z)
        · exact .inr (UInt8.lt_iff_toNat_lt.2 (by show 128 < _; omega))
      have t0 := Area.casesAt K.zero (List.mem_map.2 ⟨c.p.ram (napT 0), Play.mem_allBytes _, rfl⟩) a0 fl (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact o
        · simp [VS.mem]) f.mem
      have t1 := Area.casesAt K.one (List.mem_map.2 ⟨c.p.ram (napT 1), Play.mem_allBytes _, rfl⟩) a0 fl (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact o
        · simp [VS.mem]) f.mem
      refine ((Thru.both t0 t1 List.mem_cons_self (fun _ q => q.1.here.pc) (fun _ q => q.1.here.pc)).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
      rintro c' ⟨⟨q, k⟩, ⟨_, k'⟩⟩
      exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩,
        ⟨.inr ⟨z, by
          have e : c'.p.ram 0x77F = 0x14 := by simpa [VS.mem] using k (0x77F, .set [0x14]) (by simp)
          unfold phaseOf; rw [e]; rfl, by simpa [VS.mem] using k (napT 0, _) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)),
          by simpa [VS.mem] using k' (napT 1, _) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))⟩, q.same⟩, fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
    · have s0 : (c.p.ram 0x77F).toNat ≤ 0x80 := Classical.byContradiction fun e => z (by unfold phaseOf; exact ite_eq_right e)
      have n0 : (c.p.ram 0x77F).toNat ≠ 0 := fun e => z (by unfold phaseOf; rw [ite_eq_left s0]; exact e)
      have e1 : ((c.p.ram 0x77F).toNat - 1).toUInt8 + 1 = c.p.ram 0x77F := UInt8.toNat_inj.1 (by
        rw [UInt8.toNat_add]; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; show ((_ % 256) + 1) % 256 = _; omega)
      refine ((Area.casesAt K.rest (List.mem_map.2 ⟨(c.p.ram 0x77F).toNat - 1, List.mem_range.2 (by omega), rfl⟩) a0 fl (fun d hd => by
        rw [List.mem_singleton.1 hd]; simp [VS.mem, e1]) f.mem).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
      rintro c' ⟨q, k⟩
      have q' : A.Across 0x8119 0xFC clockRanges c.p.ram c' := ⟨q.here, q.flags, q.mem, fun a ha hw => q.same a ha (rest_wide hw)⟩
      have e : c'.p.ram 0x77F = ((c.p.ram 0x77F).toNat - 1).toUInt8 := by simpa [VS.mem] using k _ (List.mem_singleton.2 rfl)
      refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q' fun d hd => absurd hd List.not_mem_nil⟩,
        ⟨.inl ⟨z, ?_, q.same _ (by decide) (by decide), q.same _ (by decide) (by decide)⟩, q'.same⟩, fun a ha => q'.same a (by revert a; decide) (by revert a; decide)⟩
      have t : (c'.p.ram 0x77F).toNat = (c.p.ram 0x77F).toNat - 1 := by rw [e]; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
      unfold phaseOf
      rw [t, ite_eq_left (by omega), ite_eq_left s0]; omega

#print axioms napJoint
end Smb.Level.Play
