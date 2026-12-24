import Smb.Level.Surface.CastleSlidingFrame
import Smb.Level.Surface.WideGraph

/-!
# From a grab above `$A2` to the frame in which the flag is down, counted

`slide_leg`: behind the frame of the grab he slides while the flag goes down from `$32` at most to `$AA`, 1 or 2 pixels in each move of `$77F`; so `$0E` becomes 5 after 61 moves
or more (60 for the flag, and the one that finds it down). He has gone down 61 pixels too, or he is at `$9E` or lower.

**Where he is then** (`SlideEnd.height`): at `$A0`, on the block, only if the grab was at `$A0` or `$A1`. From any other height he stops at `$9E` or `$9F`, 1 or 2 pixels above
the block, or, from a grab high up, still higher: `FlagpoleSlide` holds no button from `$9E` on.

`high_door`: with a walk of 71 moves behind it (`Descent`) that is `D` of `WideGrabs` at the wait 8.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)

/-- **Behind the frame of a high grab**, at the height `y`. `s` is the RAM there: what a slide leaves alone (`slidStays`) is compared with it. -/
structure HighGrab (y : UInt8) (s : Ram) (c : Plan.Core) : Prop where
  at_ : SlideAt c
  engine : c.p.ram 0x0E = 4
  height : c.p.ram 0xCE = y
  /-- `FlagpoleRoutine` runs behind his routine, so the flag has already moved in the frame of the grab if he is above `$A2`. -/
  flag : 0x30 ≤ c.p.ram 0xD4 ∧ c.p.ram 0xD4 ≤ 0x32
  lock : c.p.ram 0x723 = 1
  run : c.p.ram 0x783 ≤ 0x18
  up : c.p.ram 0x759 = 0
  /-- `$45`, `$700`, `$703` and the screen's edges, as the walk needs them. -/
  swift : Swift c.p.ram
  kept : ∀ a ∈ slidStays, c.p.ram a = s a

/-- `t` moves of `$77F` behind the grab, `$0E` still 4. -/
structure SlideOn (y : UInt8) (s : Ram) (t : Nat) (c : Plan.Core) : Prop where
  at_ : SlideAt c
  engine : c.p.ram 0x0E = 4
  few : t ≤ 122
  height : 0x9E ≤ c.p.ram 0xCE ∨ y.toNat + t ≤ (c.p.ram 0xCE).toNat
  block : 0xA0 ≤ c.p.ram 0xCE ↔ 0xA0 ≤ y
  flag : 0x30 + t ≤ (c.p.ram 0xD4).toNat ∧ (c.p.ram 0xD4).toNat ≤ 0x32 + 2 * t
  lock : (c.p.ram 0x723).toNat = 1 + t
  run : (c.p.ram 0x783).toNat ≤ 24 - t
  up : c.p.ram 0x759 = 0
  /-- `$45`, `$700`, `$703` and the screen's edges, as the walk needs them. -/
  swift : Swift c.p.ram
  kept : ∀ a ∈ slidStays, c.p.ram a = s a

/-- **The flag is down**: behind the frame in which `$0E` has become 5. He still holds the pole. -/
structure SlideEnd (y : UInt8) (s : Ram) (c : Plan.Core) : Prop where
  at_ : SlideAt c
  engine : c.p.ram 0x0E = 5
  flag : 0xAA ≤ c.p.ram 0xD4
  height : 0x9E ≤ c.p.ram 0xCE ∨ y.toNat + 61 ≤ (c.p.ram 0xCE).toNat
  block : c.p.ram 0xCE = 0xA0 ↔ 0xA0 ≤ y
  low : c.p.ram 0xCE ≤ 0xA0
  side : c.p.ram 0x789 = 0
  run : c.p.ram 0x783 = 0
  up : c.p.ram 0x759 = 0
  /-- `$45`, `$700`, `$703` and the screen's edges, as the walk needs them. -/
  swift : Swift c.p.ram
  kept : ∀ a ∈ slidStays, c.p.ram a = s a

theorem down_facts : ∀ v ∈ allBytes, ∀ v' ∈ downTo v, v < 0xA2 → (0x9E ≤ v' ∨ v.toNat + 1 ≤ v'.toNat) ∧ (0x9E ≤ v → 0x9E ≤ v') ∧ (0xA0 ≤ v' ↔ 0xA0 ≤ v) ∧ v' ≤ 0xA0 := by
  native_decide
theorem lower_nat : ∀ v ∈ allBytes, (lower v).toNat = v.toNat - 1 := by native_decide
theorem heights_high : ∀ v ∈ heights, v < 0xA2 := by native_decide
theorem counts_mem : ∀ v ∈ allBytes, 1 ≤ v.toNat → v.toNat ≤ 123 → v ∈ counts := by native_decide
theorem flag_nat : ∀ v ∈ allBytes, v < 0xAA → (v + 1).toNat = v.toNat + 1 ∧ (v + 2).toNat = v.toNat + 2 ∧ v.toNat < 170 := by native_decide

theorem stays_still : ∀ i ∈ ([0x45, 0x700, 0x703, 0x71A, 0x71B, 0x71C, 0x71D, 0x759] : List UInt16), i ∈ slidStays := by native_decide
theorem Swift.slid {r e : Ram} (h : Swift r) (k : ∀ a ∈ slidStays, e a = r a) : Swift e := by
  have k (i : UInt16) (m : i ∈ ([0x45, 0x700, 0x703, 0x71A, 0x71B, 0x71C, 0x71D, 0x759] : List UInt16)) : e i = r i := k i (stays_still i m)
  refine ⟨by rw [k _ (by decide)]; exact h.anim, by rw [k _ (by decide)]; exact h.set, by rw [k _ (by decide)]; exact h.dir, ?_⟩
  obtain ⟨n, hn, x, far⟩ := h.edge
  refine ⟨n, hn, fun d hd => ?_, far⟩
  have m : d.1 ∈ ([0x45, 0x700, 0x703, 0x71A, 0x71B, 0x71C, 0x71D, 0x759] : List UInt16) := by
    simp only [edgeCells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  rw [k _ m]; exact x d hd

variable {y : UInt8} {s : Ram}

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap sizes counts locks heights slidStays

theorem HighGrab.start {c : Plan.Core} (h : HighGrab y s c) : SlideOn y s 0 c where
  at_ := h.at_
  engine := h.engine
  few := by omega
  height := .inr (by rw [h.height]; exact Nat.le_refl _)
  block := by rw [h.height]
  flag := ⟨UInt8.le_iff_toNat_le.1 h.flag.1, UInt8.le_iff_toNat_le.1 h.flag.2⟩
  lock := by rw [h.lock]; rfl
  run := UInt8.le_iff_toNat_le.1 h.run
  up := h.up
  swift := h.swift
  kept := h.kept

/-- **One frame**: a pause, one move more, or the flag is down, after 60 moves or more. -/
theorem SlideOn.next {t : Nat} {c : Plan.Core} (h : SlideOn y s t c) {N E q : Nat} (ph : Phased (N + t) E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧
      ((SlideOn y s t c' ∧ Phased (N + t) E (q + 1) c'.p.ram) ∨ (SlideOn y s (t + 1) c' ∧ Phased (N + (t + 1)) E (q + 1) c'.p.ram) ∨
        (60 ≤ t ∧ SlideEnd y s c' ∧ Phased (N + (t + 1)) E (q + 1) c'.p.ram)) := by
  have few := h.few
  have x := slide_next h.at_ h.engine (counts_mem _ (Play.mem_allBytes _) (by rw [h.lock]; omega) (by rw [h.lock]; omega)) ph
  refine ⟨x.1, fun n c' tk => ?_⟩
  obtain ⟨n1, ct, st, k, m⟩ := x.2 n c' tk
  have k' : ∀ a ∈ slidStays, c'.p.ram a = s a := fun a ha => (k a ha).trans (h.kept a ha)
  have up' : c'.p.ram 0x759 = 0 := (k _ (stays_still _ (by decide))).trans h.up
  have sw := h.swift.slid k
  refine ⟨n1, ct, ?_⟩
  rcases m with ⟨m, ph'⟩ | ⟨m, ph'⟩
  · exact .inl ⟨⟨st, m.engine, few, by rw [m.y]; exact h.height, by rw [m.y]; exact h.block, by rw [m.flag]; exact h.flag, by rw [m.lock]; exact h.lock,
      by rw [m.run]; exact h.run, up', sw, k'⟩, ph'⟩
  have d := down_facts _ (Play.mem_allBytes _) _ m.y (heights_high _ h.at_.state.on.y)
  have up : 0x9E ≤ c'.p.ram 0xCE ∨ y.toNat + (t + 1) ≤ (c'.p.ram 0xCE).toNat := by
    rcases h.height with a | a
    · exact .inl (d.2.1 a)
    · exact d.1.imp id fun b => by omega
  have run : (c'.p.ram 0x783).toNat ≤ 24 - (t + 1) := by
    have := h.run
    rw [m.run, lower_nat _ (Play.mem_allBytes _)]; omega
  have bl : 0xA0 ≤ c'.p.ram 0xCE ↔ 0xA0 ≤ y := d.2.2.1.trans h.block
  have fl := h.flag
  refine .inr ?_
  rcases m.flag with ⟨a, b, f⟩ | ⟨a, b, f⟩
  · have z := flag_nat _ (Play.mem_allBytes _) a
    have lk : (c'.p.ram 0x723).toNat = 1 + (t + 1) := by
      rw [m.lock, UInt8.toNat_add, h.lock]; show (1 + t + 1) % 256 = _; omega
    refine .inl ⟨⟨st, b, by omega, up, bl, ?_, lk, run, up', sw, k'⟩, ph'⟩
    rcases f with f | f <;> rw [f] <;> omega
  · have a' := UInt8.le_iff_toNat_le.1 a
    rw [show (0xAA : UInt8).toNat = 170 from rfl] at a'
    have t60 : 60 ≤ t := by omega
    refine .inr ⟨t60, ⟨st, b, by rw [f]; exact a, up.imp id fun b => by omega, ⟨fun e => bl.1 (by rw [e]; decide), fun e => UInt8.le_antisymm d.2.2.2 (bl.2 e)⟩, d.2.2.2, m.side, ?_, up', sw, k'⟩, ph'⟩
    exact UInt8.toNat_inj.1 (show _ = 0 by omega)

/-- **From the grab until the flag is down: 61 moves of `$77F` or more.** -/
theorem slide_leg (y : UInt8) (s : Ram) (N E k : Nat) : Leg oneOne 1910 (fun q c => HighGrab y s c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => SlideEnd y s c ∧ k ≤ count c.p.ram ∧ Phased (N + 61) E q c.p.ram := by
  refine Leg.of_inv (fun q c => ∃ t, SlideOn y s t c ∧ k ≤ count c.p.ram ∧ Phased (N + t) E q c.p.ram)
    (fun q c h => ⟨0, h.1.start, h.2.1, h.2.2⟩) (fun q c _ ⟨t, h, _, ph⟩ => (h.next ph).1) ?_
  rintro q c n c' _ ⟨t, h, hk, ph⟩ tk _
  obtain ⟨rfl, ct, ⟨h', ph'⟩ | ⟨h', ph'⟩ | ⟨lo, h', ph'⟩⟩ := (h.next ph).2 n c' tk
  · exact .inl ⟨t, h', by rw [ct]; exact hk, ph'⟩
  · exact .inl ⟨t + 1, h', by rw [ct]; exact hk, ph'⟩
  · exact .inr ⟨h', by rw [ct]; exact hk, ph'.mono (by omega) (by omega)⟩

/-- **The condition**: from where the flag is down it takes him 72 moves or more to the door. -/
def Descent (y : UInt8) (s : Ram) : Prop := ∀ N E k, Leg oneOne 1910 (fun q c => SlideEnd y s c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
  fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 72) E q c.p.ram

/-- **`D` of `WideGrabs` for high grabs, at the wait 8**, from `Descent`. -/
theorem high_door {X : Cls} (W : ∀ y s, 0x08 ≤ y → y ≤ 0xA1 → Descent y s) (N E k : Nat) :
    Leg oneOne 1910 (fun q c => (∃ y s, HighGrab y s c) ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125 + 8) E q c.p.ram ∨ Wide.Rest X q c := by
  rintro q₀ c₀ ⟨⟨y, s, h⟩, h2⟩
  have r : ∀ v ∈ heights, 0x08 ≤ v ∧ v ≤ 0xA1 := by unfold heights; native_decide
  have r := r _ h.at_.state.on.y
  rw [h.height] at r
  have a := (slide_leg y s N E k).mono (fun _ _ h => h) (E' := fun q c => (SlideEnd y s c ∧ k ≤ count c.p.ram ∧ Phased (N + 61) E q c.p.ram) ∨
    (Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 61 + 72) E q c.p.ram)) fun _ _ _ h => .inl h
  exact (a.comp (W y s r.1 r.2 (N + 61) E k)).mono (fun _ _ h => h) (fun _ _ _ h => .inl h) q₀ c₀ ⟨h, h2⟩
end

#print axioms slide_leg
#print axioms high_door
end Smb.Level.Surface.Home
