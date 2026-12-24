import Smb.Level.Surface.WideFree
import Smb.Level.Surface.WideCounted

/-!
# From pixel 3155 to the castle, all cases put together

A grab has a cost: `Hold k` says that it is `k` frames or more from there to `Door` (`HoldW k`, for everyone else: to `Walks`), and `Took k` that enough moves of `$77F` will have
gone by then: `N + 134`, and one more for each unit of the timer that went by (moves 10, 34).

* small Mario, first 9 moves from the node: a high grab costs 133, a low one 125, and there is none of these before move 9 (`Ends.start`);
* small Mario behind them: `free_leg`; what is carried there is `P d`, `d` moves behind the node;
* everyone else: `open_cost`; what is carried there is `B j`, `j` charges behind the start.

`stretch_cost` leads from any grab to the end. `bound_1943_of_ends`: 1943 from this and the frames behind the grabs.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit

variable {X : Cls} {Y P B Hold HoldW : Nat → Cls} {N E M q k : Nat} {c c' : Plan.Core} {r : Ram}

/-- **From a class `S` that says `Short1` to the end**, with grabs of any cost. -/
theorem stretch_cost {S : Cls} (short : ∀ {q c}, S q c → Short1 q c)
    (G : ∀ N E M, Leg oneOne 1910 (fun q c => S q c ∧ Tied N E M q c.p.ram) fun q c => (∃ k, Hold k q c ∧ Took k N E M q c.p.ram) ∨ Rest X q c)
    (D : ∀ k N E m, Leg oneOne 1910 (fun q c => Hold k q c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Door c ∧ m ≤ count c.p.ram ∧ Phased (N + k) E q c.p.ram ∨ Rest X q c) : Leg oneOne 1910 S (Rest X) := by
  let Held (q : Nat) (c : Plan.Core) : Prop := 1246 ≤ q ∧ ∃ k, Hold k q c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram + k
  refine Leg.comp (B := Held) ?_ ?_
  · intro q₀ c₀ b
    have s := short b
    obtain ⟨n, n1, n2, n3, n4⟩ := s.2.2.2.2.2.2.2.2.1
    refine ((G n (q₀ - n) (left c₀.p.ram + n)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨s.1, b, n, Nat.le_refl _, by omega, n3, Nat.le_refl _⟩
    rintro ⟨w, o, m, m1, m2, m3, m4⟩
    exact ⟨lo, w, o, m, by omega, m3, by omega⟩
  · refine Leg.comp (B := fun q c => 1246 ≤ q ∧ Door c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram) ?_ door_sharp
    rintro q₀ c₀ ⟨lo, w, o, n, n1, n2, n3⟩
    refine ((D w n 19 (count c₀.p.ram)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨lo, o, Nat.le_refl _, n, Nat.le_refl _, n1, n2⟩
    rintro ⟨d, k, m, m1, m2, m3⟩
    exact ⟨lo, d, m, m2, m3, by omega⟩

/-- **What the frames from the node to the grab do.** -/
structure Ends (X : Cls) (Y P B Hold HoldW : Nat → Cls) : Prop where
  /-- **The first 9 moves**: he takes the pole, late enough, or they go by. -/
  start : ∀ N E M, Leg oneOne 1910 (fun q c => (ShortAt X Y q c ∧ q ≤ 1282) ∧ Tied N E M q c.p.ram)
    fun q c => Loosed P N E M q c ∨ (∃ k, Hold k q c ∧ Took k N E M q c.p.ram) ∨ Rest X q c
  stay : ∀ {d q c c'}, q < 1310 → Nearing q c → P d q c → Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 → c'.p.ram 0x0E = 8 → P d (q + 1) c'
  next : ∀ {d q c c'}, q < 1310 → Nearing q c → P d q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 → P (d + 1) (q + 1) c'
  grab : ∀ {d q c c'}, q < 1310 → Nearing q c → 9 ≤ d → P d q c → Tick oneOne c 1 c' → Clings (q + 1) c' → ∃ k, 134 + (d + 15) / 24 ≤ d + 1 + k ∧ Hold k (q + 1) c'
  along : ∀ {d q c}, P d q c → X q c
  /-- Whoever has everyone else's numbers is in their class: small Mario at the node, or behind it, a stopped one, and the late ones. -/
  short : ∀ {q c}, ShortAt X Y q c → Ripe q c → B 0 q c
  ripe : ∀ {d q c}, 1310 ≤ q → Nearing q c → P d q c → B 27 q c
  stopped : ∀ {q c}, Halted q c → X q c → Ripe q c → Lasts c.p.ram → B 0 q c
  late : ∀ {q c}, LateWide X q c → B 0 q c
  costs : Costs B HoldW

/-- **1943 from the frames at the pole.** `D`: small Mario from the grab to `Door`. `DW`: everyone else from the grab to `Walks`. -/
theorem bound_1943_of_ends (A : CarriedOn X) (C : Counted Y) (F : Ends X Y P B Hold HoldW)
    (D : ∀ k N E m, Leg oneOne 1910 (fun q c => Hold k q c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Door c ∧ m ≤ count c.p.ram ∧ Phased (N + k) E q c.p.ram ∨ Rest X q c)
    (DW : ∀ k start m, Leg oneOne 1910 (fun q c => start ≤ q ∧ HoldW k q c ∧ m ≤ count c.p.ram)
      fun q c => start + k ≤ q ∧ Unit.Walks c ∧ m ≤ count c.p.ram ∨ Rest X q c) : Smb.Plan.CpuCleanBound 1943 := by
  have others : Leg oneOne 1910 (fun q c => ∃ j, B j q c) (Rest X) := open_cost F.costs DW
  refine bound_1943_of_way A (small_way_at A C (Nat.le_refl _)) (stretch_cost (Hold := Hold) (fun h => h.1.1) (fun N E M => ?_) D)
    (others.mono (fun _ _ h => ⟨0, F.late h⟩) fun _ _ _ h => h)
  have free := free_leg (P := P) (B := B) (Hold := Hold) A ⟨F.stay, F.next, F.grab, F.ripe, F.along, F.stopped, others⟩ N E M
  rintro q₀ c₀ ⟨s, ph⟩
  by_cases r : Ripe q₀ c₀
  · exact others.mono (fun _ _ h => h) (fun _ _ _ h => .inr h) q₀ c₀ ⟨0, F.short s r⟩
  · exact Leg.comp ((F.start N E M).mono (fun _ _ h => h) fun _ _ _ h => h) free q₀ c₀ ⟨⟨s, (short_nearing s.1).2.roams.toRoaming.unripe r⟩, ph⟩

#print axioms stretch_cost
#print axioms bound_1943_of_ends
end Smb.Level.Surface.Wide
