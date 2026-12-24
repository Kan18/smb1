import Smb.Level.Surface.CastleDoor
import Smb.Level.Surface.CastleHigh
import Smb.Level.Surface.WideClose
import Smb.Level.Surface.NineStart
import Smb.Level.Surface.GrabAny
import Smb.Level.Surface.NinthTick
import Smb.Level.Surface.StrollLowDoor
import Smb.Level.Surface.StrollHighDoor
import Smb.Level.Surface.StrollStairsDoor
import Smb.Level.Surface.StrollHighBack
import Smb.Level.Surface.StrollRimHang

/-!
# Every grab has its cost

`Hold k`: small Mario holds the pole, and it is `k` moves of `$77F` or more from there to the castle's door, by one of the kinds of `Kind`:

* 133, a high grab, on either side (`HighGrab`);
* 151, a high grab on the left with the screen's edge at `$B7C` or further, of any size (`HighSeen`), or held at the pole by the screen (`HighStuck`);
* 61, a high grab on the left with the edge from `$B67` to `$B6A` (`HighBackEdge`): it is cheaper than a low one; 85, with the edge from `$B68` to `$B6A` (`HighBack`);
* 125 and 124, a low grab on the left with the screen's edge at `$B80` or further, of any size (`LowSeen`), with `FairHold`, and with the edge at `$B7C` or further without it (`LowNear`); 124, held at the pole by the screen (`LowStuck`),
  or put into the stairs by it, with the edge from `$B67` to `$B6A` (`LowBack`);
* 125, `LowGrab`; 124, any low grab on the left (`Low`, `ground_paced`);
* 101, `LowRightLate`; 100, any low grab on the right (`LowRight`).

`holds_door` is the hypothesis `D` of `Wide.bound_1943_of_ends` for it.

`Stands`: what has to be known behind the tick of a low grab beside `Grabbed`. `Grabbed.left`, `Grabbed.right`: with it the grab is one of these kinds, 125 and 101 with `FairHold`.
On the right side `FairHold` gives 101 and no more, so the ninth move asks for the left side too. `Seized` is what is open of the first nine moves; `Seized.high` and `Seized.ninth` are
`Nine.high` and `Nine.ninth`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)
open Smb.Bound.Sweep (Aligned)
open Smb.Exec.Launch Stride
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Level.Surface.Grab (Grabbed pixelAt)
open Smb.Level.Surface.Soon (FairHold)
open Smb.Level.Surface.Steer (Fitted)
open Smb.Level.Surface.Wide (Nearing Clings Takes8)

/-! ## 124 for any low grab on the left -/

/-- He faces right at the start: 48 frames on the pole and 76 behind it. -/
theorem ground_paced : Paced 124 (CastleBy false 3 (Heads [0, 1, 2]) (anyStarts [0, 1, 2]) 76 (3162 * 256 - 1)) where
  move hi h s := h.move from_ground (heads_starts _) hi s
  walks hi h a b c _ m hp := h.walks from_ground hi a b c m hp
  near hi h := by have := h.near from_ground hi; simp only [castleGoal] at this; omega
  run h n := h.elim (fun x => absurd x.1 n) fun x => x.2.1

/-- A low grab on the left, with any `$45` and any fraction of his pixel 3161. -/
def LowLeft (c : Plan.Core) : Prop := Low [0, 1, 2] (3162 * 256 - 1) c

theorem LowLeft.start {c : Plan.Core} (h : LowLeft c) : Within (CastleBy false 3 (Heads [0, 1, 2]) (anyStarts [0, 1, 2]) 76 (3162 * 256 - 1)) 0 c := by
  obtain ⟨a, b, d, e, f, g⟩ := h.hangs _ rfl
  exact Low.start h (.inl ⟨a, b, d, e, f, .inl g⟩)

theorem left_door {X : Smb.Level.Cls} (N E k : Nat) : Leg oneOne 1910 (fun q c => LowLeft c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 124) E q c.p.ram ∨ Wide.Rest X q c :=
  (low_leg ground_paced (by decide) (fun _ h => h.start) N E k).mono (fun _ _ h => h) fun _ _ _ h => .inl h

/-! ## The costs -/

/-- What small Mario's old kind of high grab needs: the walk behind the slide, from every height. `HighSeen` does without. -/
def Descents : Prop := ∀ y s, 0x08 ≤ y → y ≤ 0xA1 → Descent y s

/-- The kinds of grabs, each with its cost. -/
inductive Kind : Nat → Plan.Core → Prop
  | high {y : UInt8} {s : Ram} {c : Plan.Core} : Descents → HighGrab y s c → Kind 133 c
  | fair {c : Plan.Core} : LowGrab c → Kind 125 c
  | left {c : Plan.Core} : LowLeft c → Kind 124 c
  | rightFair {c : Plan.Core} : LowRightLate c → Kind 101 c
  | right {c : Plan.Core} : LowRight c → Kind 100 c
  | seenFair {c : Plan.Core} : LowSeen c → FairHold c.p.ram → Kind 125 c
  | seen {c : Plan.Core} : LowNear c → Kind 124 c
  | stuck {c : Plan.Core} : LowStuck c → Kind 124 c
  | back {c : Plan.Core} : LowBack c → Kind 124 c
  | highSeen {c : Plan.Core} : HighSeen c → Kind 151 c
  | highStuck {c : Plan.Core} : HighStuck c → Kind 151 c
  | highBackEdge {c : Plan.Core} : HighBackEdge c → Kind 61 c
  | highBack {c : Plan.Core} : HighBack c → Kind 85 c

/-- **It costs `k` moves or more.** -/
def Hold (k : Nat) : Smb.Level.Cls := fun _ c => ∃ k', k ≤ k' ∧ Kind k' c

theorem Hold.mono {j k q p : Nat} {c : Plan.Core} (h : Hold k q c) (l : j ≤ k) : Hold j p c := by
  obtain ⟨k', a, b⟩ := h; exact ⟨k', Nat.le_trans l a, b⟩
theorem Kind.hold {k q : Nat} {c : Plan.Core} (h : Kind k c) : Hold k q c := ⟨k, Nat.le_refl _, h⟩

theorem _root_.Smb.Level.Leg.inl_of {S : Spec} {T : Nat} {A P Q : Smb.Level.Cls} (h : Leg S T A P) : Leg S T A fun q c => P q c ∨ Q q c := h.mono (fun _ _ h => h) fun _ _ _ h => .inl h

theorem Kind.door {X : Smb.Level.Cls} (k N E m : Nat) : Leg oneOne 1910 (fun q c => Kind k c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + k) E q c.p.ram ∨ Wide.Rest X q c := by
  rintro q₀ c₀ ⟨h, h2⟩
  cases h with
  | high W h => exact high_door W N E m q₀ c₀ ⟨⟨_, _, h⟩, h2⟩
  | fair h => exact low_door N E m q₀ c₀ ⟨h, h2⟩
  | left h => exact left_door N E m q₀ c₀ ⟨h, h2⟩
  | rightFair h => exact right_late_door N E m q₀ c₀ ⟨h, h2⟩
  | right h => exact right_door N E m q₀ c₀ ⟨h, h2⟩
  | seenFair h f => exact Leg.inl_of (low_fair_door N E m) q₀ c₀ ⟨⟨h, f⟩, h2⟩
  | seen h => exact Leg.inl_of (low_near_door N E m) q₀ c₀ ⟨h, h2⟩
  | stuck h => exact Leg.inl_of (low_stuck_leg 124 N E m (by decide)) q₀ c₀ ⟨h, h2⟩
  | back h => exact Leg.inl_of (low_back_door N E m) q₀ c₀ ⟨h, h2⟩
  | highSeen h => exact Leg.inl_of (high_seen_door N E m) q₀ c₀ ⟨h, h2⟩
  | highStuck h => exact Leg.inl_of (high_held_door 90 (by decide) N E m) q₀ c₀ ⟨h, h2⟩
  | highBackEdge h => exact Leg.inl_of (high_edge_door N E m) q₀ c₀ ⟨h, h2⟩
  | highBack h => exact Leg.inl_of (high_back_door N E m) q₀ c₀ ⟨h, h2⟩

/-- **From any grab to the door**: `D` of `Wide.bound_1943_of_ends`. -/
theorem holds_door {X : Smb.Level.Cls} : ∀ k N E m, Leg oneOne 1910 (fun q c => Hold k q c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + k) E q c.p.ram ∨ Wide.Rest X q c := by
  rintro k N E m q₀ c₀ ⟨⟨k', le, h⟩, h2⟩
  exact (Kind.door k' N E m).mono (fun _ _ h => h) (fun _ _ _ h => h.imp (fun ⟨a, b, p⟩ => ⟨a, b, p.mono (by omega) (by omega)⟩) id) q₀ c₀ ⟨h, h2⟩

/-- It fits. -/
theorem bound_of_holds {X : Smb.Level.Cls} {Y P B HoldW : Nat → Smb.Level.Cls} (A : CarriedOn X) (C : Unit.Counted Y) (F : Wide.Ends X Y P B Hold HoldW)
    (DW : ∀ k start m, Leg oneOne 1910 (fun q c => start ≤ q ∧ HoldW k q c ∧ m ≤ count c.p.ram)
      fun q c => start + k ≤ q ∧ Unit.Walks c ∧ m ≤ count c.p.ram ∨ Wide.Rest X q c) : Smb.Plan.CpuCleanBound 1943 := Wide.bound_1943_of_ends A C F holds_door DW

/-! ## From the tick of the grab -/

/-- **What has to be known behind the tick of a low grab**, beside `Grabbed`. -/
structure Stands (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  untouched : Untouched c.p.ram
  /-- `$0E` = 5 already, and `$70B`, `$746`, `$747` are 0. -/
  auto : Known autos c.p.ram
  world : World c.p.ram
  wait : c.p.ram 0x789 = 0x18
  run : c.p.ram 0x783 ≤ 0x18
  swift : Swift c.p.ram
  low : 0xA0 ≤ c.p.ram 0xCE
  high : c.p.ram 0xCE ≤ 0xA4
  page : c.p.ram 0x6D = 0x0C
  hold : c.p.ram 0x490 = 0xFD ∨ c.p.ram 0x490 = 0xFF
  lock : c.p.ram 0x723 ∈ locks
  area : c.p.ram 0x74E = 1
  size : (c.p.ram 0x754, c.p.ram 0x714) ∈ sizes
  pole : Known poleMap c.p.ram

variable {c : Plan.Core} {r : Ram}

theorem edge_screens : (edges.all fun n => decide (0xC49 < n) || screens.any fun sc => sc.all fun d => (edgeCells n).any fun e => e.1 == d.1 && e.2.sub d.2) = true := by
  native_decide

/-- The screen of `Swift` is one of `screens`. -/
theorem Swift.screen (h : Swift r) : ∃ sc ∈ screens, Known sc r := by
  obtain ⟨n, hn, k, far⟩ := h.edge
  have t := List.all_eq_true.1 edge_screens n hn
  rw [Bool.or_eq_true, decide_eq_true_eq] at t
  obtain ⟨sc, hs, t⟩ := List.any_eq_true.1 (t.resolve_left (by omega))
  refine ⟨sc, hs, fun d hd => ?_⟩
  obtain ⟨e, he, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 t d hd)
  rw [Bool.and_eq_true, beq_iff_eq] at t
  rw [← t.1]; exact VS.sub_sound t.2 (k e he)

/-- His place on the pole, with the screen's edge left of him. -/
theorem Swift.pace_held (h : Swift r) (page : r 0x6D = 0x0C) (x : 0x59 ≤ r 0x86) : pace r = 256 * (0xC00 + (r 0x86).toNat) + (r 0x400).toNat := by
  obtain ⟨n, hn, e, far⟩ := h.edge
  have x' : 0x59 ≤ (r 0x86).toNat := UInt8.le_iff_toNat_le.1 x
  have b1 : r 0x71A = (n / 256).toUInt8 := one_of e (by simp [edgeCells])
  have b2 : r 0x71C = (n % 256).toUInt8 := one_of e (by simp [edgeCells])
  have w := List.all_eq_true.1 edge_word n hn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at w
  have L : pos16 (r 0x71A) (r 0x71C) = n.toUInt16 := by rw [b1, b2]; exact w.1
  have nl : n.toUInt16.toNat = n := UInt16.toNat_ofNat_of_lt' (by show _ < 65536; omega)
  have P : (pos16 0x0C (r 0x86)).toNat = 0xC00 + (r 0x86).toNat := by
    have : pos16 0x0C (r 0x86) = 0xC00 + (r 0x86).toUInt16 := by unfold pos16; bv_decide
    have := (r 0x86).toNat_lt
    rw [‹pos16 0x0C (r 0x86) = _›, UInt16.toNat_add, UInt8.toNat_toUInt16]
    show (3072 + _) % 65536 = _; omega
  have key : q32 (hc r) = (0xC00 + (r 0x86).toUInt32) * 256 + (r 0x400).toUInt32 := by
    have h1 : pos16 (r 0x71A) (r 0x71C) < pos16 0x0C (r 0x86) := by rw [UInt16.lt_iff_toNat_lt, L, nl, P]; omega
    have h2 : pos16 (r 0x71A) (r 0x71C) < 0xCA2 := by rw [UInt16.lt_iff_toNat_lt, L, nl]; exact w.2
    have := pace_word (r 0x71A) (r 0x71C) (r 0x86) (r 0x400) h1 h2 (r 0x71B) (r 0x71D) (r 0x3A1) (r 0x57) (r 0x6FF) (r 0x755) (r 0x785)
    rw [← this]; unfold hc; rw [page]; rfl
  have big := (r 0x86).toNat_lt
  have big' := (r 0x400).toNat_lt
  unfold pace; rw [key, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_add, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
  show ((3072 + (r 0x86).toNat) % 4294967296 * 256 % 4294967296 + (r 0x400).toNat) % 4294967296 = _
  omega

theorem low_grips : ∀ y ∈ lowHeights, (0x59, 1, y) ∈ grips := by decide
theorem low_height {y : UInt8} (a : 0xA0 ≤ y) (b : y ≤ 0xA4) : y ∈ lowHeights := by
  simp only [lowHeights, List.mem_cons, List.not_mem_nil, or_false]; bv_decide

section
attribute [local irreducible] last poleMap way loaderCells locks sizes screens

/-- The cells of `Grip`. -/
theorem Stands.cells (S : Stands c) (G : Grabbed 5 6 r c.p.ram) {f : UInt8} (e : c.p.ram 0x33 = f) :
    ∃ sc ∈ screens, ∃ z ∈ sizes, Known (gripCells sc z (c.p.ram 0x86) f [c.p.ram 0xCE]) c.p.ram := by
  obtain ⟨sc, hs, k⟩ := S.swift.screen
  refine ⟨sc, hs, _, S.size, fun d hd => ?_⟩
  unfold gripCells at hd
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem G.climbs
      · exact one_mem e
      · exact one_mem G.speed
      · exact one_mem G.force
      · exact one_mem S.page
      · exact one_mem rfl
      · exact one_mem rfl
      · exact one_mem G.screen
      · rcases S.hold with h | h <;> simp [VS.mem, h]
      · exact one_mem (auto_of S.auto (by simp))
      · simpa [VS.mem] using S.lock
      · exact one_mem S.area
      · exact one_mem rfl
      · exact one_mem rfl
    · exact k d hd
  · exact S.pole d hd

/-- **A low grab on the left.** -/
theorem Stands.left (S : Stands c) (G : Grabbed 5 6 r c.p.ram) (f : c.p.ram 0x33 = 1) {mds : List UInt8} {p : Nat} (md : c.p.ram 0x45 ∈ mds)
    (hp : 3161 * 256 + (c.p.ram 0x400).toNat ≤ p) : Low mds p c := by
  have x : c.p.ram 0x86 = 0x59 := (G.side.resolve_right fun k => absurd (f.symm.trans k.1) (by decide)).2
  refine ⟨S.entry, S.aligned, S.up, S.untouched, S.auto, S.world, ⟨by rw [S.wait]; decide, ?_⟩, S.low, x, S.wait, S.run, md, ?_, S.swift⟩
  · obtain ⟨sc, hs, z, hz, k⟩ := S.cells G f
    exact ⟨sc, hs, z, hz, _, low_grips _ (low_height S.low S.high), by rw [x] at k; exact k⟩
  · rw [S.swift.pace_held S.page (by rw [x]; decide), x, show (0x59 : UInt8).toNat = 89 from rfl]; omega

/-- **A low grab on the right.** -/
theorem Stands.right (S : Stands c) (G : Grabbed 5 6 r c.p.ram) (f : c.p.ram 0x33 = 2) {mds : List UInt8} {p : Nat} (md : c.p.ram 0x45 ∈ mds)
    (hp : 3161 * 256 + (c.p.ram 0x400).toNat ≤ p) : FromRight mds p c := by
  have x : c.p.ram 0x86 = 0x67 := (G.side.resolve_left fun k => absurd (f.symm.trans k.1) (by decide)).2
  refine ⟨S.entry, S.aligned, S.up, S.untouched, S.auto, S.world, ⟨⟨?_, ?_⟩, x, low_height S.low S.high, by rw [S.wait]; decide⟩, S.wait, S.run, md, ?_, S.swift⟩
  · rw [settle_other (by decide), S.wait]; decide
  · obtain ⟨sc, hs, z, hz, k⟩ := S.cells G f
    rw [x] at k
    refine ⟨sc, hs, z, hz, (0x67, 2, 0xA0), by decide, fun d hd => ?_⟩
    unfold gripCells at hd
    by_cases e : d.1 = 0xCE
    · rcases List.mem_append.1 hd with hd | hd
      · rcases List.mem_append.1 hd with hd | hd
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          case inr.inr.inr.inr.inr.inr.inl => exact one_mem settle_same
          all_goals exact absurd e (by dsimp only; decide)
        · have t := List.all_eq_true.1 (List.all_eq_true.1 screens_height sc hs) d (List.mem_append_left _ hd)
          rw [e] at t; exact absurd t (by decide)
      · exact absurd e (pole_height d hd)
    · rw [settle_other e]
      refine k d ?_
      unfold gripCells
      rcases List.mem_append.1 hd with hd | hd
      · refine List.mem_append_left _ ?_
        rcases List.mem_append.1 hd with hd | hd
        · refine List.mem_append_left _ ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
          rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h
          case inr.inr.inr.inr.inr.inr.inl => rw [h] at e; exact absurd rfl e
          all_goals simp [h]
        · exact List.mem_append_right _ hd
      · exact List.mem_append_right _ hd
  · rw [S.swift.pace_held S.page (by rw [x]; decide), x, show (0x67 : UInt8).toNat = 103 from rfl]; omega
end

theorem Stands.heads (S : Stands c) : c.p.ram 0x45 ∈ ([0, 1, 2] : List UInt8) := by rcases S.swift.dir with h | h <;> rw [h] <;> decide

/-- **On the left a low grab costs 124.** -/
theorem Grabbed.left {q : Nat} (G : Grabbed 5 6 r c.p.ram) (S : Stands c) (f : c.p.ram 0x33 = 1) : Hold 124 q c :=
  (Kind.left (S.left G f S.heads (by have := (c.p.ram 0x400).toNat_lt; omega))).hold

/-- **With `FairHold` 125.** -/
theorem Grabbed.fair {q : Nat} (G : Grabbed 5 6 r c.p.ram) (S : Stands c) (f : c.p.ram 0x33 = 1) (h : FairHold c.p.ram) : Hold 125 q c := by
  have z := (c.p.ram 0x400).toNat_lt
  refine (Kind.fair ?_).hold
  rcases h with h | ⟨h, l, a⟩ | l
  · exact .inl (S.left G f (by rw [h]; decide) (by omega))
  · have : (c.p.ram 0x400).toNat < 176 := UInt8.lt_iff_toNat_lt.1 l
    exact .inr (.inr ⟨S.left G f (by rw [h]; decide) (by omega), a⟩)
  · have : (c.p.ram 0x400).toNat < 48 := UInt8.lt_iff_toNat_lt.1 l
    exact .inr (.inl (S.left G f S.heads (by omega)))

/-- **On the right 100.** -/
theorem Grabbed.right {q : Nat} (G : Grabbed 5 6 r c.p.ram) (S : Stands c) (f : c.p.ram 0x33 = 2) : Hold 100 q c :=
  (Kind.right (S.right G f S.heads (by have := (c.p.ram 0x400).toNat_lt; omega))).hold

/-- **With `FairHold` 101.** -/
theorem Grabbed.right_fair {q : Nat} (G : Grabbed 5 6 r c.p.ram) (S : Stands c) (f : c.p.ram 0x33 = 2) (h : FairHold c.p.ram) : Hold 101 q c := by
  have z := (c.p.ram 0x400).toNat_lt
  refine (Kind.rightFair ?_).hold
  rcases h with h | ⟨h, l, a⟩ | l
  · exact .inl (S.right G f (by rw [h]; decide) (by omega))
  · have : (c.p.ram 0x400).toNat < 176 := UInt8.lt_iff_toNat_lt.1 l
    exact .inr (.inr ⟨S.right G f (by rw [h]; decide) (by omega), a⟩)
  · have : (c.p.ram 0x400).toNat < 48 := UInt8.lt_iff_toNat_lt.1 l
    exact .inr (.inl (S.right G f S.heads (by omega)))

/-- **What is asked of the grabs in the first nine moves.** -/
structure Seized (X Y : Smb.Level.Cls) : Prop where
  /-- Above `$A2`. -/
  high : ∀ {k n q c c'}, k ≤ 8 → Fitted k n c → Nearing q c → X q c → Y q c → X (q + 1) c' → Tick oneOne c 1 c' → Clings (q + 1) c' → Grabbed 5 6 c.p.ram c'.p.ram →
    c'.p.ram 0xCE < 0xA2 → ∃ y s, HighGrab y s c'
  /-- From `$A2` on, in the ninth move. -/
  low : ∀ {n q c c'}, Fitted 8 n c → Nearing q c → X q c → Y q c → X (q + 1) c' → Tick oneOne c 1 c' → Clings (q + 1) c' → Grabbed 5 6 c.p.ram c'.p.ram →
    0xA2 ≤ c'.p.ram 0xCE → Stands c'
  /-- In the ninth move he is 16 pixels or more from the screen's left edge, so he hangs on the left. -/
  side : ∀ {n q c c'}, n ≤ 401 → Fitted 8 n c → Nearing q c → X q c → Y q c → X (q + 1) c' → Tick oneOne c 1 c' → Clings (q + 1) c' → Grabbed 5 6 c.p.ram c'.p.ram →
    0xA2 ≤ c'.p.ram 0xCE → c'.p.ram 0x33 = 1

theorem nearing_grab {q : Nat} {c c' : Plan.Core} (N : Nearing q c) (t : Tick oneOne c 1 c') (C : Clings (q + 1) c') : Grabbed 5 6 c.p.ram c'.p.ram :=
  ((Grab.grab_any N.entry (.inl N.calm.engine) N.untouched.task).2 1 c' t).2.2 C.on

/-- `Nine.high`. -/
theorem Seized.takes8 {X Y : Smb.Level.Cls} (W : Descents) (Z : Seized X Y) : Takes8 X Y (Hold 133) := fun hk F N x y x' t C l => by
  obtain ⟨_, _, h⟩ := Z.high (by omega) F N x y x' t C (nearing_grab N t C) l
  exact (Kind.high W h).hold

/-- **`Nine.ninth`, for `n` ≤ 401.** `Takes9` has no bound for `n`; `ninth_leg` has it where it uses it (1015 + `n` ≤ `q` < 1416). -/
theorem Seized.takes9 {X Y : Smb.Level.Cls} (W : Descents) (Z : Seized X Y) {n q : Nat} {c c' : Plan.Core} (hn : n ≤ 401) (F : Fitted 8 n c) (N : Nearing q c) (x : X q c) (y : Y q c)
    (x' : X (q + 1) c') (t : Tick oneOne c 1 c') (C : Clings (q + 1) c') : ∃ k, 125 ≤ k ∧ Hold k (q + 1) c' := by
  have G := nearing_grab N t C
  rcases u8_split (c'.p.ram 0xCE) 0xA2 with l | l
  · obtain ⟨_, _, h⟩ := Z.high (by omega) F N x y x' t C G l
    exact ⟨133, by decide, (Kind.high W h).hold⟩
  · exact ⟨125, Nat.le_refl _, Grabbed.fair G (Z.low F N x y x' t C G l) (Z.side hn F N x y x' t C G l) ((F.ninth hn t C.on).resolve_left fun k => u8_absurd k l)⟩

#print axioms holds_door
#print axioms bound_of_holds
#print axioms Seized.takes8
#print axioms Seized.takes9
end Smb.Level.Surface.Home
