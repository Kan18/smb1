import Smb.Level.Surface.StrollHigh
import Smb.Level.Surface.StrollSlipFrame

/-!
# From a high grab to the foot of the pole, at any screen edge

`slip_leg`: from `HighAny`, with the screen's left edge anywhere from `$B67` to `$C49`, the flag is down (`SlipEnd`) after 61 moves of `$77F` or more, whatever the height of the
grab: the flag goes from `$32` at most to `$AA`, 2 pixels in a move. With the edge from `$B7C` on he is then at the foot of the pole after 25 more (`high_any_leg`, 86 in all).
With the edge from `$B6B` to `$B7B` the screen holds him at the pole for any number of moves (`high_stuck_leg`).
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Sweep (Aligned)
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)

variable {lo hi : UInt16} {y : UInt8} {c : Plan.Core}

/-- What the slide leaves alone, and the walk behind it needs. -/
structure SlipBy (lo hi : UInt16) (r : Ram) : Prop where
  up : r 0x759 = 0
  dir : r 0x45 ∈ ([0, 1, 2, 3] : List UInt8)
  edge : (hc r).R = (hc r).L + 255
  screen : lo ≤ (hc r).L ∧ (hc r).L ≤ hi

theorem SlipBy.same {r e : Ram} (h : SlipBy lo hi r) (k : ∀ a ∈ slidRest, e a = r a) : SlipBy lo hi e := by
  have l : (hc e).L = (hc r).L ∧ (hc e).R = (hc r).R := by
    simp only [hc, HC.L, HC.R, k 0x71A (by decide), k 0x71B (by decide), k 0x71C (by decide), k 0x71D (by decide), and_self]
  exact ⟨(k _ (by decide)).trans h.up, by rw [k _ (by decide)]; exact h.dir, by rw [l.1, l.2]; exact h.edge, by rw [l.1]; exact h.screen⟩

/-- `t` moves of `$77F` behind the grab, `$0E` still 4. -/
structure SlipOn (lo hi : UInt16) (y : UInt8) (t : Nat) (c : Plan.Core) : Prop where
  at_ : SlipAt c
  engine : c.p.ram 0x0E = 4
  few : t ≤ 122
  height : 0x9E ≤ c.p.ram 0xCE ∨ y.toNat + t ≤ (c.p.ram 0xCE).toNat
  flag : 0x30 + t ≤ (c.p.ram 0xD4).toNat ∧ (c.p.ram 0xD4).toNat ≤ 0x32 + 2 * t
  lock : (c.p.ram 0x723).toNat = 1 + t
  run : (c.p.ram 0x783).toNat ≤ 24 - t
  by_ : SlipBy lo hi c.p.ram

/-- **The flag is down**: behind the frame in which `$0E` has become 5. He still holds the pole. -/
structure SlipEnd (lo hi : UInt16) (y : UInt8) (c : Plan.Core) : Prop where
  at_ : SlipAt c
  engine : c.p.ram 0x0E = 5
  height : 0x9E ≤ c.p.ram 0xCE ∨ y.toNat + 61 ≤ (c.p.ram 0xCE).toNat
  low : c.p.ram 0xCE ≤ 0xA0
  side : c.p.ram 0x789 = 0
  run : c.p.ram 0x783 = 0
  lock : 0x3E ≤ (c.p.ram 0x723).toNat ∧ (c.p.ram 0x723).toNat ≤ 124
  by_ : SlipBy lo hi c.p.ram

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap counts locks heights clearSky farSky skyAt

theorem heights_span : ∀ v ∈ allBytes, 0x08 ≤ v ∧ v ≤ 0xA1 → v ∈ heights := by unfold heights; native_decide

theorem HighAny.start (h1 : 0xB67 ≤ lo) (h2 : hi ≤ 0xC49) (h : HighAny lo hi y c) : SlipOn lo hi y 0 c where
  at_ := by
    refine ⟨h.entry, h.aligned, h.untouched, ⟨⟨fun d hd => ?_, ?_, slip_screen h.edge ⟨UInt16.le_trans h1 h.screen.1, UInt16.le_trans h.screen.2 h2⟩, h.world, h.sky⟩, h.slot,
      ⟨h.flag.1, UInt8.le_trans h.flag.2 (by decide)⟩, h.calm⟩⟩
    · simp only [slipHis, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem h.climbs
      · exact one_mem h.face
      · exact one_mem h.rest.1
      · exact one_mem h.rest.2
      · exact one_mem h.page
      · exact one_mem h.place
      · exact one_mem h.one
      · rcases h.hold with f | f <;> (dsimp only; rw [f]; decide)
      · exact h.calm _ (by simp)
      · exact one_mem h.area
    · rw [h.height]; exact heights_span _ (Play.mem_allBytes _) h.span
  engine := h.engine
  few := by omega
  height := .inr (by rw [h.height]; exact Nat.le_refl _)
  flag := ⟨UInt8.le_iff_toNat_le.1 h.flag.1, UInt8.le_iff_toNat_le.1 h.flag.2⟩
  lock := by rw [h.lock]; rfl
  run := UInt8.le_iff_toNat_le.1 h.run
  by_ := ⟨h.up, h.dir, h.edge, h.screen⟩

/-- **One frame**: a pause, one move more, or the flag is down, after 60 moves or more. -/
theorem SlipOn.next {t : Nat} (h : SlipOn lo hi y t c) {N E q : Nat} (ph : Phased (N + t) E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧
      ((SlipOn lo hi y t c' ∧ Phased (N + t) E (q + 1) c'.p.ram) ∨ (SlipOn lo hi y (t + 1) c' ∧ Phased (N + (t + 1)) E (q + 1) c'.p.ram) ∨
        (60 ≤ t ∧ SlipEnd lo hi y c' ∧ Phased (N + (t + 1)) E (q + 1) c'.p.ram)) := by
  have few := h.few
  have x := slip_next h.at_ h.engine (counts_mem _ (Play.mem_allBytes _) (by rw [h.lock]; omega) (by rw [h.lock]; omega)) ph
  refine ⟨x.1, fun n c' tk => ?_⟩
  obtain ⟨n1, ct, st, k, m⟩ := x.2 n c' tk
  have by' := h.by_.same k
  refine ⟨n1, ct, ?_⟩
  rcases m with ⟨m, ph'⟩ | ⟨m, ph'⟩
  · exact .inl ⟨⟨st, m.engine, few, by rw [m.y]; exact h.height, by rw [m.flag]; exact h.flag, by rw [m.lock]; exact h.lock, by rw [m.run]; exact h.run, by'⟩, ph'⟩
  have d := down_facts _ (Play.mem_allBytes _) _ m.y (heights_high _ h.at_.state.on.height)
  have up : 0x9E ≤ c'.p.ram 0xCE ∨ y.toNat + (t + 1) ≤ (c'.p.ram 0xCE).toNat := by
    rcases h.height with a | a
    · exact .inl (d.2.1 a)
    · exact d.1.imp id fun b => by omega
  have run : (c'.p.ram 0x783).toNat ≤ 24 - (t + 1) := by
    have := h.run
    rw [m.run, lower_nat _ (Play.mem_allBytes _)]; omega
  have lk : (c'.p.ram 0x723).toNat = 1 + (t + 1) := by
    rw [m.lock, UInt8.toNat_add, h.lock]; show (1 + t + 1) % 256 = _; omega
  have fl := h.flag
  refine .inr ?_
  rcases m.flag with ⟨a, b, f⟩ | ⟨a, b, f⟩
  · have z := flag_nat _ (Play.mem_allBytes _) a
    refine .inl ⟨⟨st, b, by omega, up, ?_, lk, run, by'⟩, ph'⟩
    rcases f with f | f <;> rw [f] <;> omega
  · have a' := UInt8.le_iff_toNat_le.1 a
    rw [show (0xAA : UInt8).toNat = 170 from rfl] at a'
    have t60 : 60 ≤ t := by omega
    exact .inr ⟨t60, ⟨st, b, up.imp id fun b => by omega, d.2.2.2, m.side, UInt8.toNat_inj.1 (show _ = 0 by omega), by omega, by'⟩, ph'⟩

/-- **From the grab until the flag is down: 61 moves of `$77F` or more**, from any height. -/
theorem slip_leg (h1 : 0xB67 ≤ lo) (h2 : hi ≤ 0xC49) (y : UInt8) (N E k : Nat) : Leg oneOne 1910 (fun q c => HighAny lo hi y c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => SlipEnd lo hi y c ∧ k ≤ count c.p.ram ∧ Phased (N + 61) E q c.p.ram := by
  refine Leg.of_inv (fun q c => ∃ t, SlipOn lo hi y t c ∧ k ≤ count c.p.ram ∧ Phased (N + t) E q c.p.ram)
    (fun q c h => ⟨0, h.1.start h1 h2, h.2.1, h.2.2⟩) (fun q c _ ⟨t, h, _, ph⟩ => (h.next ph).1) ?_
  rintro q c n c' _ ⟨t, h, hk, ph⟩ tk _
  obtain ⟨rfl, ct, ⟨h', ph'⟩ | ⟨h', ph'⟩ | ⟨lo, h', ph'⟩⟩ := (h.next ph).2 n c' tk
  · exact .inl ⟨t, h', by rw [ct]; exact hk, ph'⟩
  · exact .inl ⟨t + 1, h', by rw [ct]; exact hk, ph'⟩
  · exact .inr ⟨h', by rw [ct]; exact hk, ph'.mono (by omega) (by omega)⟩

/-! ## Behind the slide -/

theorem SlipEnd.body (h : SlipEnd lo hi y c) : Known clingHis c.p.ram := fun d hd => by
  have b := h.at_.state.on.body
  simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try (refine b _ ?_; simp [slipHis]; done)
  have all : ∀ v ∈ allBytes, 1 ≤ v.toNat → v.toNat ≤ 126 → v ∈ locks := by unfold locks; native_decide
  simpa [VS.mem] using all _ (Play.mem_allBytes _) (by have := h.lock; omega) (by have := h.lock; omega)

theorem SlipEnd.tall (h : SlipEnd lo hi y c) (hy : 0x08 ≤ y) : 0x45 ≤ c.p.ram 0xCE ∧ c.p.ram 0xCE ≤ 0xA4 :=
  ⟨lowest y (Play.mem_allBytes _) _ (Play.mem_allBytes _) hy h.height, UInt8.le_trans h.low (by decide)⟩

/-- **With the screen's left edge from `$B7C`** he is where the frames on the pole with `$0E` = 5 begin, with 25 moves to go. -/
theorem SlipEnd.top (h1 : 0xB7C ≤ lo) (h2 : hi ≤ 0xC49) (hy : 0x08 ≤ y) (h : SlipEnd lo hi y c) : PoleTop (c.p.ram 0xCE) c.p.ram c ∧ togo c.p.ram = 25 := by
  have on := h.at_.state.on
  have calm := h.at_.state.calm
  have x59 : c.p.ram 0x86 = 0x59 := one_of on.body (by simp [slipHis])
  refine ⟨⟨h.at_.entry, h.at_.aligned, h.at_.untouched, h.by_.up, one_of calm (by simp),
    ⟨h.engine, one_of calm (by simp), h.body, ⟨(0x59, 1), by decide, x59, one_of on.body (by simp [slipHis])⟩, h.tall hy, by rw [h.side]; decide,
      by rw [h.run]; exact ⟨by decide, fun _ => UInt8.zero_le⟩, h.by_.edge, ⟨UInt16.le_trans h1 h.by_.screen.1, UInt16.le_trans h.by_.screen.2 h2⟩, on.world, on.sky⟩, ?_, fun _ _ => rfl⟩, ?_⟩
  · have := h.low
    unfold settled; split
    · rfl
    · rename_i n; exact UInt8.le_antisymm (UInt8.not_lt.1 n) this
  · unfold togo; rw [x59, h.side]; decide

/-- **With the edge from `$B6B` to `$B7B`** the screen holds him there. -/
theorem SlipEnd.held (h1 : 0xB6B ≤ lo) (h2 : hi ≤ 0xB7B) (hy : 0x08 ≤ y) (h : SlipEnd lo hi y c) : ∃ l, HeldAt l c := by
  have on := h.at_.state.on
  have calm := h.at_.state.calm
  have o {a : UInt16} {v : UInt8} (m : (a, VS.set [v]) ∈ slipHis) : c.p.ram a = v := one_of on.body m
  obtain ⟨l, hl, e⟩ := held_edges h.by_.edge (UInt16.le_trans h1 h.by_.screen.1) (UInt16.le_trans h.by_.screen.2 h2)
  have lk : c.p.ram 0x723 ∈ locks := by simpa [VS.mem] using h.body (0x723, .set locks) (by simp [clingHis])
  have fr : c.p.ram 0x490 = 0xFD ∨ c.p.ram 0x490 = 0xFF := by simpa [VS.mem] using on.body (0x490, .set [0xFD, 0xFF]) (by simp [slipHis])
  exact ⟨l, h.at_.entry, h.at_.aligned, h.at_.untouched, h.by_.up, one_of calm (by simp), h.engine, one_of calm (by simp), o (by simp [slipHis]), o (by simp [slipHis]),
    one_of calm (by simp), o (by simp [slipHis]), lk, ⟨hl, e⟩, h.tall hy, by rw [h.side]; decide, on.world, on.sky,
    .inl ⟨o (by simp [slipHis]), ⟨o (by simp [slipHis]), o (by simp [slipHis])⟩, fr, (0x59, 1), (far_spots l hl).1, o (by simp [slipHis]), o (by simp [slipHis])⟩⟩

/-! ## The two legs -/

/-- **From a high grab to the foot of the pole: 86 moves of `$77F`**, 61 for the slide and 25 behind it, with any screen edge from `$B7C` on. -/
theorem high_any_leg (y : UInt8) (N E k : Nat) :
    Leg oneOne 1910 (fun q c => HighAny 0xB7C 0xC49 y c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => (∃ v s, PoleFoot v s c ∧ (hc s).L ≤ 0xC49 ∧ s 0x45 ∈ ([0, 1, 2, 3] : List UInt8)) ∧ k ≤ count c.p.ram ∧ Phased (N + 86) E q c.p.ram := by
  rintro q₀ c₀ ⟨h, h2⟩
  have hy := h.span.1
  let D : Cls := fun q c => (∃ v s, PoleFoot v s c ∧ (hc s).L ≤ 0xC49 ∧ s 0x45 ∈ ([0, 1, 2, 3] : List UInt8)) ∧ k ≤ count c.p.ram ∧ Phased (N + 86) E q c.p.ram
  have a := (slip_leg (by decide) (by decide) y N E k (lo := 0xB7C) (hi := 0xC49)).mono (fun _ _ h => h)
    (E' := fun q c => (SlipEnd 0xB7C 0xC49 y c ∧ k ≤ count c.p.ram ∧ Phased (N + 61) E q c.p.ram) ∨ D q c) fun _ _ _ h => .inl h
  refine (a.comp ?_) q₀ c₀ ⟨h, h2⟩
  rintro q c ⟨g, g2⟩
  obtain ⟨t, e⟩ := g.top (by decide) (by decide) hy
  exact (cling_leg _ c.p.ram 25 (N + 61) E k).mono (fun _ _ h => h) (fun _ _ _ x => ⟨⟨_, c.p.ram, x.1, g.by_.screen.2, g.by_.dir⟩, x.2⟩) q c ⟨⟨t, by omega⟩, g2⟩

/-- **A high grab with the edge from `$B6B` to `$B7B`**: 61 moves of the slide, and then any number `T` in which he is held at the pole, with `$0E` = 5 and `$746` = 0. -/
theorem high_stuck_leg (y : UInt8) (T N E k : Nat) (hT : 1 ≤ T) :
    Leg oneOne 1910 (fun q c => HighAny 0xB6B 0xB7B y c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 61 + T) E q c.p.ram := by
  rintro q₀ c₀ ⟨h, h2⟩
  have hy := h.span.1
  have a := (slip_leg (by decide) (by decide) y N E k (lo := 0xB6B) (hi := 0xB7B)).mono (fun _ _ h => h)
    (E' := fun q c => (SlipEnd 0xB6B 0xB7B y c ∧ k ≤ count c.p.ram ∧ Phased (N + 61) E q c.p.ram) ∨ (Unit.Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 61 + T) E q c.p.ram)) fun _ _ _ h => .inl h
  refine (a.comp ?_) q₀ c₀ ⟨h, h2⟩
  rintro q c ⟨g, g2⟩
  obtain ⟨l, t⟩ := g.held (by decide) (by decide) hy
  exact (held_leg l T (N + 61) E k hT).mono (fun _ _ h => h) (fun _ _ _ x => ⟨x.1.door, x.2⟩) q c ⟨t, g2⟩
end

#print axioms high_any_leg
#print axioms high_stuck_leg
end Smb.Level.Surface.Home
