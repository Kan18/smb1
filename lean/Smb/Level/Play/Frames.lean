import Smb.Level.Play.Body
import Smb.Level.Play.Route
import Smb.Level.Play.Probed
import Smb.Level.Play.Sink

/-!
# The kinds of frame in which Mario is alive, grows, is hurt or dies: what is followed, and the cuts

A frame is a head, from the pause test `$80F0` to the enemies `$AEF6`, and a tail from there to `$8178` (`Route`). There are
seven heads and six tails. Here are their modes and stations, and the boxes at which a tail starts. `Kit` is what an area
must supply. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)

/-! ## Two more cuts -/

/-- `pc` is reached only with one of the facts `alts`. Nothing happens there. -/
def factCut (g : Global) (pc : UInt16) (alts : List Cells) : Cut where
  pc := pc
  pre b := alts.any fun l => l.all fun c => (known g b c.1).sub c.2
  after b := [b]

def factJoint (A : Area) (hl : A.limitsOk = true) (pc : UInt16) (alts : List Cells) : Joint A where
  cut := factCut A.G pc alts
  eff r r' := r' = r ∧ ∃ l ∈ alts, ∀ c ∈ l, c.2.mem (r c.1) = true
  sound := fun {x c} _ h f _ => by
    simp only [factCut, List.any_eq_true, List.all_eq_true] at h
    obtain ⟨l, hm, h⟩ := h
    exact Thru.here f.hold.bad (f.mem.quiet hl) ⟨⟨x, List.mem_singleton.2 rfl, f⟩,
      ⟨rfl, l, hm, fun d hd => VS.sub_sound (h d hd) (known_mem f.hold d.1)⟩, fun _ _ => rfl⟩

/-- A cut that no part gets to. -/
def noJoint (A : Area) : Joint A where
  cut := { pc := 0, pre := fun _ => false, after := fun _ => [] }
  eff _ _ := False
  sound := fun _ h => by cases h

/-- `j`, with one of the facts `alts` known behind it. -/
def altJoint {A : Area} (j : Joint A) (alts : List Cells) : Joint A where
  cut := { j.cut with after := fun b => (j.cut.after b).flatMap fun y => alts.map fun l => { y with cells := sorted (l ++ y.cells) } }
  eff := j.eff
  need r := j.need r ∧ ∀ r', A.Mem r' → j.eff r r' → ∃ l ∈ alts, ∀ d ∈ l, d.2.mem (r' d.1) = true
  sound := fun {x c} hpc hpre f hn => (j.sound hpc hpre f hn.1).mono fun c' ⟨⟨y, hy, fy⟩, e, s⟩ => by
    obtain ⟨l, hl, hd⟩ := hn.2 _ fy.mem e
    refine ⟨⟨_, List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨l, hl, rfl⟩⟩, { fy with hold := { fy.hold with cells := fun d h => ?_ } }⟩, e, s⟩
    rcases List.mem_append.1 (mem_sorted h) with h | h
    · exact hd d h
    · exact fy.hold.cells d h

/-- The right foot's probe leaves all cells alone but its own. -/
def Footed (r r' : Ram) : Prop := ∀ a, a ∉ Probe.used → r' a = r a

/-- `probeJoint` with more said of what it leaves alone. -/
def footJoint (A : Area) (hl : A.limitsOk = true) (hf : A.free Probe.used = true) : Joint A where
  cut := probeCut A.G
  eff := Footed
  need r := A.Mem r → r 0xCE < 0xD0 → r (Probe.spot r) ≠ 0x11
  sound := by
    intro x c hpc hpre f hn
    have hh := f.hold
    simp only [probeCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨hs, hp⟩, hy⟩, hce⟩ := hpre
    have on : c.p.ram 0xCE < 0xD0 := by
      have := VS.sub_sound hce (known_mem hh 0xCE)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨n, hn, e⟩ := this
      rw [← e, UInt8.lt_iff_toNat_lt]
      show n % 256 < 208
      omega
    have ne := hn f.mem on
    have y3 : c.p.regs.y = 1 ∨ c.p.regs.y = 8 ∨ c.p.regs.y = 15 := by
      have := VS.sub_sound hy hh.y
      simpa [VS.mem] using this
    have still {m : Ram} (h : ∀ a, a ∉ Probe.used → m a = c.p.ram a) : A.Mem m :=
      f.mem.write hl hf (by decide) h
    refine (Probe.foot (S := A.spec) (V := V) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩
      (mem_flags _ (VS.sub_sound hp hh.p)) (by decide) y3 on fun m hm => (still hm).quiet hl).mono ?_
    rintro c' ⟨⟨p, m, I, h3⟩, other, h2, ht, h4, h6, h7⟩
    have m' : A.Mem c'.p.ram := still other
    have t := foot_tile f.mem on ne
    refine ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [I.prg]; exact f.code i hi, I.nmi, ?_, m'⟩,
      other, fun a ha => other a (by revert a; decide)⟩
    refine ⟨by rw [I.regs], by rw [I.regs]; exact hs.symm, by rw [I.regs]; exact t, by rw [I.regs]; rfl, ?_, by rw [I.regs]; exact flags_mem _ h3,
      by rw [I.regs]; exact Ins.irq h3, I.bad, fun d hd => ?_, m'.glob, fun _ _ => rfl⟩
    · rw [I.regs]
      show (VS.set [2, 9, 16]).mem (c.p.regs.y + 1) = true
      rcases y3 with e | e | e <;> rw [e] <;> rfl
    · rcases List.mem_append.1 hd with hd | hd
      · simp only [footCells, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · show VS.mem _ (c'.p.ram 2) = true
          rw [h2]; exact row_mem on
        · show VS.mem _ (c'.p.ram 3) = true
          rw [ht]; exact t
        · exact nib_mem h4
        · show VS.mem _ (c'.p.ram 6) = true
          rw [h6]; exact lo_mem (Probe.col_le _ _ _)
        · show VS.mem _ (c'.p.ram 7) = true
          rw [h7]; rfl
      · obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
        rw [other d.1 (by simpa using hn)]
        exact hh.cells d hd

/-! ## The modes -/

/-- Mario's cells that are held in every mode, besides the loader's and the screen's. -/
def his : List UInt16 := [0x6D, 0x86, 0x400, 0x71B, 0x71D, 0x3A1, 0x33, 0x45, 0x700, 0x703, 0x705, 0x70A, 0x6FF]

/-- Up to his routine nothing is done to him. -/
def waiting : Follow := { held := loading.held ++ his ++ [0x57, 0x9F, 0x433, 0x1D, 0x756, 0x0E, 0x747, 9, 0x70B, 0x70D, 0x74E, 0x6DE] }
/-- The same, but the change of size may begin. -/
def swelling : Follow := { held := loading.held ++ his ++ [0x57, 0x9F, 0x433, 0x1D, 0x756, 0x0E, 0x747, 9, 0x74E, 0x6DE], loose := [(0x70B, .set [1]), (0x70D, .set [0])] }
/-- The same, but he may get back into normal control. -/
def waking : Follow := { held := loading.held ++ his ++ [0x57, 0x9F, 0x433, 0x1D, 0x756, 9, 0x70B, 0x70D, 0x74E, 0x6DE], loose := [(0x0E, .set [8]), (0x747, .set [0])] }
/-- Behind his routine; `ex` is held as well. Only `sinkJoint` makes `$0E` 3. -/
def moving (ex : List UInt16) : Follow :=
  { held := loading.held ++ his ++ [0x57, 0x747, 9, 0x70B, 0x70D, 0x6DE] ++ ex, loose := airs ++ [(0x0E, .set [6])] }
/-- The same, with a run for every box behind the cut: whether he has started down a pipe is not forgotten. -/
def pushed (ex : List UInt16) : Follow := { moving ex with solo := true }
/-- While the enemies run. -/
def foes (ex : List UInt16) (lo : Cells) : Follow :=
  { held := loading.held ++ his ++ [9, 0x0E, 0x747, 0x6DE] ++ ex, loose := (0x57, .set [0]) :: airs ++ lo }
/-- He is small, or gets so. -/
def small : Cells := [(0x756, .set [0])]
/-- He is dying: only the screen and the loader matter, and that he is small, so that an injury is another death. -/
def dying : Follow := { held := loading.held ++ [0x0E, 0x756, 0x6DE] }
def fallen : Follow := { held := loading.held ++ [0x756, 0x6DE], loose := [(0x0E, .set [6, 0xB])] }
def dead : Follow := { held := loading.held ++ [0x6DE], loose := (0x0E, .set [6, 0xB]) :: small }

/-- A mode in which nothing moves him. -/
theorem drift_of {m : Follow} (h1 : mine.all m.held.contains = true) (h2 : 0x57 ∈ m.held ∨ (0x57, VS.set [0]) ∈ m.loose)
    (h3 : ∀ c ∈ airs, c.1 ∈ m.held ∨ c ∈ m.loose) {r r' : Ram} (h : m.Still r r') : Drift r r' := by
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
  refine ⟨fun a ha => h.1 a (h1 a ha), ?_, fun c hc => (h3 c hc).elim (fun k => .inl (h.1 _ k)) fun k => h.2 c k⟩
  rcases h2 with k | k
  · exact .inl (h.1 _ k)
  · exact (h.2 _ k).imp id fun k => by simpa [VS.mem] using k

theorem waiting_drift {r r' : Ram} (h : waiting.Still r r') : Drift r r' :=
  drift_of (by decide) (.inl (by decide)) (fun c hc => .inl (by revert c; simp [airs, waiting])) h
theorem swelling_drift {r r' : Ram} (h : swelling.Still r r') : Drift r r' :=
  drift_of (by decide) (.inl (by decide)) (fun c hc => .inl (by revert c; simp [airs, swelling])) h
theorem waking_drift {r r' : Ram} (h : waking.Still r r') : Drift r r' :=
  drift_of (by decide) (.inl (by decide)) (fun c hc => .inl (by revert c; simp [airs, waking])) h
theorem moving_drift {ex : List UInt16} {r r' : Ram} (h : (moving ex).Still r r') : Drift r r' :=
  drift_of (by simp [moving, mine, his, loading]) (.inl (by simp [moving])) (fun c hc => .inr (List.mem_append_left _ hc)) h
theorem foes_drift {ex : List UInt16} {lo : Cells} {r r' : Ram} (h : (foes ex lo).Still r r') : Drift r r' :=
  drift_of (by simp [foes, mine, his, loading]) (.inr (List.mem_append_left _ List.mem_cons_self))
    (fun c hc => .inr (List.mem_append_left _ (List.mem_cons_of_mem _ hc))) h

theorem moving_load {ex : List UInt16} {r r' : Ram} (h : (moving ex).Still r r') : ∀ a ∈ loading.held, r' a = r a :=
  fun a ha => h.1 a (by simp only [moving, List.mem_append]; exact .inl (.inl (.inl ha)))
theorem foes_load {ex : List UInt16} {lo : Cells} {r r' : Ram} (h : (foes ex lo).Still r r') : ∀ a ∈ loading.held, r' a = r a :=
  fun a ha => h.1 a (by simp only [foes, List.mem_append]; exact .inl (.inl (.inl ha)))

/-- Behind his routine the push finds what `body_moved` needs. -/
theorem moving_colliding {ex : List UInt16} {r r' : Ram} (h : (moving ex).Still r r') : colliding.Still r r' := by
  refine ⟨fun a ha => h.1 a ?_, fun c hc => ?_⟩
  · have : ∀ a ∈ colliding.held, a ∈ (moving []).held := by decide
    exact List.mem_append_left _ (by simpa [moving] using this a ha)
  · simp only [colliding, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h.2 _ (by simp [moving, airs])
    · exact h.2 _ (by simp [moving, airs])
    · exact h.2 _ (by simp [moving, airs])
    · refine (h.2 (0x0E, .set [6]) (by simp [moving])).imp id fun k => ?_
      have k : r' 0x0E = 6 := by simpa [VS.mem] using k
      simp [VS.mem, k]

theorem sunk_colliding {r r' : Ram} (h : Sunk r r') : colliding.Still r r' := by
  refine ⟨fun a ha => h.2.2 a (by revert a; decide) (by revert a; decide), fun c hc => ?_⟩
  simp only [colliding, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact .inl (h.2.2 _ (by decide) (by decide))
  · exact .inl (h.2.2 _ (by decide) (by decide))
  · exact .inl (h.2.2 _ (by decide) (by decide))
  · exact .inr (by simp [VS.mem, h.1])

theorem footed_colliding {r r' : Ram} (h : Footed r r') : colliding.Still r r' := .of_same fun a ha => h a (by revert a; decide)

/-! ## What an area supplies -/

/-- What the level loader is checked to leave alone. -/
def loadAll : List UInt16 := mine ++ [0x57, 0x9F, 0x433, 0x1D, 0x0E, 0x747, 9, 0x70B, 0x70D, 0x756, 0x6DE]

structure Area.Kit (A : Area) (s0 top : Nat) where
  lim : A.limitsOk = true
  tock : A.puts tockCells = true
  anim : A.puts animCells = true
  hitO : A.puts (hitCells [9, 0xB]) = true
  hitB : A.puts (hitCells [0xB]) = true
  hitL : A.puts (hitCells [9, 0xA, 0xB, 0xC]) = true
  hm : String
  hz : String
  move : A.stretchAt hm [8, 0xA] [] = true
  size : A.stretchAt hz [0xA] [(0x70B, .set [1])] = true
  push : A.pushOk = true
  scroll : A.free Scroll.moved = true
  free : A.free Probe.used = true
  need : Ram → Prop
  fits : ∀ r, need r → ∃ cs, A.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true
  loads : A.Loads
  keeps : A.loadKeeps loadAll = true
  /-- The loader's place is followed. -/
  watch : Prop
  /-- The loader is in a case its proof covers while it is at most `top` in. -/
  stage : ∀ x, (watch → Behind A.listEnd top x) → need x
  room : watch → top < 16 * A.lastCol
  /-- Mario stays short of this pixel. -/
  lane : Nat
  lane_ok : lane ≤ 65535
  /-- What `$0E` can be, besides 6, when he is off to somewhere else: 3 where he can enter a pipe. -/
  downs : List UInt8
  downs_ok : ∀ v ∈ downs, v = 3
  /-- A cut behind his routine that does no more than the right foot's probe. -/
  aim : Joint A
  aim_eff : ∀ x y, aim.eff x y → Footed x y
  /-- The cut where he starts down a pipe, or `noJoint` where he cannot. -/
  sink : Joint A
  sink_eff : ∀ x y, sink.eff x y → Sunk x y
  sink_free : ∀ x, sink.need x
  /-- What is known of his place behind his routine. -/
  alts : List Cells
  /-- With the screen `s0` in and Mario short of pixel `lane`, the cut `aim` finds what it needs, and one of `alts` holds. -/
  aimed : ∀ y, s0 ≤ Scroll.screen y → Scroll.screen y < 0xFF00 → (place y = 65535 ∨ place y < lane) → shown (hc y) = true → aim.need y
  spots : ∀ y, s0 ≤ Scroll.screen y → Scroll.screen y < 0xFF00 → (place y = 65535 ∨ place y < lane) → shown (hc y) = true →
    ∃ l ∈ alts, ∀ d ∈ l, d.2.mem (y d.1) = true
  dry : ∀ r, A.Mem r → r 0x74E ≠ 0
  ten : ∀ r, A.Mem r → (r 0x70D).toNat ≤ 9

section
variable {A : Area} {s0 top : Nat} (k : A.Kit s0 top)

def Area.Kit.loadJ : Joint A := loadJointIn A k.lim k.need k.fits k.loads loadAll k.keeps

/-! ## The heads -/

/-- He is frozen. -/
def Area.Kit.frozen (m : Follow) : List (Station A) := [(.must, pauseJoint A k.lim, waiting), (.gate, tickJoint A k.lim k.tock, m)]

/-- His routine runs, `j`, behind the timers, `t`. -/
def Area.Kit.runs (t j : Joint A) (ex : List UInt16) : List (Station A) :=
  [(.must, pauseJoint A k.lim, waiting), (.gate, t, waiting), (.each, j, moving ex), (.opt, k.aim, moving ex),
    (.opt, k.sink, moving ex), (.opt, pushJoint A k.lim k.push, pushed ex)]

def Area.Kit.tickJ : Joint A := tickJoint A k.lim k.tock
def Area.Kit.incJ : Joint A := incJoint A k.lim k.tock
def Area.Kit.moveJ : Joint A := altJoint (moveJointAt A k.lim [8, 0xA] k.move) k.alts
def Area.Kit.sizeJ : Joint A := altJoint (sizeJoint A k.lim [0xA] k.size) k.alts

/-- He is dying. -/
def Area.Kit.dies : List (Station A) :=
  [(.must, pauseJoint A k.lim, dying), (.gate, markJointAt A k.lim 0x8175, fallen), (.opt, scrollJoint A k.lim k.scroll, fallen)]

/-! ## The tails -/

/-- With at most one injury or timer end, `vs`, before the loader, perhaps after a step of the change of size. -/
def Area.Kit.tailSize : List (Station A) := [(.opt, hitJoint A k.lim [0xB] k.hitB, foes [0x70B, 0x70D] small), (.must, k.loadJ, foes [0x70B, 0x70D] small)]
def Area.Kit.tailAnim : List (Station A) := (.must, animJoint A k.lim k.anim, foes [0x70B, 0x70D] small) :: k.tailSize
def Area.Kit.tailStill : List (Station A) := [(.opt, hitJoint A k.lim [0xB] k.hitB, foes [0x70B] small), (.must, k.loadJ, foes [0x70B] small)]
def Area.Kit.tailBack : List (Station A) := (.opt, hitJoint A k.lim [9, 0xA, 0xB, 0xC] k.hitL, foes [0x70B] small) :: k.tailStill

/-- In normal control with `$756` at 0: only a power-up or a death. -/
def openAlts : List Cells := [[(0x756, .set [0])], [(0x0E, .set [3, 6, 9, 0xB])]]
def openMode : Follow := foes [0x70B] [(0x756, .set [0, 1, 2])]
/-- Behind the first: he grows no more. -/
def struckMode : Follow := foes [0x70B] small
def Area.Kit.tailOpen : List (Station A) :=
  [(.opt, hitJoint A k.lim [9, 0xB] k.hitO, struckMode), (.opt, hitJoint A k.lim [0xB] k.hitB, struckMode),
    (.must, factJoint A k.lim 0xAF6D openAlts, foes [0x70B, 0x756] []), (.must, k.loadJ, foes [0x70B, 0x756] [])]
def Area.Kit.tailDies : List (Station A) := [(.must, k.loadJ, dead)]
end

/-! ## Where the tails start -/

/-- The bytes with `p`. -/
def bytes (p : UInt8 → Bool) : VS := .set (allBytes.filter p)

theorem mem_bytes {p : UInt8 → Bool} {u : UInt8} : (bytes p).mem u = true ↔ p u = true := by
  simp only [bytes, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter, allBytes, List.mem_map, List.mem_range, and_iff_right_iff_imp]
  exact fun _ => ⟨u.toNat, u.toNat_lt, UInt8.ofNat_toNat⟩

/-- At the enemies, with `lo` known of the cells below the stack and `hi` of those above it. -/
def tailBox (lo : Cells) (e : UInt8) (hi : Cells) (more : Cells) : Box :=
  { extEntry 0xAEF6 0xF9 with cells := lo ++ [(0x0E, .set [e]), (0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15]),
      (0x340, .set [0])] ++ hi ++ more ++ [(0x773, .set [0, 6])] }

def fourth (u : UInt8) : Bool := u &&& 3 == 0
def within (a b u : UInt8) : Bool := a ≤ u && u ≤ b

theorem within_iff {a b u : UInt8} : within a b u = true ↔ a.toNat ≤ u.toNat ∧ u.toNat ≤ b.toNat := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]

def lastAnim (ds : List UInt8) : List Box := (ds ++ [6, 9, 0xA]).map fun e => tailBox [(9, bytes fourth)] e [(0x70B, .set [1])] [(0x747, bytes (within 0xC5 0xFE))]
def lastSize (ds : List UInt8) : List Box := (ds ++ [6, 9, 0xA]).map fun e => tailBox [(9, bytes fun u => !fourth u)] e [(0x70B, .set [1])] [(0x747, bytes (within 0xC5 0xFE))]
def lastStill (ds : List UInt8) : List Box := (ds ++ [6, 9, 0xA, 0xC]).map fun e => tailBox [] e [(0x70B, .set [0])] [(0x747, bytes (within 0xC1 0xFE))]
def lastBack (ds : List UInt8) : List Box := (ds ++ [6, 8]).map fun e => tailBox [] e [(0x70B, .set [0])] [(0x747, .set [0])]
def lastOpen (ds : List UInt8) : List Box := (ds ++ [6, 8]).map fun e => tailBox [] e [(0x70B, .set [0])] [(0x747, .set [0]), (0x756, .set [0])]
def lastDies : List Box := [{ extEntry 0xAEF6 0xF9 with cells := [(0x0E, .set [6, 0xB]), (0x1FA, .set [0x77]), (0x1FB, .set [0x81]),
  (0x1FC, .set [0x10, 0x11, 0x14, 0x15]), (0x340, .set [0]), (0x756, .set [0]), (0x773, .set [0, 6])] }]

theorem knows_dies {r : Ram} (h : Knows lastDies r) : (r 0x0E = 6 ∨ r 0x0E = 0xB) ∧ r 0x756 = 0 := by
  obtain ⟨y, hy, k⟩ := h
  rw [lastDies, List.mem_singleton] at hy
  subst hy
  exact ⟨by simpa [VS.mem] using k (0x0E, .set [6, 0xB]) List.mem_cons_self, by simpa [VS.mem] using k (0x756, .set [0]) (by simp)⟩

theorem knows_tail {lo hi more : Cells} {es : List UInt8} {r : Ram} (h : Knows (es.map fun e => tailBox lo e hi more) r) :
    r 0x0E ∈ es ∧ ∀ d : UInt16 × VS, d ∈ lo ++ hi ++ more → d.2.mem (r d.1) = true := by
  obtain ⟨y, hy, k⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  have k (d : UInt16 × VS) (hd : d ∈ lo ++ [(0x0E, .set [e]), (0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15]),
      (0x340, .set [0])] ++ hi ++ more ++ [(0x773, .set [0, 6])]) : d.2.mem (r d.1) = true := k d hd
  refine ⟨?_, fun d hd => k d ?_⟩
  · have := k (0x0E, .set [e]) (by simp)
    have : r 0x0E = e := by simpa [VS.mem] using this
    rw [this]; exact he
  · simp only [List.mem_append] at hd ⊢
    rcases hd with (hd | hd) | hd
    · exact .inl (.inl (.inl (.inl hd)))
    · exact .inl (.inl (.inr hd))
    · exact .inl (.inr hd)

/-! ## Taking a trip apart -/

section
variable {g e : Bool} {m m' : Follow} {R : Ram → Ram → Prop} {es : List (Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram}

theorem Trip.must (t : Trip g e m ((.must, R, m') :: es) r r') : ∃ a b, m.Still r a ∧ R a b ∧ Trip g e m' es b r' := by
  rcases t with ⟨h, _⟩ | ⟨h, _⟩ | t
  · cases h
  · cases h
  · exact t
theorem Trip.each (t : Trip g e m ((.each, R, m') :: es) r r') : ∃ a b, m.Still r a ∧ R a b ∧ Trip g e m' es b r' := by
  rcases t with ⟨h, _⟩ | ⟨h, _⟩ | t
  · cases h
  · cases h
  · exact t
theorem Trip.goes (t : Trip false e m ((.gate, R, m') :: es) r r') : ∃ a b, m.Still r a ∧ R a b ∧ Trip false e m' es b r' := by
  rcases t with ⟨h, _⟩ | ⟨_, h, _⟩ | t
  · cases h
  · cases h
  · exact t
theorem Trip.gate (t : Trip g e m ((.gate, R, m') :: es) r r') : m.Still r r' ∨ ∃ a b, m.Still r a ∧ R a b ∧ Trip g e m' es b r' := by
  rcases t with ⟨h, _⟩ | ⟨_, _, h⟩ | t
  · cases h
  · exact .inl h
  · exact .inr t
theorem Trip.opt (t : Trip g e m ((.opt, R, m') :: es) r r') : Trip g e m es r r' ∨ ∃ a b, m.Still r a ∧ R a b ∧ Trip g e m' es b r' := by
  rcases t with ⟨_, t⟩ | ⟨h, _⟩ | t
  · exact .inl t
  · cases h
  · exact .inr t

/-- A trip that is not whole has not got to the end. -/
theorem Trip.not_whole : ∀ {m : Follow} {es : List (Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram}, Trip true false m es r r' →
    (∀ s ∈ es, s.1 ≠ .gate) → False
  | _, [], _, _, t, _ => by cases t.1
  | _, s :: _, _, _, t, h => by
    rcases t with ⟨_, t⟩ | ⟨h', _⟩ | ⟨_, _, _, _, t⟩
    · exact t.not_whole fun s hs => h s (List.mem_cons_of_mem _ hs)
    · exact h s List.mem_cons_self h'
    · exact t.not_whole fun s hs => h s (List.mem_cons_of_mem _ hs)
end

/-- A condition that every mode and every cut keeps, and that gives what the cuts need. -/
theorem Needs2.inv {A : Area} (Q : Ram → Prop) : ∀ {m : Follow} {js : List (Station A)} {r : Ram},
    (∀ m' ∈ m :: js.map (·.2.2), ∀ x y, m'.Still x y → Q x → Q y) → (∀ j ∈ js, ∀ x y, j.2.1.eff x y → Q x → Q y) →
    (∀ j ∈ js, ∀ x, Q x → j.2.1.need x) → Q r → Needs2 m js r
  | _, [], _, _, _, _, _ => True.intro
  | m, j :: js, r, hs, he, hn, q => by
    refine ⟨fun _ => Needs2.inv Q (fun m' hm' => hs m' ?_) (fun j' hj => he j' (List.mem_cons_of_mem _ hj))
      (fun j' hj => hn j' (List.mem_cons_of_mem _ hj)) q, fun a ha => ?_⟩
    · simp only [List.map_cons, List.mem_cons] at hm' ⊢
      exact hm'.imp id .inr
    · have qa := hs m List.mem_cons_self _ _ ha q
      refine ⟨hn j List.mem_cons_self a qa, fun b hb => Needs2.inv Q (fun m' hm' => hs m' ?_) (fun j' hj => he j' (List.mem_cons_of_mem _ hj))
        (fun j' hj => hn j' (List.mem_cons_of_mem _ hj)) (he j List.mem_cons_self _ _ hb qa)⟩
      simp only [List.map_cons, List.mem_cons] at hm' ⊢
      exact .inr hm'

#print axioms footJoint
#print axioms Needs2.inv
end Smb.Level.Play
