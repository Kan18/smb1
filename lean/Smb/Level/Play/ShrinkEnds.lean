import Smb.Level.Play.ShrinkRead
import Smb.Level.Play.ShrinkTail
import Smb.Level.Play.ShrinkFoes
import Smb.Level.Play.EndingTicks

/-!
# A hurt Mario while the picture shrinks: the end of the frame, for any interruption

* `front`: from the start of a frame to the pause test and the count: a paused frame changes nothing, any other counts `$747` down.
* `Low`: below the screen.
* `ends`: from the enemies on. They leave him alone; `$70B` and `$70D` go on in every fourth frame (`Pic`), and `$755` is his place on the screen.
-/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play.Idle

/-! ## Up to the count -/

/-- The state behind the count. -/
structure Front (r p : Ram) : Prop where
  same : ∀ i ∈ still, i ≠ 0x747 → i ≠ 0x09 → p i = r i
  two : 2 ≤ r 0x747
  count : p 0x747 = r 0x747 - 1
  turn : p 0x09 = r 0x09 + 1
def Paused (r r' : Ram) : Prop := ∀ i ∈ idleM.held, r' i = r i

theorem front {hints : String} {st : Cells} {m : Follow} {pc : UInt16} {s : UInt8} {l : Cells} (ok : frontOk hints st m pc s l = true) (hp : plainly l = true)
    (hs : ∀ d ∈ Idle.early :: st, d.1 ∈ idleM.held) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (mem : passing.Mem c.p.ram) (hst : ∀ d ∈ Idle.early :: st, d.2.mem (c.p.ram d.1) = true) :
    Thru passing.spec [] c fun c' => passing.Ran Paused c.p.ram c' ∨
      Mid pc s l c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ ∃ p, Front c.p.ram p ∧ m.Still p c'.p.ram := by
  refine (passing.start start_ok h hf h2 mem).bind fun c1 R => ?_
  have f1 : passing.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) passing_limits (Area.routine passing_loader) _ _ _ _ gate_ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l' e' box same t =>
    obtain rfl := Option.some.inj e'
    obtain ⟨y, hy, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    have w2 : ∀ i ∈ idleM.held, c2.p.ram i = c.p.ram i := fun i hi => (t.2.1 i hi).trans (R.same i (List.mem_append_right _ hi))
    have s2 : ∀ i ∈ saved, c2.p.ram i = c.p.ram i := fun i hi => (same i hi).trans (R.same i (List.mem_append_left _ hi))
    have f3 : passing.Fit (gateBox (Idle.early :: st)) c2 := by
      refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
      · rw [w2 _ (hs d hd)]; exact hst d hd
    refine (Thru.drop (Area.trip passing_limits (Area.routine passing_loader) (frontJs m) _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f3
      (Needs2.trivial (fun j hj r => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact True.intro
        · rw [List.mem_singleton.1 hj]; exact True.intro) _))).mono fun c' T => ?_
    cases T with
    | done a b m' e s t =>
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      rcases Trip.gate t with t | ⟨_, _, _, _, t⟩
      · exact .inl ⟨a, b, m', e, fun i hi => (s i hi).trans (s2 i hi), fun i hi => ((h1.trans t).1 i hi).trans (w2 i hi)⟩
      · cases t.1
    | fit l' e' box s t =>
      obtain rfl := Option.some.inj e'
      obtain ⟨b, hb, f'⟩ := box
      obtain rfl := List.mem_singleton.1 hb
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      obtain ⟨p, q, h3, d, t⟩ := Trip.goes t
      have d : Tocked p q := d
      have st : ∀ i ∈ idleM.held, p i = c.p.ram i := fun i hi => ((h1.trans h3).1 i hi).trans (w2 i hi)
      have k7 := st 0x747 (by decide)
      exact .inr ⟨.of_fit hp f', fun i hi => (s i hi).trans (s2 i hi), q, ⟨fun i hi n7 n9 => (d.2.2.2 i n7 n9).trans (st i ((by decide : ∀ i ∈ still, i ∈ idleM.held) i hi)), k7 ▸ d.1, k7 ▸ d.2.1, st 0x09 (by decide) ▸ d.2.2.1⟩, t.2⟩

/-! ## Below the screen -/

def lowC : List UInt16 := (0x1D :: tells.tail ++ core).filter (· != 0x723)
/-- He is given up (`$0E` = 6) only below the screen, where the screen is locked. -/
structure Low (x y : Ram) : Prop where
  same : ∀ i ∈ lowC, y i = x i
  lock : y 0x723 = x 0x723 ∨ y 0x723 = 1 ∧ 2 ≤ x 0xB5
  task : y 0x0E = x 0x0E ∨ y 0x0E = 6 ∧ y 0x723 = 1

theorem low_read {x y : Ram} (t : Trip false true feetM (effs2 deepJs) x y) : Low x y := by
  have feet {a b : Ram} (h : Low x a) (k : feetM.Still a b) : Low x b :=
    ⟨fun i hi => (k.1 i ((by decide : ∀ i ∈ lowC, i ∈ feetM.held) i hi)).trans (h.same i hi), by rw [k.1 0x723 (by decide)]; exact h.lock,
      by rw [k.1 0x723 (by decide), k.1 0x0E (by decide)]; exact h.task⟩
  refine Trip.run (Q := Low x) (fun y k => feet ⟨fun _ _ => rfl, .inl rfl, .inl rfl⟩ k) (fun j hj a b z q ef k => ?_) t
  simp only [effs2, deepJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · have ef : Holed a b := ef
    refine feet ⟨fun i hi => (ef.1 i ((by decide : ∀ i ∈ lowC, i ≠ 0x723) i hi)).trans (q.same i hi), ?_, ?_⟩ k
    · rcases ef.2 with e | ⟨e, two⟩
      · rw [e]; exact q.lock
      · exact .inr ⟨e, by rw [← q.same 0xB5 (by decide)]; exact two⟩
    · rw [ef.1 0x0E (by decide)]
      refine q.task.imp id fun u => ⟨u.1, ?_⟩
      rcases ef.2 with e | ⟨e, _⟩
      · rw [e]; exact u.2
      · exact e
  · obtain ⟨e, l, hl, f⟩ := (show b = a ∧ ∃ l ∈ ([[(0x723, .set [1])]] : List Cells), ∀ c ∈ l, c.2.mem (a c.1) = true from ef)
    obtain rfl := List.mem_singleton.1 hl
    subst e
    have one : b 0x723 = 1 := by simpa [VS.mem] using f _ (List.mem_singleton.2 rfl)
    refine ⟨fun i hi => (k.1 i ((by decide : ∀ i ∈ lowC, i ∈ deepM.held) i hi)).trans (q.same i hi), by rw [k.1 0x723 (by decide)]; exact q.lock, ?_⟩
    rw [k.1 0x723 (by decide)]
    rcases k.2 (0x0E, .set [6]) (List.mem_singleton.2 rfl) with e | e
    · rw [show z 0x0E = b 0x0E from e]; exact q.task
    · exact .inr ⟨by simpa [VS.mem] using e, one⟩

/-! ## From the enemies on -/

/-- The picture's count, seen from the state behind the timers. -/
def Pic (y r' : Ram) : Prop :=
  y 0x70B = 0 ∧ r' 0x70B = 0 ∨
  y 0x70B = 1 ∧ y 0x09 &&& 3 ≠ 0 ∧ r' 0x70B = 1 ∧ r' 0x70D = y 0x70D ∨
  y 0x70B = 1 ∧ y 0x09 &&& 3 = 0 ∧ (y 0x70D < 9 ∧ r' 0x70D = y 0x70D + 1 ∧ r' 0x70B = 1 ∨ y 0x70D = 9 ∧ r' 0x70D = 0 ∧ r' 0x70B = 0)
/-- `$755` is his place on the screen; in odd frames, where he blinks, it may be the old one. -/
def Sees (y r' : Ram) : Prop := r' 0x755 = y 0x86 - y 0x71C ∨ y 0x09 &&& 1 = 1 ∧ r' 0x755 = y 0x755

def lookL : List UInt16 := still.filter fun a => ![0x755, 0x70B, 0x70D].contains a
def endL : List UInt16 := lookL.filter fun a => ![0x0E, 0x7F8].contains a
structure Looks (y z : Ram) : Prop where
  same : ∀ i ∈ lookL, z i = y i
  pic : Pic y z
  sees : Sees y z
structure Ends (y r' : Ram) : Prop where
  same : ∀ i ∈ endL, r' i = y i
  task : r' 0x0E = y 0x0E ∨ y 0x0E = 4 ∧ r' 0x0E = 5
  pic : Pic y r'
  sees : Sees y r'

/-- He is drawn again. -/
theorem see_last {m : List UInt16 → Follow} {L : List UInt16} (h1 : ∀ i ∈ 0x3AD :: 0x755 :: L, i ∈ (m [0x3AD]).held) (h2 : ∀ i ∈ 0x755 :: L, i ∈ (m []).held) (hn : 0x755 ∉ L)
    {b z : Ram} (t : Trip false true (m [0x3AD]) (effs2 [(.opt, seeJ, m [])]) b z) (e : b 0x755 = b 0x3AD) : z 0x755 = b 0x3AD ∧ ∀ i ∈ L, z i = b i := by
  rcases Trip.opt t with t | ⟨u, v, k, ef, t⟩
  · exact ⟨(t.2.1 _ (h1 _ (by simp))).trans e, fun i hi => t.2.1 i (h1 i (by simp [hi]))⟩
  · have ef : Seen u v := ef
    exact ⟨((t.2.1 _ (h2 _ (by simp))).trans ef.1).trans (k.1 _ (h1 _ (by simp))),
      fun i hi => ((t.2.1 i (h2 i (by simp [hi]))).trans (ef.2 i fun e => hn (e ▸ hi))).trans (k.1 i (h1 i (by simp [hi])))⟩

/-- In an even frame. -/
theorem even_read {m : List UInt16 → Follow} {L : List UInt16} (h1 : ∀ i ∈ 0x3AD :: 0x755 :: L, i ∈ (m [0x3AD]).held) (h2 : ∀ i ∈ 0x755 :: L, i ∈ (m []).held) (hn : 0x755 ∉ L) (hn' : 0x3AD ∉ L)
    (h86 : 0x86 ∈ L) (h71 : 0x71C ∈ L) {y z : Ram} (t : Trip false true (m []) (effs2 (evenJs m)) y z) : z 0x755 = y 0x86 - y 0x71C ∧ ∀ i ∈ L, z i = y i := by
  obtain ⟨a, b, k1, e1, t⟩ := Trip.each t
  have e1 : Related a b := e1
  obtain ⟨c, d, k2, e2, t⟩ := Trip.each t
  have e2 : Seen c d := e2
  have z1 := see_last h1 h2 hn t (e2.1.trans (e2.2 _ (by decide)).symm)
  have ab : ∀ i ∈ L, b i = y i := fun i hi => (e1.2 i fun e => hn' (e ▸ hi)).trans (k1.1 i (h2 i (by simp [hi])))
  have cd : ∀ i ∈ L, d i = y i := fun i hi => ((e2.2 i fun e => hn (e ▸ hi)).trans (k2.1 i (h1 i (by simp [hi])))).trans (ab i hi)
  refine ⟨z1.1.trans ?_, fun i hi => (z1.2 i hi).trans (cd i hi)⟩
  rw [e2.2 0x3AD (by decide), k2.1 0x3AD (h1 _ (by simp)), e1.1, k1.1 0x86 (h2 _ (by simp [h86])), k1.1 0x71C (h2 _ (by simp [h71]))]

/-- In an odd frame he may not be drawn. -/
theorem odd_read {m : List UInt16 → Follow} {L : List UInt16} (h1 : ∀ i ∈ 0x3AD :: 0x755 :: L, i ∈ (m [0x3AD]).held) (h2 : ∀ i ∈ 0x755 :: L, i ∈ (m []).held) (hn : 0x755 ∉ L) (hn' : 0x3AD ∉ L)
    (h86 : 0x86 ∈ L) (h71 : 0x71C ∈ L) {y z : Ram} (t : Trip false true (m []) (effs2 (oddJs m)) y z) : (z 0x755 = y 0x86 - y 0x71C ∨ z 0x755 = y 0x755) ∧ ∀ i ∈ L, z i = y i := by
  obtain ⟨a, b, k1, e1, t⟩ := Trip.each t
  have e1 : Related a b := e1
  have ab : ∀ i ∈ L, b i = y i := fun i hi => (e1.2 i fun e => hn' (e ▸ hi)).trans (k1.1 i (h2 i (by simp [hi])))
  have ad : b 0x3AD = y 0x86 - y 0x71C := by rw [e1.1, k1.1 0x86 (h2 _ (by simp [h86])), k1.1 0x71C (h2 _ (by simp [h71]))]
  rcases Trip.opt t with t | ⟨c, d, k2, e2, t⟩
  · rcases Trip.opt t with t | ⟨c, d, k2, e2, t⟩
    · refine ⟨.inr ((t.2.1 _ (h1 _ (by simp))).trans ((e1.2 _ (by decide)).trans (k1.1 _ (h2 _ (by simp))))), fun i hi => (t.2.1 i (h1 i (by simp [hi]))).trans (ab i hi)⟩
    · have e2 : Seen c d := e2
      exact ⟨.inl (((t.2.1 _ (h2 _ (by simp))).trans e2.1).trans ((k2.1 _ (h1 _ (by simp))).trans ad)),
        fun i hi => (((t.2.1 i (h2 i (by simp [hi]))).trans (e2.2 i fun e => hn (e ▸ hi))).trans (k2.1 i (h1 i (by simp [hi])))).trans (ab i hi)⟩
  · have e2 : Seen c d := e2
    have z1 := see_last h1 h2 hn t (e2.1.trans (e2.2 _ (by decide)).symm)
    exact ⟨.inl (z1.1.trans (((e2.2 _ (by decide)).trans (k2.1 _ (h1 _ (by simp)))).trans ad)),
      fun i hi => (z1.2 i hi).trans (((e2.2 i fun e => hn (e ▸ hi)).trans (k2.1 i (h1 i (by simp [hi])))).trans (ab i hi))⟩

theorem due_read {y z : Ram} (four : y 0x09 &&& 3 = 0) (one : y 0x70B = 1) (t : Trip false true (drawM []) (effs2 dueJs) y z) : Looks y z := by
  obtain ⟨a, b, k1, e1, t⟩ := Trip.each t
  have e1 : Related a b := e1
  obtain ⟨c, d, k2, e2, t⟩ := Trip.each t
  have e2 : Grown c d := e2
  obtain ⟨u, v, k3, e3, t⟩ := Trip.each t
  have e3 : Seen u v := e3
  have z1 := see_last (m := drawM) (L := 0x70B :: 0x70D :: lookL) (by decide) (by decide) (by decide) t (e3.1.trans (e3.2 _ (by decide)).symm)
  have yc : ∀ i ∈ 0x70B :: 0x70D :: lookL, c i = y i := fun i hi => ((k2.1 i ((by decide : ∀ i ∈ 0x70B :: 0x70D :: lookL, i ∈ (drawM [0x3AD]).held) i hi)).trans
    (e1.2 i ((by decide : ∀ i ∈ 0x70B :: 0x70D :: lookL, i ≠ 0x3AD) i hi))).trans (k1.1 i ((by decide : ∀ i ∈ 0x70B :: 0x70D :: lookL, i ∈ (drawM []).held) i hi))
  have dz : ∀ i ∈ 0x70B :: 0x70D :: lookL, z i = d i := fun i hi => ((z1.2 i hi).trans (e3.2 i ((by decide : ∀ i ∈ 0x70B :: 0x70D :: lookL, i ≠ 0x755) i hi))).trans
    (k3.1 i ((by decide : ∀ i ∈ 0x70B :: 0x70D :: lookL, i ∈ (drawM [0x3AD]).held) i hi))
  have ad : z 0x755 = y 0x86 - y 0x71C := by
    rw [z1.1, e3.2 _ (by decide), k3.1 _ (by decide), e2.2.2.2 _ (by decide) (by decide), k2.1 _ (by decide), e1.1, k1.1 0x86 (by decide), k1.1 0x71C (by decide)]
  refine ⟨fun i hi => (dz i (by simp [hi])).trans ((e2.2.2.2 i ((by decide : ∀ i ∈ lookL, i ≠ 0x70B) i hi) ((by decide : ∀ i ∈ lookL, i ≠ 0x70D) i hi)).trans (yc i (by simp [hi]))), ?_, .inl ad⟩
  have g := e2.2.2.1
  rw [yc 0x70D (by simp), ← dz 0x70D (by simp), ← dz 0x70B (by simp)] at g
  exact .inr (.inr ⟨one, four, g⟩)

/-- What the check of the enemies' turn asks. -/
structure Sleeps (y : Ram) : Prop where
  task : y 0x0E ∈ ([3, 4, 6, 9, 0xA, 0xC] : List UInt8)
  size : y 0x70B = 0 ∨ y 0x70B = 1
  low : 0xC1 ≤ y 0x747
  high : y 0x747 ≤ 0xFE
  early : y 0x746 = 0
  digit : hundreds.2.mem (y 0x7F8) = true

theorem Sleeps.of {x y : Ram} (h : Sleeps x) (e : ∀ i ∈ [0x0E, 0x70B, 0x747, 0x746, 0x7F8], y i = x i) : Sleeps y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0x0E (by simp)]; exact h.task
  · rw [e 0x70B (by simp)]; exact h.size
  · rw [e 0x747 (by simp)]; exact h.low
  · rw [e 0x747 (by simp)]; exact h.high
  · rw [e 0x746 (by simp)]; exact h.early
  · rw [e 0x7F8 (by simp)]; exact h.digit

theorem Sleeps.cells {y : Ram} (h : Sleeps y) : (∀ d ∈ sleepC [Idle.early], d.2.mem (y d.1) = true) := by
  intro d hd
  simp only [sleepC, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simpa [VS.mem] using h.task
  · simpa [VS.mem] using h.size
  · exact mem_bytes.2 (by simp [within, h.low, h.high])
  · simp [Idle.early, VS.mem, h.early]

/-- By itself: `bv_decide` with a `Play.Kind` in sight leaves a constant that `Play/Frame.lean` has too. -/
theorem low_bit (u : UInt8) : u &&& 1 = 0 ∨ u &&& 1 = 1 := by bv_decide

theorem looks {c : Plan.Core} (h : Mid 0xAF10 0xF9 [] c) (s : Sleeps c.p.ram) :
    Thru passing.spec [] c fun c' => Mid 0xAF19 0xF9 [] c' ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Looks c.p.ram c'.p.ram := by
  have cells {p : UInt8 → Bool} {z : List UInt8} (hp : p (c.p.ram 9) = true) (hz : c.p.ram 0x70B ∈ z) : Mid 0xAF10 0xF9 (lookC p z) c := h.with fun d hd => by
    simp only [lookC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact mem_bytes.2 hp
    · simpa [VS.mem] using s.task
    · simpa [VS.mem] using hz
    · exact mem_bytes.2 (by simp [within, s.low, s.high])
  have free {m : List UInt16 → Follow} : (∀ j ∈ evenJs m, ∀ r, j.2.1.need r) ∧ (∀ j ∈ oddJs m, ∀ r, j.2.1.need r) := by
    constructor <;> intro j hj r <;> simp only [evenJs, oddJs, List.mem_cons, List.not_mem_nil, or_false] at hj <;> rcases hj with rfl | rfl | rfl <;> trivial
  have parity := low_bit (c.p.ram 9)
  rcases s.size with z | z
  · have calm : ∀ i ∈ 0x70B :: lookL, i ∈ still.filter (· != 0x70D) := by decide
    rcases parity with e | e
    · refine (leg (m := calmM []) (js := evenJs calmM) even_calm (by decide) (by decide) free.1 (cells (by simp [evenly, e]) (by simp [z]))).mono fun c' ⟨a, b, t⟩ => ⟨a, b, ?_⟩
      obtain ⟨k5, k⟩ := even_read (m := calmM) (L := 0x70B :: lookL) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t
      exact ⟨fun i hi => k i (by simp [hi]), .inl ⟨z, (k _ (by simp)).trans z⟩, .inl k5⟩
    · refine (leg (m := calmM []) (js := oddJs calmM) odd_calm (by decide) (by decide) free.2 (cells (by simp [oddly, e]) (by simp [z]))).mono fun c' ⟨a, b, t⟩ => ⟨a, b, ?_⟩
      obtain ⟨k5, k⟩ := odd_read (m := calmM) (L := 0x70B :: lookL) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t
      exact ⟨fun i hi => k i (by simp [hi]), .inl ⟨z, (k _ (by simp)).trans z⟩, k5.imp id fun k => ⟨e, k⟩⟩
  · by_cases four : c.p.ram 9 &&& 3 = 0
    · refine (leg (m := drawM []) (js := dueJs) due_ok (by decide) (by decide) (fun j hj r => by
        simp only [dueJs, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl | rfl <;> trivial) (cells (by simp [fourth, four]) (by simp [z]))).mono
        fun c' ⟨a, b, t⟩ => ⟨a, b, due_read four z t⟩
    · rcases parity with e | e
      · refine (leg (m := drawM []) (js := evenJs drawM) even_ok (by decide) (by decide) free.1 (cells (by simp [twice, e, four]) (by simp [z]))).mono fun c' ⟨a, b, t⟩ => ⟨a, b, ?_⟩
        obtain ⟨k5, k⟩ := even_read (m := drawM) (L := 0x70B :: 0x70D :: lookL) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t
        exact ⟨fun i hi => k i (by simp [hi]), .inr (.inl ⟨z, four, (k _ (by simp)).trans z, k _ (by simp)⟩), .inl k5⟩
      · refine (leg (m := drawM []) (js := oddJs drawM) odd_ok (by decide) (by decide) free.2 (cells (by simp [oddly, e]) (by simp [z]))).mono fun c' ⟨a, b, t⟩ => ⟨a, b, ?_⟩
        obtain ⟨k5, k⟩ := odd_read (m := drawM) (L := 0x70B :: 0x70D :: lookL) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t
        exact ⟨fun i hi => k i (by simp [hi]), .inr (.inl ⟨z, four, (k _ (by simp)).trans z, k _ (by simp)⟩), k5.imp id fun k => ⟨e, k⟩⟩

theorem rest_free {m : Follow} : ∀ j ∈ restJs m, ∀ r, j.2.1.need r := fun j hj r => by
  simp only [restJs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> trivial

/-- The game timer writes its digits, `$787` and nothing else of what is followed. -/
theorem rest_eff {m : Follow} {a b : Ram} : ∀ j ∈ effs2 (restJs m), j.2.1 a b → ∀ i ∈ 0x0E :: 0x70B :: 0x70D :: 0x755 :: endL, b i = a i := by
  have out : ∀ i ∈ 0x0E :: 0x70B :: 0x70D :: 0x755 :: endL, (i < 0x800 ∧ i ≠ 0x787) ∧ inRanges (digitWrites 0xF7) i = false := by decide
  intro j hj ef i hi
  simp only [effs2, restJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact congrFun (show b = a from ef) i
  · obtain ⟨m, e, k⟩ := ef
    exact (k.same _ (out i hi).1.1 (out i hi).2).trans (e.2.2 _ (out i hi).1.1 (out i hi).1.2)
  · exact congrFun (show b = a from ef) i
theorem rest_mode {m : Follow} : ∀ j ∈ effs2 (restJs m), j.2.2 = m := by
  intro j hj
  simp only [effs2, restJs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> rfl

theorem rests {c : Plan.Core} (h : Mid 0xAF19 0xF9 [] c) (s : Sleeps c.p.ram) : Thru passing.spec [] c (passing.Ran (fun y r' =>
    (∀ i ∈ 0x70B :: 0x70D :: 0x755 :: endL, r' i = y i) ∧ (r' 0x0E = y 0x0E ∨ y 0x0E = 4 ∧ r' 0x0E = 5)) c.p.ram) := by
  have cells {e : List UInt8} (he : c.p.ram 0x0E ∈ e) : Mid 0xAF19 0xF9 (restSt e) c := h.with fun d hd => by
    simp only [restSt, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact s.digit
    · simp [Idle.early, VS.mem, s.early]
    · simpa [VS.mem] using he
    · simpa [VS.mem] using s.size
    · exact mem_bytes.2 (by simp [within, s.low, s.high])
  by_cases e4 : c.p.ram 0x0E = 4
  · refine (last_leg (m := flagM) (js := restJs flagM) flag_ok rest_free (cells (by simp [e4]))).mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
    let Q : Ram → Prop := fun u => (∀ i ∈ 0x70B :: 0x70D :: 0x755 :: endL, u i = c.p.ram i) ∧ (u 0x0E = c.p.ram 0x0E ∨ c.p.ram 0x0E = 4 ∧ u 0x0E = 5)
    have mode : ∀ {u v : Ram}, Q u → flagM.Still u v → Q v := fun {u v} q k => by
      refine ⟨fun i hi => (k.1 i ((by decide : ∀ i ∈ 0x70B :: 0x70D :: 0x755 :: endL, i ∈ flagM.held) i hi)).trans (q.1 i hi), ?_⟩
      rcases k.2 (0x0E, .set [4, 5]) (List.mem_singleton.2 rfl) with e | e
      · rw [show v 0x0E = u 0x0E from e]; exact q.2
      · have e : v 0x0E = 4 ∨ v 0x0E = 5 := by simpa [VS.mem] using e
        exact e.imp (fun e => e.trans e4.symm) fun e => ⟨e4, e⟩
    exact Trip.run (Q := Q) (fun y k => mode ⟨fun _ _ => rfl, .inl rfl⟩ k) (fun j hj x y z q ef k => by
      rw [rest_mode j hj] at k
      have w := rest_eff j hj ef
      exact mode ⟨fun i hi => (w i (List.mem_cons_of_mem _ hi)).trans (q.1 i hi), by rw [w 0x0E (by simp)]; exact q.2⟩ k) R.rel
  · have he : c.p.ram 0x0E ∈ ([3, 6, 9, 0xA, 0xC] : List UInt8) := by
      have := s.task
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e | e | e | e | e
      · simp [e]
      · exact absurd e e4
      all_goals simp [e]
    refine (last_leg (m := stillM) (js := restJs stillM) rest_ok rest_free (cells he)).mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
    have mode : ∀ {u v : Ram}, stillM.Still u v → ∀ i ∈ 0x0E :: 0x70B :: 0x70D :: 0x755 :: endL, v i = u i := fun k i hi =>
      k.1 i ((by decide : ∀ i ∈ 0x0E :: 0x70B :: 0x70D :: 0x755 :: endL, i ∈ stillM.held) i hi)
    have q := Trip.run (Q := fun u => ∀ i ∈ 0x0E :: 0x70B :: 0x70D :: 0x755 :: endL, u i = c.p.ram i) (fun y k => mode k) (fun j hj x y z q ef k i hi => by
      rw [rest_mode j hj] at k
      exact ((mode k i hi).trans (rest_eff j hj ef i hi)).trans (q i hi)) R.rel
    exact ⟨fun i hi => q i (List.mem_cons_of_mem _ hi), .inl (q _ (by simp))⟩

/-- **From the enemies on**, for any interruption (and for a pipe, the pole, or a fall out of the screen that has just begun). -/
theorem ends {c : Plan.Core} (h : Mid 0xAEF6 0xF9 [] c) (s : Sleeps c.p.ram) : Thru passing.spec [] c (passing.Ran Ends c.p.ram) := by
  refine (leg (m := stillM) (js := []) foes_ok (by decide) (by decide) (by simp) (h.with s.cells)).bind fun c1 ⟨h1, s1, t⟩ => ?_
  have k1 : ∀ i ∈ still, c1.p.ram i = c.p.ram i := t.2.1
  have sl1 := s.of (y := c1.p.ram) fun i hi => k1 i ((by decide : ∀ i ∈ ([0x0E, 0x70B, 0x747, 0x746, 0x7F8] : List UInt16), i ∈ still) i hi)
  refine (looks h1 sl1).bind fun c2 ⟨h2, s2, l⟩ => ?_
  have sl2 : Sleeps c2.p.ram := by
    have e (i : UInt16) (hi : i ∈ lookL) := l.same i hi
    refine ⟨by rw [e 0x0E (by decide)]; exact sl1.task, ?_, by rw [e 0x747 (by decide)]; exact sl1.low, by rw [e 0x747 (by decide)]; exact sl1.high,
      by rw [e 0x746 (by decide)]; exact sl1.early, by rw [e 0x7F8 (by decide)]; exact sl1.digit⟩
    rcases l.pic with p | p | ⟨_, _, p | p⟩
    · exact .inl p.2
    · exact .inr p.2.2.1
    · exact .inr p.2.2
    · exact .inl p.2.2
  refine (rests h2 sl2).mono fun c3 R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => ((R.same i hi).trans (s2 i hi)).trans (s1 i hi), ?_⟩
  obtain ⟨k3, t3⟩ := R.rel
  have k2 := l.same
  have e1 := k1 0x0E (by decide)
  refine ⟨fun i hi => ((k3 i (by simp [hi])).trans (k2 i ((by decide : ∀ i ∈ endL, i ∈ lookL) i hi))).trans (k1 i ((by decide : ∀ i ∈ endL, i ∈ still) i hi)), ?_, ?_, ?_⟩
  · rw [k2 0x0E (by decide), e1] at t3; exact t3
  · have p := l.pic
    unfold Pic at p ⊢
    rw [k3 0x70B (by simp), k3 0x70D (by simp)]
    rw [k1 0x70B (by decide), k1 0x70D (by decide), k1 0x09 (by decide)] at p
    exact p
  · have p := l.sees
    unfold Sees at p ⊢
    rw [k3 0x755 (by simp)]
    rw [k1 0x86 (by decide), k1 0x71C (by decide), k1 0x09 (by decide), k1 0x755 (by decide)] at p
    exact p

#print axioms ends
end Smb.Level.Play.Shrink
