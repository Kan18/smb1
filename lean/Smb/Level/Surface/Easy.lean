import Smb.Level.Surface.BedCellsKits
import Smb.Level.Surface.BedStations
import Smb.Level.Surface.BedHeights
import Smb.Level.Surface.BedPoise
import Smb.Level.Surface.Last
import Smb.Level.Play.DueFrame

/-!
# A frame from normal control of which only the map and the loader are wanted

`Area.Easy A` is what an area supplies, `Easy.Checks` the two checks of a frame, `Easy.frame` the frame: it keeps `A.Mem` and `Truck` (the loader's distance from the screen), however it
ends; with `Keel 0` before it there is `Keel 0` behind it. Of him nothing is said behind his routine but one of `spots`; so the area may let him touch the pole. Nothing here is of 1-1 but the box at the enemies.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Stride
open Smb.Bound.SpeedLink (HC hc)

structure Easy (A : Area) where
  lim : A.limitsOk = true
  tock : A.puts tockCells = true
  move : A.stretchAt frameHints [8, 0xA] [] = true
  need : Ram → Prop
  fits : ∀ r, need r → ∃ cs, A.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true
  loads : A.Loads
  keeps : A.loadKeeps [] = true
  /-- What is known of him behind his routine: one of them. -/
  spots : List Cells

namespace Easy
variable {A : Area}

/-- Only the loader's cells and the screen. -/
def loose : Follow := { held := loading.held }
/-- At the enemies. With `$773` = 0 a visit to the loader in which nothing happens has a reason (`Undue`). -/
def middle : List Box := [clean (midBox [] [])]
def loadJ (K : Easy A) : Joint A := loadJoint0 A K.lim K.need (fun r _ => K.fits r) K.loads [] K.keeps
def moveJ (K : Easy A) : Joint A := altJoint (moveJointAt A K.lim [8, 0xA] K.move) K.spots
def head (K : Easy A) : List (Station A) := [(.must, pauseJoint A K.lim, poised), (.gate, incJoint A K.lim K.tock, poised), (.each, K.moveJ, loose)]
def rest (K : Easy A) : List (Station A) := [(.must, K.loadJ, loose)]

structure Checks (K : Easy A) : Prop where
  start : A.startOk poisedCells = true
  gate : ∃ h, A.gateOk h poisedCells = true
  head : ∃ h, A.tripOk h (some (0xAEF6, middle)) none poised (cuts2 K.head) [gateBox st8] [] = true
  tail : ∃ h, A.tripOk h none none loose (cuts2 K.rest) middle [] = true
  size : A.ext.size = 1
  low : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true

variable {K : Easy A} {b s l : Nat} {c : Plan.Core}

theorem Checks.kinds (C : K.Checks) : A.Kinds poisedCells st8 (0xAEF6, middle) poised K.head loose K.rest where
  start := C.start
  gate := C.gate
  head := C.head
  tail := C.tail
  within := by decide
  ext := Bed.Loads.spec K.loads C.size
  low := C.low

/-- At the start of his routine he is as at the start of the frame. -/
theorem steer {r x : Ram} (hale : Hale r) (size : r 0x70B = 0) (dl : Delayed r x) : Steer x := by
  have k (a : UInt16) (ha : a ∈ [0x57, 0x70B]) : x a = r a := dl a (by revert a; decide) (by revert a; decide)
  have dr : Drift r x := .of_same fun a ha => dl a (by revert a; decide) (by revert a; decide)
  have g := (dr.hale hale).firm
  exact ⟨(k _ (by decide)).trans size, g.edge, g.shown, g.speed, g.falls⟩

/-- What the loader did, as `Truck` has it. -/
theorem loaded_of {x y : Ram} (h : Undue x y ∨ Tasked A.listEnd A.lastCol x y) : Loaded A.listEnd A.lastCol x y := h.imp (·.1) id

/-- **The loader in time over its turn.** -/
theorem keel_turn {x y : Ram} (h : Undue x y ∨ Tasked A.listEnd A.lastCol x y) (g : Keel 3 x) (n : x 0x72C ≠ A.listEnd) (fin : A.listEnd = 0xFF)
    (o : y 0x72C = 0x62 → 202 ≤ column y) : Keel 0 y := by
  rcases h with h | ⟨a, b, t, p⟩
  · exact g.undue h
  · obtain ⟨t1, t2, t3, _⟩ := t n
    exact g.served ⟨a, b, fun _ => ⟨t1, t2, t3, fun _ => Nat.zero_le _⟩, o, by rw [← fin]; exact n, p⟩

/-- His routine scrolls. -/
theorem keel_move {x y : Ram} (g : Keel 0 x) (S : Steer x) (h : Play.Stepped x y) (hl : Scroll.screen x + 3 < 65536) : Keel 3 y := by
  obtain ⟨u, hu, h73, hsc⟩ := move_both h.dry.spring S.speed S.edge
  have ag := h.agree (steady h.dry S)
  have e : Scroll.screen y = Scroll.screen (moveRam x) := by unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
  exact Keel.scroll g hu hl ((ag 0x73D (by decide)).trans h73) (e.trans hsc) fun i hi => h.same i (by revert i; decide) (by revert i; decide)

/-- **The frame.** `sp`: one of the kit's `spots` holds behind his routine; `stage`: the loader is where its proof covers it. -/
theorem Checks.frame (C : K.Checks) (he : Entry A.Between c) (hale : Hale c.p.ram) (e8 : c.p.ram 0x0E = 8) (free : c.p.ram 0x747 = 0) (size : c.p.ram 0x70B = 0)
    (T : Truck True A.listEnd b s l c.p.ram) (hl : l + 3 < 65536) (room : b + 3 < 16 * A.lastCol)
    (stage : ∀ x, Truck True A.listEnd (b + 3) s (l + 3) x → K.need x) (sp : Promised K.spots c.p.ram) :
    ∀ m c', Tick A.spec c m c' → m = 1 ∧ A.Mem c'.p.ram ∧ Truck True A.listEnd (b + 3) s (l + 3) c'.p.ram ∧
      (A.listEnd = 0xFF → (c'.p.ram 0x72C = 0x62 → 202 ≤ column c'.p.ram) → Keel 0 c.p.ram → Keel 0 c'.p.ram) := by
  have still {x y : Ram} (s : loose.Still x y) : ∀ a ∈ loading.held, y a = x a := s.1
  have mid {s' : Ram} (t : Trip false true poised (effs2 K.head) c.p.ram s') : Truck True A.listEnd (b + 3) s (l + 3) s' ∧ (Keel 0 c.p.ram → Keel 3 s') := by
    obtain ⟨a, b, h1, h2, t⟩ := t.must
    have h2 : b = a := h2
    subst h2
    obtain ⟨a', b', h3, h4, t⟩ := t.goes
    obtain ⟨x, y, h5, h6, t⟩ := t.each
    have dl : Delayed c.p.ram x := delayed (h1.trans h3) h4 h5
    have ld : ∀ a ∈ loading.held, x a = c.p.ram a := fun a ha => dl a (by revert a; decide) (by revert a; decide)
    have T1 := T.congr (r' := x) ld
    exact ⟨(T1.stepped (steer hale size dl) h6 hl).congr (still t.2),
      fun g => (keel_move (g.congr ld) (steer hale size dl) h6 (by have := T1.high; omega)).congr (still t.2)⟩
  have x := C.kinds.route he (fun d hd => by
      simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e8, free, size])
    (Needs2.cons (fun h => nomatch h) fun a h1 => ⟨trivial, fun b h2 => by
      have h2 : b = a := h2
      subst h2
      refine Needs2.cons (fun h => nomatch h) fun a' h3 => ⟨trivial, fun b' h4 => ?_⟩
      exact Needs2.cons (fun h => nomatch h) fun x h5 => ⟨⟨trivial, fun y _ h6 => sp x y (delayed (h1.trans h3) h4 h5) h6⟩, fun _ _ => trivial⟩⟩)
    (fun s _ _ t => Needs2.cons (fun h => nomatch h) fun a h1 => ⟨stage _ ((mid t).1.congr (still h1)), fun _ _ => trivial⟩)
  refine fun m' c' t => ⟨(x.2 m' c' t).1, ?_⟩
  obtain ⟨_, e⟩ := x.2 m' c' t
  refine ⟨e.ram.1.mem, ?_⟩
  rcases e.ram.2 with t | ⟨s, _, t1, t2⟩
  · have st := halted (es := effs2 (K.head.drop 2)) t (by simp [Easy.head, effs2])
    have ld : ∀ a ∈ loading.held, c'.p.ram a = c.p.ram a := fun a ha => st.1 a (by revert a; decide)
    exact ⟨(T.mono (by omega) (Nat.le_refl _) (by omega)).congr ld, fun _ _ g => g.congr ld⟩
  · obtain ⟨a, b, h1, h2, t⟩ := t2.must
    have h2 : Undue a b ∨ Tasked A.listEnd A.lastCol a b := h2.1
    have Ta := (mid t1).1.congr (still h1)
    have back : ∀ i ∈ loading.held, c'.p.ram i = b i := still t.2
    refine ⟨(Ta.loaded (fun _ => room) (loaded_of h2)).congr back, fun fin o g => ?_⟩
    refine (keel_turn h2 (((mid t1).2 g).congr (still h1)) (Ta.load trivial).1 fin fun z => ?_).congr back
    have := o (by rw [back _ (by decide)]; exact z)
    unfold column at this ⊢
    rw [← back 0x725 (by decide), ← back 0x726 (by decide)]; exact this

#print axioms Checks.frame
end Easy
end Smb.Level.Surface
