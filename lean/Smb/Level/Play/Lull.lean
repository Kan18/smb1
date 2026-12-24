import Smb.Level.Play.Frame

/-!
# A frame in which he is frozen, of which only the map, the loader and his place are wanted

`Lull A` is what an area supplies, `Lull.Checks` the checks of a frame, `Lull.Checks.frame` the frame: he grows, is hurt or takes a flower, his routine leaves at once (or gives
control back in this frame), and the enemies and the loader have their turn. Nothing is asked of `$70B` (whether his size is changing), so one tail serves all of them, and six heads.
Nothing here is of 1-1.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

structure Lull (A : Area) where
  lim : A.limitsOk = true
  tock : A.puts tockCells = true
  hitB : A.puts (hitCells [0xB]) = true
  hitL : A.puts (hitCells [9, 0xA, 0xB, 0xC]) = true
  need : Ram → Prop
  fits : ∀ r, need r → ∃ cs, A.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true
  loads : A.Loads
  keeps : A.loadKeeps loadAll = true

/-- `$0E` is `e` and `$747` is `u` to `v`. -/
def stLull (d : UInt8 × UInt8 × UInt8) : Cells := [(0x0E, .set [d.1]), (0x747, bytes (within d.2.1 d.2.2))]
/-- **When his routine does not move him**: it leaves at once, or gives control back. For `$A` his own routine runs in between, from `$F0` down to `$CA`. -/
def lulls : List (UInt8 × UInt8 × UInt8) := [(9, 0xC6, 0xFF), (0xA, 0xF1, 0xFF), (0xC, 0xC2, 0xFF), (9, 0xC5, 0xC5), (0xA, 0xC9, 0xC9), (0xC, 0xC1, 0xC1)]
/-- He does not move, and perhaps gets control back. -/
def lulling : Follow := { held := loading.held ++ his ++ [0x57, 0x9F, 0x433, 0x1D] }
/-- At the enemies. -/
def lastLull : List Box := ([9, 0xA, 0xC].map fun e => tailBox [] e [] [(0x747, bytes (within 0xC1 0xFE))]) ++
  [tailBox [] 8 [] [(0x747, .set [0])]]

namespace Lull
variable {A : Area}

def loadJ (K : Lull A) : Joint A := loadJointIn A K.lim K.need K.fits K.loads loadAll K.keeps
def head (K : Lull A) : List (Station A) := [(.must, pauseJoint A K.lim, waiting), (.gate, tickJoint A K.lim K.tock, lulling)]
def tail (K : Lull A) : List (Station A) :=
  [(.opt, hitJoint A K.lim [9, 0xA, 0xB, 0xC] K.hitL, foes [] small), (.opt, hitJoint A K.lim [0xB] K.hitB, foes [] small), (.must, K.loadJ, foes [] small)]

structure Checks (K : Lull A) : Prop where
  start : A.startOk allCells = true
  gate : ∃ h, A.gateOk h allCells = true
  heads : ∀ d ∈ lulls, ∃ h, A.tripOk h (some (0xAEF6, lastLull)) none waiting (cuts2 K.head) [gateBox (stLull d)] [] = true
  tail : ∃ h, A.tripOk h none none (foes [] []) (cuts2 K.tail) lastLull [] = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  low : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true

variable {K : Lull A} {b s l : Nat} {r r' : Ram} {c : Plan.Core}

/-- What such a frame does. -/
structure Lulled (A : Area) (r r' : Ram) : Prop where
  him : r' 0x0E = 0xB ∧ r' 0x756 = 0 ∨ Drift r r' ∧ r' 0x0E ∈ ([8, 9, 0xA, 0xC] : List UInt8)
  load : ∃ x y, (∀ a ∈ loading.held, x a = r a) ∧ Loaded A.listEnd A.lastCol x y ∧ ∀ a ∈ loading.held, r' a = y a

/-- He is in one of them. -/
def Lying (r : Ram) : Prop := ∃ d ∈ lulls, r 0x0E = d.1 ∧ within d.2.1 d.2.2 (r 0x747) = true

theorem Lying.does (h : Lying r) : r 0x0E ∈ ([8, 9, 0xA, 0xC] : List UInt8) := by
  obtain ⟨d, hd, e, _⟩ := h
  rw [e]; exact (by decide : ∀ d ∈ lulls, d.1 ∈ ([8, 9, 0xA, 0xC] : List UInt8)) d hd

theorem knows_lull {s' : Ram} (h : Knows lastLull s') : s' 0x0E ∈ ([8, 9, 0xA, 0xC] : List UInt8) := by
  obtain ⟨y, hy, k⟩ := h
  rcases List.mem_append.1 hy with hy | hy
  · have := (knows_tail (es := [9, 0xA, 0xC]) ⟨y, hy, k⟩).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    exact .inr this
  · have := (knows_tail (es := [8]) ⟨y, hy, k⟩).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    exact .inl this

theorem lulling_drift (h : lulling.Still r r') : Drift r r' :=
  drift_of (by decide) (.inl (by decide)) (fun c hc => .inl (by revert c; simp [airs, lulling])) h

theorem lulling_loads : ∀ a ∈ loading.held, a ∈ lulling.held := by decide

/-- Up to the enemies. -/
theorem to_enemies (t : Trip false true waiting (effs2 K.head) r r') : Drift r r' ∧ ∀ a ∈ loading.held, r' a = r a := by
  obtain ⟨a, b, h1, h2, t⟩ := Trip.must t
  have h2 : b = a := h2
  subst h2
  obtain ⟨c, d, h3, h4, t⟩ := t.goes
  have q := waiting_quiet (h1.trans h3)
  obtain ⟨d1, l1, _⟩ := tocked_quiet h4
  exact ⟨(q.drift.trans d1).trans (lulling_drift t.2), fun a ha => (t.2.1 a (lulling_loads a ha)).trans ((l1 a ha).trans (q.load a ha))⟩

/-- The loader and the way to the end. -/
theorem to_end {lo : Cells} (t : Trip true true (foes [] lo) (effs2 [(.must, K.loadJ, foes [] small)]) r r') (h : (r 0x0E = 0xB → (0x756, VS.set [0]) ∈ lo ∧ r 0x756 = 0)) :
    (r' 0x0E = 0xB ∧ r' 0x756 = 0 ∨ Drift r r' ∧ r' 0x0E = r 0x0E) ∧ ∃ x y, (∀ a ∈ loading.held, x a = r a) ∧ Loaded A.listEnd A.lastCol x y ∧ ∀ a ∈ loading.held, r' a = y a := by
  obtain ⟨x, y, h1, h2, h4⟩ := Trip.must t
  have h2 : LoadEff A x y := h2
  have q1 := foes_quiet h1
  have q2 := foes_quiet h4.2
  have dr : Drift x y := .of_same fun a ha => h2.2 a (by revert a; decide)
  have e : r' 0x0E = r 0x0E := (q2.keep _ (by decide)).trans ((h2.2 _ (by decide)).trans (q1.keep _ (by decide)))
  refine ⟨?_, x, y, q1.load, h2.1, q2.load⟩
  by_cases eB : r 0x0E = 0xB
  · obtain ⟨hl, z⟩ := h eB
    exact .inl ⟨e.trans eB, (load_small hl mem_small t).elim (·.trans z) id⟩
  · exact .inr ⟨(q1.drift.trans dr).trans q2.drift, e⟩

theorem from_enemies (t : Trip true true (foes [] []) (effs2 K.tail) r r') (h : r 0x0E ∈ ([8, 9, 0xA, 0xC] : List UInt8)) : Lulled A r r' := by
  have nB {v : UInt8} (h : v ∈ ([8, 9, 0xA, 0xC] : List UInt8)) : v ≠ 0xB := by rintro rfl; revert h; decide
  -- behind a hit, or none
  have go {u : Ram} {lo : Cells} (t : Trip true true (foes [] lo) (effs2 [(.opt, hitJoint A K.lim [0xB] K.hitB, foes [] small), (.must, K.loadJ, foes [] small)]) u r')
      (hu : u 0x0E = 0xB ∧ (0x756, VS.set [0]) ∈ lo ∧ u 0x756 = 0 ∨ u 0x0E ∈ ([8, 9, 0xA, 0xC] : List UInt8)) : Lulled A u r' := by
    rcases Trip.opt t with t | ⟨x, y, h1, h2, t⟩
    · obtain ⟨a, l⟩ := to_end (K := K) t fun e => hu.elim (fun h => h.2) fun h => absurd e (nB h)
      exact ⟨a.elim .inl fun ⟨d, e⟩ => hu.elim (fun h => .inl ⟨e.trans h.1, by
        obtain ⟨x, y, s1, h2, s2⟩ := Trip.must t
        exact (load_small h.2.1 mem_small t).elim (·.trans h.2.2) id⟩) fun h => .inr ⟨d, e ▸ h⟩, l⟩
    · have q1 := foes_quiet h1
      have h2 : Struck [0xB] x y := h2
      obtain ⟨_, l2, e2, _⟩ := struck h2
      have eB : y 0x0E = 0xB := by simpa using e2
      obtain ⟨a, x', y', l, m, n⟩ := to_end (K := K) t fun _ => ⟨mem_small, h2.2.2.2.2.2 eB⟩
      refine ⟨.inl ?_, x', y', fun a ha => (l a ha).trans ((l2 a ha).trans (q1.load a ha)), m, n⟩
      exact a.elim id fun ⟨_, e⟩ => ⟨e.trans eB, by
        exact (load_small mem_small mem_small t).elim (·.trans (h2.2.2.2.2.2 eB)) id⟩
  rcases Trip.opt t with t | ⟨x, y, h1, h2, t⟩
  · exact go t (.inr h)
  · have q1 := foes_quiet h1
    have h2 : Struck [9, 0xA, 0xB, 0xC] x y := h2
    obtain ⟨d2, l2, e2, _⟩ := struck h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e2
    have w : Lulled A y r' := go t (by
      rcases e2 with e | e | e | e
      · exact .inr (by rw [e]; decide)
      · exact .inr (by rw [e]; decide)
      · exact .inl ⟨e, mem_small, h2.2.2.2.2.2 e⟩
      · exact .inr (by rw [e]; decide))
    obtain ⟨a, x', y', l, m, n⟩ := w
    exact ⟨a.imp id fun ⟨d, e⟩ => ⟨(q1.drift.trans d2).trans d, e⟩, x', y', fun a ha => (l a ha).trans ((l2 a ha).trans (q1.load a ha)), m, n⟩

/-- **The frame.** `stage`: the loader is where its proof covers it. -/
theorem Checks.frame (C : K.Checks) (he : Entry A.Between c) (h : Lying c.p.ram)
    (T : Truck True A.listEnd b s l c.p.ram) (room : b < 16 * A.lastCol) (stage : ∀ x, Behind A.listEnd b x → K.need x) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ Entry (fun r => A.Between r ∧ Lulled A c.p.ram r) c' := by
  have he9 := h.does
  obtain ⟨d, hd, e0, e7⟩ := h
  have kd : A.Kinds allCells (stLull d) (0xAEF6, lastLull) waiting K.head (foes [] []) K.tail :=
    ⟨C.start, C.gate, C.heads d hd, C.tail, (by simp only [stLull, List.map]; decide), C.ext, C.low⟩
  have T0 {x : Ram} (e : ∀ a ∈ loading.held, x a = c.p.ram a) : Truck True A.listEnd b s l x := T.congr e
  have x := kd.route he (fun d' hd' => by
      simp only [stLull, List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl
      · simp [VS.mem, e0]
      · exact mem_bytes.2 e7)
    (Needs2.trivial (fun j hj x => by
      simp only [Lull.head, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact trivial) _)
    fun s' _ _ t => tail_needs (top := b) (fun _ => Nat.le_refl _) (fun _ => room) (fun m' hm => by
        simp only [Lull.tail, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
        rcases hm with rfl | rfl <;> exact foes_holds _) (fun j hj => by
        simp only [Lull.tail, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl
        · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
        · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
        · exact ⟨fun _ _ h => h.1, fun x h => stage x (h trivial)⟩) (T0 (to_enemies t).2)
  refine ⟨x.1, fun m c' t => ⟨(x.2 m c' t).1, ?_⟩⟩
  have e := (x.2 m c' t).2
  refine { e with ram := ⟨e.ram.1, ?_⟩ }
  rcases e.ram.2 with t | ⟨s', kn, t1, t2⟩
  · have st := gate_end t (fun s hs => absurd hs List.not_mem_nil)
    have q := waiting_quiet st
    refine ⟨.inr ⟨q.drift, ?_⟩, c'.p.ram, c'.p.ram, q.load, .inl fun _ _ => rfl, fun _ _ => rfl⟩
    rw [q.keep 0x0E (by decide)]
    exact he9
  · obtain ⟨d, ld⟩ := to_enemies t1
    obtain ⟨a, x, y, l1, l2, l3⟩ := from_enemies t2 (knows_lull kn)
    exact ⟨a.imp id fun ⟨d', e⟩ => ⟨d.trans d', e⟩, x, y, fun a ha => (l1 a ha).trans (ld a ha), l2, l3⟩

#print axioms Checks.frame
end Lull
end Smb.Level.Play
