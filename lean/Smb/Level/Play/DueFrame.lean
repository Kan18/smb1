import Smb.Level.Play.DueJoint
import Smb.Level.Play.CalmFrame

/-!
# From normal control a frame keeps the loader in time

`Area.Due.frame`: with `Keel 0` before the frame there is `Keel 0` behind it, however it ends, paused or not. It takes two checks of its own: `h8` and `tBack` with
`$773` = 0 at `$AEF6` and at the loader's cut (`lastBack0`, `loadCut0`). `Dock` is the loader's cut with what it does (`Served`).
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)

section
variable {A : Area} {s0 top : Nat}

/-- The loader's cut, at which it is known to do its work. -/
structure Dock (A : Area) where
  load : Joint A
  cut : load.cut = loadCut0 A.G A.ext[0]!
  eff : ∀ x y, load.eff x y → Undue x y ∨ Served x y

def Area.Kit.tailBack0 (k : A.Kit s0 top) (D : Dock A) : List (Station A) :=
  [(.opt, hitJoint A k.lim [9, 0xA, 0xB, 0xC] k.hitL, foes [0x70B] small), (.opt, hitJoint A k.lim [0xB] k.hitB, foes [0x70B] small),
    (.must, D.load, foes [0x70B] small)]

theorem cuts_back0 (k : A.Kit s0 top) (D : Dock A) : cuts2 (k.tailBack0 D) = k.cutsBack0 := by
  simp only [cuts2, Area.Kit.tailBack0, Area.Kit.cutsBack0, List.map_cons, List.map_nil, D.cut]

/-- The checks. -/
structure Area.Due (k : A.Kit s0 top) : Prop where
  start : A.startOk allCells = true
  gate : ∃ h, A.gateOk h allCells = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  low : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true
  tail : ∃ h, A.tripOk h none none (foes [0x70B] []) k.cutsBack0 (lastBack0 k.downs) [] = true
  head : ∃ h, A.tripOk h (some (0xAEF6, lastBack0 k.downs)) none waiting (cuts2 (k.runs k.incJ k.moveJ [])) [gateBox st8] [] = true

variable {k : A.Kit s0 top} {D : Dock A} {F : Nat → X → Nat → Prop} {N n b l : Nat} {r r' : Ram}

/-- His routine scrolls, and nothing else in the head touches the loader's cells. -/
theorem Keel.head (g : Keel 0 r) (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [])) r r') (hl : Scroll.screen r + 3 < 65536) (h : Unjolted F n r) : Keel 3 r' := by
  obtain ⟨a, b', c, d, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := runs_head (by simp) t
  obtain ⟨rd, _⟩ := ready_inc h1 h2 h3
  have gc := rd.drift.hale h.hale
  have zc : c 0x70B = 0 := (rd.keep _ (by decide)).trans h.size
  have S : Steer c := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have h4 : Stepped c d := h4
  obtain ⟨_, ld, _, _⟩ := runs_end (by simp) h5 h6 h7
  obtain ⟨u, hu, h73, hsc⟩ := move_both h4.dry.spring S.speed S.edge
  have ag := h4.agree (steady h4.dry S)
  have e : Scroll.screen d = Scroll.screen (moveRam c) := by unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
  refine Keel.congr (Keel.scroll (r := c) (g.congr rd.load) hu (by rw [screen_congr rd.load]; exact hl) ((ag 0x73D (by decide)).trans h73) (e.trans hsc) fun i hi => ?_) ld
  exact h4.same i (by revert i; decide) (by revert i; decide)

/-- What is known at the loader's cut. -/
def Moored (k : A.Kit s0 top) (x : Ram) : Prop := Keel 3 x ∧ (k.watch → Behind A.listEnd top x) ∧ Scroll.screen x < k.lane

theorem Moored.congr (h : Moored k r) (e : ∀ a ∈ loading.held, r' a = r a) : Moored k r' :=
  ⟨h.1.congr e, fun i => (h.2.1 i).congr e, by rw [screen_congr e]; exact h.2.2⟩

theorem Moored.needs (h : Moored k r) (need : ∀ x, Moored k x → D.load.need x) : Needs2 (foes [0x70B] []) (k.tailBack0 D) r := by
  have one {lo : Cells} {x : Ram} (h : Moored k x) : Needs2 (foes [0x70B] lo) [(.must, D.load, foes [0x70B] small)] x :=
    .cons (fun e => nomatch e) fun a ha => ⟨need a (h.congr (foes_load ha)), fun _ _ => trivial⟩
  have two {lo : Cells} {x : Ram} (h : Moored k x) : Needs2 (foes [0x70B] lo) [(.opt, hitJoint A k.lim [0xB] k.hitB, foes [0x70B] small), (.must, D.load, foes [0x70B] small)] x :=
    .cons (fun _ => one h) fun a ha => ⟨trivial, fun y s => one ((h.congr (foes_load ha)).congr (struck s).2.1)⟩
  exact .cons (fun _ => two h) fun a ha => ⟨trivial, fun y s => two ((h.congr (foes_load ha)).congr (struck s).2.1)⟩

theorem Keel.tail (g : Keel 3 r) (t : Trip true true (foes [0x70B] []) (effs2 (k.tailBack0 D)) r r') : Keel 0 r' := by
  have one {lo : Cells} {x : Ram} (g : Keel 3 x) (t : Trip true true (foes [0x70B] lo) [(.must, D.load.eff, foes [0x70B] small)] x r') : Keel 0 r' := by
    obtain ⟨a, y, h1, h2, h3⟩ := t.must
    have g := g.congr (foes_load h1)
    exact ((D.eff _ _ h2).elim g.undue g.served).congr (foes_load h3.2)
  have two {lo : Cells} {x : Ram} (g : Keel 3 x) (t : Trip true true (foes [0x70B] lo) [(.opt, Struck [0xB], foes [0x70B] small), (.must, D.load.eff, foes [0x70B] small)] x r') : Keel 0 r' := by
    rcases Trip.opt t with t | ⟨a, y, h1, h2, t⟩
    · exact one g t
    · exact one ((g.congr (foes_load h1)).congr (struck h2).2.1) t
  rcases Trip.opt t with t | ⟨a, y, h1, h2, t⟩
  · exact two g t
  · exact two ((g.congr (foes_load h1)).congr (struck h2).2.1) t

/-- The screen's left edge is left of him. -/
theorem screen_behind {p : Nat} (h : pace r < p * 256) : Scroll.screen r < p := by
  have := left_le (hc r)
  rw [← screen_left] at this
  unfold pace at h; omega

/-- **One frame from normal control keeps the loader in time.** -/
theorem Area.Due.frame (K : A.Due k) (R : Runner k.lane N F) (hn : n < N) {c : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00)
    (g : Keel 0 c.p.ram) (need : ∀ x, Moored k x → D.load.need x) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ A.Mem c'.p.ram ∧ Keel 0 c'.p.ram := by
  have dk := k.dry _ he.ram.mem
  obtain ⟨t1, t2⟩ := K.tail
  have kd : A.Kinds allCells st8 (0xAEF6, lastBack0 k.downs) waiting (k.runs k.incJ k.moveJ []) (foes [0x70B] []) (k.tailBack0 D) :=
    ⟨K.start, K.gate, K.head, ⟨t1, by rw [cuts_back0]; exact t2⟩, by decide, K.ext, K.low⟩
  have high := T.high
  have H (s : Ram) (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [])) c.p.ram s) : Moored k s := by
    obtain ⟨T', _, _, _, run⟩ := Kit.loose_head R hn t T hl h dk
    exact ⟨g.head t (by omega) h, fun i => (T'.load i).mono (hb i), screen_behind (R.short hn (run _ (.inl rfl)))⟩
  obtain ⟨h1, h2⟩ := kd.route he (fun d hd => by
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, h.engine, h.timer, h.size]) (Kit.loose_needs R hn T hl h dk) fun s _ _ t => (H s t).needs need
  refine ⟨h1, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := h2 m c' t
  refine ⟨m1, e.ram.1.mem, ?_⟩
  rcases e.ram.2 with t | ⟨s, _, t1, t2⟩
  · exact g.congr (waiting_quiet (gate_end t (by simp))).load
  · exact Keel.tail (H s t1).1 t2
end

#print axioms Area.Due.frame
end Smb.Level.Play
