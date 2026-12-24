import Smb.Level.Surface.BedStations

/-!
# A frame of normal control keeps an area's condition, with something given of him behind his routine

`Area.Checks` takes what is known behind his routine from the kit (`alts`), where it has to follow from his place alone. `Area.Alt k alts` has a list `alts` more, and
`Area.Alt.frame` asks for a proof that one of them holds (`Promised`).
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)

section
variable {A : Area} {s0 top : Nat}

/-- From the start of a frame to his routine: but for the frame counter all that is held is as it was. -/
def Delayed (r c : Ram) : Prop := ∀ a ∈ poised.held, a ≠ 9 → c a = r a

/-- Whatever his movement does in a frame that starts in `r`, one of `alts` holds behind it. -/
def Promised (alts : List Cells) (r : Ram) : Prop := ∀ c d, Delayed r c → Stepped c d → ∃ l ∈ alts, ∀ x ∈ l, x.2.mem (d x.1) = true

/-- The checks for a frame from normal control: `h8` and `tBack` of `Area.Checks`, with `alts` behind his routine. -/
structure Area.Alt (k : A.Kit s0 top) (alts : List Cells) : Prop where
  start : A.startOk poisedCells = true
  gate : ∃ h, A.gateOk h poisedCells = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  low : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true
  tail : k.tail (lastBack k.downs) (foes [0x70B] []) k.tailBack
  head : k.head st8 (lastBack k.downs) poised (k.runsAlt alts)

variable {k : A.Kit s0 top} {alts : List Cells} {F : Nat → X → Nat → Prop} {N n b l : Nat} {r r' : Ram}

theorem poised_still {x y : Ram} (h : poised.Still x y) : waiting.Still x y := ⟨fun a ha => h.1 a (List.mem_append_left _ ha), fun _ hc => nomatch hc⟩

theorem delayed {a b c : Ram} (h1 : poised.Still r a) (h2 : Counted a b) (h3 : poised.Still b c) : Delayed r c := fun i hi n =>
  (h3.1 i hi).trans ((h2.2 i n).trans (h1.1 i hi))

/-- Such a trip is one that `Kit.loose_head` knows. -/
theorem Kit.alt_trip {e : Bool} (t : Trip false e poised (effs2 (k.runsAlt alts)) r r') : Trip false e waiting (effs2 (k.runs k.incJ k.moveJ [])) r r' := by
  obtain ⟨a, b, h1, h2, t⟩ := t.must
  refine .inr (.inr ⟨a, b, poised_still h1, h2, ?_⟩)
  obtain ⟨c, d, h3, h4, t⟩ := t.goes
  obtain ⟨x, y, h5, h6, t⟩ := t.each
  exact .inr (.inr ⟨c, d, poised_still h3, h4, .inr (.inr ⟨x, y, poised_still h5, h6, t⟩)⟩)

theorem Kit.alt_needs (R : Runner k.lane N F) (hn : n < N) (T : Truck k.watch A.listEnd b s0 l r) (hl : l + 3 < 0xFF00) (h : Unjolted F n r) (dk : r 0x74E ≠ 0)
    (up : Promised alts r) : Needs2 poised (k.runsAlt alts) r := by
  have push1 {x : Ram} : Needs2 (moving []) [(.opt, pushJoint A k.lim k.push, pushed [])] x := .cons (fun _ => trivial) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
  have push {x : Ram} : Needs2 (moving []) [(.opt, k.sink, moving []), (.opt, pushJoint A k.lim k.push, pushed [])] x :=
    .cons (fun _ => push1) fun _ _ => ⟨k.sink_free _, fun _ _ => push1⟩
  refine Needs2.cons (fun h => nomatch h) fun a0 g1 => ⟨trivial, fun a g2 => ?_⟩
  have g2 : a = a0 := g2
  subst g2
  refine Needs2.cons (fun h => nomatch h) fun a1 g3 => ⟨trivial, fun b' h2 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun c g5 => ?_
  have h2 : Counted a1 b' := h2
  have wt : Delayed r c := delayed (g1.trans g3) h2 g5
  obtain ⟨rd, _⟩ := ready_inc ((poised_still g1).trans (poised_still g3)) h2 (poised_still g5)
  suffices W : (k.altJ alts).need c ∧ ∀ d y, (k.altJ alts).eff c d → Near [] d y → k.aim.need y from
    ⟨W.1, fun d h6 => Needs2.cons (fun _ => push) fun y h7 => ⟨W.2 d y h6 (moving_near h7), fun _ _ => push⟩⟩
  have old := Kit.needs_of (k := k) (ex := []) (j := moveJointAt A k.lim [8, 0xA] k.move) (c := c) (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
  · refine ⟨⟨trivial, fun d m e => ?_⟩, old.2⟩
    obtain ⟨l, hl, kl⟩ := old.1.2 d m e
    obtain ⟨u, hu, ku⟩ := up c d wt e
    exact ⟨u ++ l, List.mem_flatMap.2 ⟨l, hl, List.mem_map.2 ⟨u, hu, rfl⟩⟩, fun x hx => (List.mem_append.1 hx).elim (ku x) (kl x)⟩
  have gc := rd.drift.hale h.hale
  have zc : c 0x70B = 0 := (rd.keep _ (by decide)).trans h.size
  have c8 : c 0x0E = 8 := (rd.keep _ (by decide)).trans h.engine
  have Tc := T.congr rd.load
  obtain ⟨g', _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 (.inl rfl)
  refine ⟨g', ?_, T'⟩
  have S : Steer c := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have P := paced_moved c8 (by rw [rd.keep _ (by decide)]; exact dk) S (Tc.world (by omega)) h4 h5.col (h5.same _ (by simp)) (.inl rfl) (v := y 0x57) (.inl rfl)
  have ex : readX c = { readX r with v := r 0x57 } := by rw [rd.drift.speeds, rd.keep _ (by decide)]
  rw [ex, rd.drift.pace] at P
  exact R.short hn (R.move hn (h.run _ (.inl rfl)) P)

/-- **One frame from normal control keeps `A.Mem`**, if one of `alts` holds behind his routine. -/
theorem Area.Alt.frame (K : A.Alt k alts) (R : Runner k.lane N F) (hn : n < N) {c : Plan.Core} (he : Entry A.Between c)
    (h : Unjolted F n c.p.ram) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) (up : Promised alts c.p.ram) :
    Safe A.spec c ∧ ∀ m c', Tick A.spec c m c' → m = 1 ∧ A.Mem c'.p.ram := by
  have dk := k.dry _ he.ram.mem
  have kd : A.Kinds poisedCells st8 (0xAEF6, lastBack k.downs) poised (k.runsAlt alts) (foes [0x70B] []) k.tailBack :=
    ⟨K.start, K.gate, K.head, K.tail, by decide, K.ext, K.low⟩
  obtain ⟨h1, h2⟩ := kd.route he (fun d hd => by
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, h.engine, h.timer, h.size]) (Kit.alt_needs R hn T hl h dk up)
    fun s _ _ t => Kit.need_back hb (Kit.loose_head R hn (Kit.alt_trip t) T hl h dk).1
  exact ⟨h1, fun m c' t => ⟨(h2 m c' t).1, (h2 m c' t).2.ram.1.mem⟩⟩
end

#print axioms Area.Alt.frame
end Smb.Level.Play
