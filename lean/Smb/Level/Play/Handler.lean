import Smb.Level.Play.Start

/-!
# A whole run of the interrupt handler during play

`Area.handler`: from an entry of the handler in which RAM fits the area's condition, every clean run is fault-free, costs
one frame, stays in 1-1, and returns into an entry of the same kind, or into one after a death or a change of area. The
one exception is a run that gets to `$B2FD`, the instruction that leaves the level; when that can happen is what the
timing proof is about.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- RAM between two handler runs during play. -/
structure Area.Between (A : Area) (r : Ram) : Prop where
  mem : A.Mem r
  two : r 0x340 = 0 ∨ r 0x773 = 6
  decimal : r 0x1FD &&& 8 = 0

/-- RAM between two handler runs after a death or a change of area. No state of play is one: `Area.Off.not_play`. -/
structure Area.Off (A : Area) (r : Ram) : Prop where
  late : A.Late r
  decimal : r 0x1FD &&& 8 = 0

/-- The two classes do not meet, so a leg that ends in `Off` lasts until play really ends. -/
theorem Area.Off.not_play {A : Area} {r : Ram} (o : A.Off r) (b : A.Between r) : False := by
  have := b.mem.base.2.1
  rw [o.late.task] at this; cases this

/-- Some clean run of this handler call gets to an instruction that leaves the level. -/
def Area.Exits (A : Area) (c : Plan.Core) : Prop :=
  ∃ (δ : Type) (_ : Device δ) (t : Mach δ) (m : Nat), t.core = c ∧ A.spec.Clean t m ∧ pcAt t m ∈ A.leaves

/-- An area with no such instruction is not left. -/
theorem Area.no_exit {A : Area} (h : A.leaves = []) (c : Plan.Core) : ¬ A.Exits c := by
  rintro ⟨_, _, _, _, _, _, hm⟩
  rw [h] at hm; exact absurd hm List.not_mem_nil

theorem saved_flags (v : UInt8) (h1 : v &&& 0x34 = 0x24) (h2 : v &&& 8 = 0) : v &&& 0x3C = 0x24 := by bv_decide

/-- The five instructions before `$808F` keep the flags. -/
theorem prologue_flags {δ : Type} [Device δ] (t : Mach δ) (hc : Code romB t.p) (pre : EntryPrologue.Prefix (fun _ => True) t.p.ram t)
    (hq : Flags.Q t) : Flags.Q (Mach.run 5 t) := by
  have go : ∀ j, j ≤ 5 → Code romB (Mach.run j t).p ∧ Flags.Q (Mach.run j t) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hc, hq⟩
    | succ j ih =>
      intro hj
      obtain ⟨code, q⟩ := ih (by omega)
      have pc : (Mach.run j t).p.regs.pc = proPC j := pre.pc j (by omega)
      rw [Slice.run_succ]
      refine Flags.step code (pre.bad j (by omega)) ?_ ?_ q <;> rw [pc]
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> native_decide
  exact (go 5 (Nat.le_refl _)).2

theorem Area.ctrl_low (A : Area) {hints : String} {st : Cells} {m : Follow} {js : List (Cut × Follow)}
    (hp : A.frameOk hints st m js = true) {r : Ram} (m : A.Mem r) : r 0x778 < 0x80 := by
  simp only [Area.frameOk, Bool.and_eq_true] at hp
  have := VS.sub_sound hp.1.2 (m.glob 0x778)
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
  obtain ⟨i, hi, e⟩ := this
  rw [← e, UInt8.lt_iff_toNat_lt]
  simp; omega

/-- **A handler run during play.** -/
theorem Area.handler {A : Area} {hints : String} {st : Cells} {m : Follow} {js : List (Joint A × Follow)}
    (hs : A.startOk (watched st m) = true) (hp : A.frameOk hints st m (cutsOf js) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) {c : Plan.Core}
    (he : Entry A.Between c) (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (stay : ¬ A.Exits c)
    (need : Needs m js c.p.ram) :
    Safe A.spec c ∧ ∀ n c', Tick A.spec c n c' →
      n = 1 ∧ Entry (fun r => (A.Between r ∧ Trail m (effsOf js) c.p.ram r) ∨ A.Off r) c' := by
  have b : A.Base c.p.ram := he.ram.mem.base
  have quiet : A.spec.out c.p.ram = false := he.ram.mem.quiet (Area.startOk_limits hs)
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).p.ram = t.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := Area.body (st := st) (m := m) (js := js) hs hp ext (c := (Mach.run 5 t).core) head.here q5
    (by rw [show (Mach.run 5 t).core.p.ram = t.p.ram from ram5]; exact he.ram.two)
    (by rw [show (Mach.run 5 t).core.p.ram = t.p.ram from ram5]; exact hst)
    (by rw [show (Mach.run 5 t).core.p.ram = t.p.ram from ram5]; exact he.ram.mem)
    (by rw [show (Mach.run 5 t).core.p.ram = t.p.ram from ram5]; exact need)
  intro k hcl
  have result {m : Nat} (hm : m ≤ k) {J : Ram → Prop} {c' : Plan.Core} (e : c' = (Mach.run m (Mach.run 5 t)).core)
      (hat : At 0x8178 0xFB c') (hJ : J c'.p.ram) (hc : c'.p.ram 0x778 < 0x80)
      (same : ∀ a ∈ saved, c'.p.ram a = (Mach.run 5 t).p.ram a) : Tail J c' := by
    have s (a : UInt16) (ha : a ∈ saved) : c'.p.ram a = t.p.ram a := by rw [same a ha, ram5]
    refine ⟨hat, hJ, ⟨?_, ?_, ?_⟩, hc⟩
    · rw [s _ (by decide)]; exact he.frame.saved.1
    · rw [s _ (by decide)]; exact he.frame.saved.2.1
    · rw [s _ (by decide)]; exact he.frame.saved.2.2
  have dec {c' : Plan.Core} (same : ∀ a ∈ saved, c'.p.ram a = (Mach.run 5 t).p.ram a) : c'.p.ram 0x1FD &&& 8 = 0 := by
    rw [same _ (by decide), ram5]; exact he.ram.decimal
  rcases body δ (Mach.run 5 t) rfl k hcl with stop | ⟨m, hm, s, d⟩
  · exact Or.inl stop
  · refine Or.inr ⟨m, hm, s, ?_⟩
    cases d with
    | play here flags mem two same mv =>
      exact result hm rfl here (Or.inl ⟨⟨mem, two, dec same⟩, mv.after (.of_same fun a _ => congrFun ram5 a)⟩) (A.ctrl_low hp mem) same
    | late here flags l same => exact result hm rfl here (Or.inr ⟨l, dec same⟩) l.ctrl same
    | leaves pc =>
      refine absurd ⟨δ, inferInstance, t, 5 + m, rfl, fun j hj => ?_, ?_⟩ stay
      · rcases Nat.lt_or_ge j 5 with h | h
        · rw [pre.ram j (by omega), ← ram5]; exact hcl 0 (Nat.zero_le _)
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [mach_run_add]; exact hcl i (by omega)
      · rw [pcAt_add]; exact pc

#print axioms Area.handler

/-- **Play in an area as a leg of the level.** It lasts until a death or a change of area, or until a state of play in `E`.
What is left to a timing proof is an invariant `I`, with whatever it needs about positions and the clock, that rules out
leaving the level before `T`. It may use that the state always fits the area's condition, and owes nothing about faults,
hardware, buffers or hidden state. -/
theorem Area.leg_to {A : Area} {hints : String} {st : Cells} {m : Follow} {js : List (Joint A × Follow)}
    (hs : A.startOk (watched st m) = true) (hp : A.frameOk hints st m (cutsOf js) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) {T : Nat} (I E : Cls)
    (fits : ∀ q c, I q c → Entry A.Between c) (stay : ∀ q c, q < T → I q c → ¬ A.Exits c)
    (know : ∀ q c, q < T → I q c → ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true)
    (need : ∀ q c, q < T → I q c → Needs m js c.p.ram)
    (step : ∀ q c c', q + 1 < T → I q c → Tick A.spec c 1 c' → Entry A.Between c' →
      Trail m (effsOf js) c.p.ram c'.p.ram → I (q + 1) c' ∨ E (q + 1) c') :
    Leg A.spec T I fun q c => E q c ∨ Entry A.Off c := by
  refine Leg.of_inv I (fun _ _ h => h) (fun q c hq h => (A.handler hs hp ext (fits q c h) (know q c hq h) (stay q c hq h) (need q c hq h)).1) ?_
  intro q c n c' hq h ht hT
  obtain ⟨rfl, e⟩ := (A.handler hs hp ext (fits q c h) (know q c hq h) (stay q c hq h) (need q c hq h)).2 n c' ht
  rcases e.ram with r | r
  · exact (step q c c' hT h ht { e with ram := r.1 } r.2).imp id .inl
  · exact Or.inr (.inr { e with ram := r })

theorem Area.leg {A : Area} {hints : String} {st : Cells} {m : Follow} {js : List (Joint A × Follow)}
    (hs : A.startOk (watched st m) = true) (hp : A.frameOk hints st m (cutsOf js) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) {T : Nat} (I : Cls)
    (fits : ∀ q c, I q c → Entry A.Between c) (stay : ∀ q c, q < T → I q c → ¬ A.Exits c)
    (know : ∀ q c, q < T → I q c → ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true)
    (need : ∀ q c, q < T → I q c → Needs m js c.p.ram)
    (step : ∀ q c c', q + 1 < T → I q c → Tick A.spec c 1 c' → Entry A.Between c' →
      Trail m (effsOf js) c.p.ram c'.p.ram → I (q + 1) c') :
    Leg A.spec T I fun _ c => Entry A.Off c :=
  (A.leg_to hs hp ext I (fun _ _ => False) fits stay know need fun q c c' h1 h2 h3 h4 h5 => .inl (step q c c' h1 h2 h3 h4 h5)).mono
    (fun _ _ h => h) fun _ _ _ h => h.resolve_left id

#print axioms Area.leg

end Smb.Level.Play
