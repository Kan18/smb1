import Smb.Level.Surface.WideCounted

/-!
# The leg of everyone but small Mario, from the node `late`

`wide_leg`: from `LateWide X` to a node of `Rest X`, from two things: `grab`, what the tick says in which he takes the pole, and `D`, the way from there to `Walks`
(`Door` without `$747` = 0). Up to the grab nothing is asked
of him: no place, no size, no map. Between two ticks he is `Open`: in normal control or interrupted, in the area `last`, with the clock. He may take the pole while `$747` still runs (just hurt), so
nothing here counts the moves of `$77F`, only charges. The charge and the count make 1645 at `late` and one more a frame later, so 124 frames from the grab to `Walks` are enough.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit
open Smb.Bound.Sweep (Aligned)
open Smb.Level.Room (Sinking)

/-- In normal control, or interrupted: he grows, is hurt, dies, or takes a flower. -/
def Moded (r : Ram) : Prop := r 0x0E = 8 ∨ r 0x0E = 9 ∨ r 0x0E = 0xA ∨ r 0x0E = 0xB ∨ r 0x0E = 0xC

/-- What is known between two ticks, wherever he is: charge `a` or later, `L` for the clock, `U` for the clock in units of the count. -/
structure Clocks (a L U q : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  late : a ≤ q
  clock : L ≤ left c.p.ram + q
  units : U ≤ left c.p.ram + 24 * q

/-- Before the grab. -/
structure OpenAt (a L U q : Nat) (c : Plan.Core) : Prop extends Clocks a L U q c where
  mode : Moded c.p.ram

/-- **Between the node `late` and the grab.** That `$747` is 0 when `$0E` is 8 (`LateWide.timer`) is not kept: no check of `last` says so. -/
abbrev Open : Cls := OpenAt 1278 10000 39504

/-- Behind the tick of the grab; `$0E` = 5 if he is at the foot of the pole at once. -/
structure Grasped (q : Nat) (c : Plan.Core) : Prop extends Clocks 1279 10000 39527 q c where
  on : c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 5

variable {X G Onto : Cls} {P Y : Nat → Cls} {a L U q : Nat} {c c' : Plan.Core}

theorem Clocks.small (h : Clocks a L U q c) : (c.p.ram 0x787).toNat ≤ 24 := clock24 h.untouched.timer.clock
theorem Clocks.hundred (h : Clocks a L U q c) (hq : q + 2424 ≤ L) : 100 ≤ count c.p.ram := by
  have := h.small
  have := h.clock
  unfold Play.left at this; omega

theorem Moded.idle {r : Ram} (h : Moded r) : ¬ Busy r ∧ r 0x0E ≠ 5 ∧ ¬ Gone r := by
  unfold Busy Gone Leaves; rcases h with h | h | h | h | h <;> rw [h] <;> decide

/-- **One tick, wherever he is and whatever his size**: he goes on, takes the pole, goes into a pipe, or is dead. -/
theorem OpenAt.next (h : OpenAt a L U q c) (hq : q + 2425 ≤ L) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Clocks (a + 1) L (U + 23) (q + 1) c' ∧
    (Moded c'.p.ram ∨ (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) ∨ c'.p.ram 0x0E = 6 ∨ Sinking c') := by
  have un := h.untouched
  have h100 := h.toClocks.hundred (by omega)
  obtain ⟨nb, e5, _⟩ := h.mode.idle
  have x := roam_frame h.entry (.cons (by rcases h.mode with e | e | e | e | e <;> simp [VS.mem, e]) (.cons (by simp [VS.mem, un.task]) .nil))
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨b, sk⟩ := e.ram
  have play := b.mem.base.2.1
  have e' : Entry last.Between c' := { e with ram := b }
  have al' : Aligned c' := e.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (b.mem.glob 0x1FD))
  have un' := Area.untouched_next last_fits h.entry un nb t play
  have runs := (Area.clock_runs last_fits h.entry un.timer un.task e5 (tick_of main_spec t) play).2.2.2
  have up' := Area.clock_up last_fits h.entry un.timer un.task e5 (by omega) h.up (tick_of main_spec t) play
  have l := h.late
  have k := h.clock
  have u := h.units
  have C : Clocks (a + 1) L (U + 23) (q + 1) c' := ⟨e', al', un', up', by omega, by unfold Play.left at k ⊢; omega, by unfold Play.left at u ⊢; omega⟩
  refine ⟨n1, C, ?_⟩
  by_cases e3 : c'.p.ram 0x0E = 3
  · exact .inr (.inr (.inr (sinking e' sk e3 un' up' (C.hundred (by omega)))))
  by_cases e6 : c'.p.ram 0x0E = 6
  · exact .inr (.inr (.inl e6))
  by_cases e5 : c'.p.ram 0x0E = 5
  · exact .inr (.inl (.inr e5))
  have g : (VS.set [4, 8, 9, 0xA, 0xB, 0xC]).mem (c'.p.ram 0x0E) = true := by
    simpa [b.mem.glob 0x0E, e3, e5, e6] using List.all_eq_true.1 last_engine _ (Play.mem_allBytes (c'.p.ram 0x0E))
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at g
  exact g.elim (fun e => .inr (.inl (.inl e))) .inl

theorem Clocks.weaken {a' U' : Nat} (h : Clocks a L U q c) (h1 : a' ≤ a) (h2 : U' ≤ U) : Clocks a' L U' q c :=
  ⟨h.entry, h.aligned, h.untouched, h.up, Nat.le_trans h1 h.late, h.clock, Nat.le_trans h2 h.units⟩

/-! ## The leg -/

theorem near_modes : (allBytes.all fun u => !(gAt near.G 0x0E).mem u || u == 3 || u == 6 || (VS.set [8, 9, 0xA, 0xB, 0xC]).mem u) = true := by native_decide

theorem LateWide.opens (h : LateWide X q c) : Open q c := by
  refine ⟨⟨h.entry.widen near_last_area, h.aligned, h.untouched, h.up, h.late, h.clock, h.units⟩, ?_⟩
  have e3 : c.p.ram 0x0E ≠ 3 := fun e => h.still (by unfold Down; simp [e])
  have e6 : c.p.ram 0x0E ≠ 6 := fun e => h.still (by unfold Down; simp [e])
  have g : (VS.set [8, 9, 0xA, 0xB, 0xC]).mem (c.p.ram 0x0E) = true := by
    simpa [h.entry.ram.mem.glob 0x0E, e3, e6] using List.all_eq_true.1 near_modes _ (Play.mem_allBytes (c.p.ram 0x0E))
  simpa [VS.mem, Moded] using g

/-- **From `Open` to the grab**, or a node of `Rest`. -/
theorem open_leg (A : CarriedOn X) (grab : ∀ {q c c'}, Open q c → X q c → X (q + 1) c' → Tick oneOne c 1 c' → Grasped (q + 1) c' → Onto (q + 1) c') :
    Leg oneOne 1910 (fun q c => Open q c ∧ X q c) fun q c => (Grasped q c ∧ Onto q c) ∨ Rest X q c := by
  refine Leg.of_inv _ (fun _ _ h => h) (fun q c hq h => (h.1.next (by omega)).1) fun q c n c' hq ⟨h, x⟩ t _ => ?_
  obtain ⟨rfl, C, w⟩ := (h.next (by omega)).2 n c' t
  have late := h.late
  have x' := A.next x h.mode.idle.2.2 t
  rcases w with m | on | e6 | s
  · exact .inl ⟨⟨C.weaken (by decide) (by decide), m⟩, x'⟩
  · exact .inr (.inl ⟨⟨C, on⟩, grab h x x' t ⟨C, on⟩⟩)
  · exact .inr (.inr (close_exit (L := 10000) (by omega) (.inl ⟨by omega, by decide⟩) (.inl ⟨C.entry, C.aligned, e6, C.up⟩)))
  · exact .inr (.inr (close_exit (L := 10000) (by omega) (.inl ⟨by omega, by decide⟩) (.inr ⟨s, C.untouched, C.clock⟩)))

/-- **From `Open` to a node of `Rest`.** `grab` is about the tick in which he takes the pole, `D` about the 124 frames behind it. -/
theorem open_rest (A : CarriedOn X) (grab : ∀ {q c c'}, Open q c → X q c → X (q + 1) c' → Tick oneOne c 1 c' → Grasped (q + 1) c' → Onto (q + 1) c')
    (D : ∀ start k, Leg oneOne 1910 (fun q c => start ≤ q ∧ Onto q c ∧ k ≤ count c.p.ram)
      fun q c => start + 124 ≤ q ∧ Unit.Walks c ∧ k ≤ count c.p.ram ∨ Rest X q c) : Leg oneOne 1910 (fun q c => Open q c ∧ X q c) (Rest X) := by
  refine Leg.comp (B := fun q c => Grasped q c ∧ Onto q c) (open_leg A grab) ?_
  rintro q₀ c₀ ⟨g, o⟩
  have k := g.small
  have h1 := g.late
  have h2 := g.clock
  have h3 := g.units
  unfold Play.left at h2 h3
  refine Leg.comp (B := fun q c => 1254 ≤ q ∧ Unit.Walks c ∧ 1770 ≤ q + count c.p.ram ∧ 9600 ≤ left c.p.ram + q)
    ((D q₀ (count c₀.p.ram)).mono (A' := fun q c => q = q₀ ∧ c = c₀) (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, o, Nat.le_refl _⟩) fun q c _ h => h.imp ?_ id)
    door_far q₀ c₀ ⟨rfl, rfl⟩
  rintro ⟨h4, d, h5⟩
  simp only [Play.left]
  exact ⟨by omega, d, by omega, by omega⟩

/-- **`W`: everyone but small Mario from the node `late`.** -/
theorem wide_leg (A : CarriedOn X) (grab : ∀ {q c c'}, Open q c → X q c → X (q + 1) c' → Tick oneOne c 1 c' → Grasped (q + 1) c' → Onto (q + 1) c')
    (D : ∀ start k, Leg oneOne 1910 (fun q c => start ≤ q ∧ Onto q c ∧ k ≤ count c.p.ram)
      fun q c => start + 124 ≤ q ∧ Unit.Walks c ∧ k ≤ count c.p.ram ∨ Rest X q c) : Leg oneOne 1910 (LateWide X) (Rest X) :=
  (open_rest A grab D).mono (fun _ _ h => ⟨h.opens, h.along⟩) fun _ _ _ h => h

/-- **`bound_1943_of_strides` with everyone else's leg put in**: `grabW` and `DW` in the place of `W`. -/
theorem bound_1943_of_grabs {Hold : Nat → Cls} (A : CarriedOn X) (C : Counted Y) (F : Strides X P G) (start : ∀ {q c}, ShortAt X Y q c → P 0 q c)
    (low : ∀ {q c}, Clings q c → X q c → G q c → 0xA2 ≤ c.p.ram 0xCE → Hold 0 q c)
    (high : ∀ {q c}, Clings q c → X q c → G q c → c.p.ram 0xCE < 0xA2 → ∃ w, 8 ≤ w ∧ Hold w q c)
    (D : ∀ w N E k, Leg oneOne 1910 (fun q c => Hold w q c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125 + w) E q c.p.ram ∨ Rest X q c)
    (grabW : ∀ {q c c'}, Open q c → X q c → X (q + 1) c' → Tick oneOne c 1 c' → Grasped (q + 1) c' → Onto (q + 1) c')
    (DW : ∀ start k, Leg oneOne 1910 (fun q c => start ≤ q ∧ Onto q c ∧ k ≤ count c.p.ram)
      fun q c => start + 124 ≤ q ∧ Unit.Walks c ∧ k ≤ count c.p.ram ∨ Rest X q c) : Smb.Plan.CpuCleanBound 1943 :=
  bound_1943_of_strides A C F start low high D (wide_leg A grabW DW)

#print axioms wide_leg
#print axioms bound_1943_of_grabs
end Smb.Level.Surface.Wide
