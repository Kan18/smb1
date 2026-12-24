import Smb.Level.Surface.UnitTrailFrame
import Smb.Level.Surface.LateOwnHalf
import Smb.Level.Surface.LateFrame
import Smb.Level.Surface.UnitNine
import Smb.Level.Surface.UnitPipe

/-!
# A frame of normal control before the pole, from one end to the other

`turn_body`: `half_way` and the enemies' half (`half_ctrl` with `nine_kept`, `half_grip`, `half_pipe`) in one run, `Turn`. `Track k n c`: between two frames, `k` frames that are not paused after the count
started, the goombas after at most `n` movements. `Track.next`: one tick gives `Track` again with the same or the next numbers, or he holds the pole (`Grabbed`), at `$A2` or lower
with `8 ≤ k`, or he has left (`Gone`). What it asks: `Able` and `Clear` of the state, and the named hypotheses `Elsewise` and `Boxes`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon

/-- **No enemy touches him, no power-up is out**: said of whatever the first half of a frame from `r` can leave at the enemies. -/
def Clear (r : Ram) : Prop := ∀ e, Met r e → e 0x0E = 8 → (∃ m, Right m e) ∧ (e 0x14 = 0 ∨ e 0x1B ≠ 0x2E)

/-- **What a frame does**: `r` before it, `r'` behind it, the goombas after at most `n` movements before it. -/
inductive Turn (n : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ all, r' a = r a) (nine : r' 0x09 = r 0x09)
  /-- A step of the path. -/
  | goes (s q : Ram) (same : Same r s) (does : r' 0x0E = 8) (real : Real s q r') (herd : Herd (n + 1) (n + 1) r') (coins : Coins r')
      (turn : r' 0x09 = r 0x09 + 1) (free : r' 0x747 = 0) (small : r' 0x756 = 0)
  /-- He takes hold of the pole; `$0E` = 5 if he is at its foot at once. -/
  | grabs (s q : Ram) (same : Same r s) (does : r' 0x0E = 4 ∨ r' 0x0E = 5) (at_ : Grabs s q) (height : r' 0xCE = sideInput q 0xCE)
      (herd : Herd (n + 1) (n + 1) r') (coins : Coins r') (free : r' 0x747 = 0) (small : r' 0x756 = 0)
  /-- In a pipe or in a hole, at the enemies (`e`) and at the end. -/
  | leaves (e : Ram) (met : Met r e) (does : r' 0x0E = 3 ∨ r' 0x0E = 6) (kept : r' 0x0E = e 0x0E) (herd : Herd (n + 1) (n + 1) r') (coins : Coins r')

variable {n k : Nat} {r r' e : Ram}

private theorem spare_path : ∀ i ∈ 0xB5 :: 0xCE :: pathCells, i ∈ own ∧ i ≠ 0x0E := by
  have : ((0xB5 :: 0xCE :: pathCells).all fun i => own.contains i && decide (i ≠ 0x0E)) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi

theorem spared_alike (h : Spared e r') : Alike e r' :=
  ⟨h.own _ (spare_path _ (by simp)).1 (by decide), fun i hi => h.own i (spare_path i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))).1 (spare_path i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))).2⟩
theorem spared_height (h : Spared e r') : r' 0xCE = e 0xCE := h.own _ (spare_path _ (by simp)).1 (by decide)

/-- The game time at the enemies. -/
theorem Able.left (a : Able r) (t : Clocked r e) : TimeLeft e := by
  right
  rw [t 0x7F8 (by decide), t 0x7F9 (by decide), t 0x7FA (by decide)]
  exact a.time

/-- **The body of a frame**, from `$808F` to `$8178`. -/
theorem turn_body (E : Elsewise) (B : Boxes) (hn : n ≤ 401) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : late.Mem c.p.ram) (a : Able c.p.ram) (f : Clear c.p.ram) (H : Herd n n c.p.ram) (co : Coins c.p.ram) :
    Thru late.spec [] c (late.Ran (Turn n) c.p.ram) := by
  refine (half_way E B h hf h2 m a).bind fun c1 k => ?_
  rcases k with k | k
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .paused k.1.same k.2⟩
  have H1 := k.herd n H
  have co1 : Coins c1.p.ram := k.coins co
  cases k.did with
  | goes s q same does real =>
    obtain ⟨⟨w, g⟩, np⟩ := f _ k.met does
    refine (Thru.drop (Thru.both (half_ctrl hn hn k.here k.body H1 co1 g (a.left k.time) np) (nine_kept k.here k.body does) (List.mem_singleton.2 rfl)
      (fun _ R => R.here.pc) (fun _ x => x.1))).mono fun c2 ⟨R, _, nine⟩ =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (k.saved i hi), ?_⟩
    obtain ⟨h', sp⟩ := R.rel
    refine .goes s q same ?_ (real.then (spared_alike sp)) h' sp.coins (nine.trans k.turn) (sp.own _ (by decide) (by decide) |>.trans k.free)
      (sp.own _ (by decide) (by decide) |>.trans k.small)
    rcases sp.does with d | ⟨d, _⟩
    · exact d.trans does
    · rw [does] at d; exact absurd d (by decide)
  | grabs s q same does at_ height =>
    refine (Thru.drop (half_grip (by omega) (by omega) k.here k.body H1 co1 does)).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (k.saved i hi), ?_⟩
    obtain ⟨h', sp⟩ := R.rel
    exact .grabs s q same (sp.does.imp (fun d => d.trans does) And.right) at_ ((spared_height sp).trans height) h' sp.coins (sp.own _ (by decide) (by decide) |>.trans k.free)
      (sp.own _ (by decide) (by decide) |>.trans k.small)
  | leaves does =>
    exact (Thru.drop (half_pipe (by omega) (by omega) k.here k.body H1 co1 does)).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (k.saved i hi), .leaves _ k.met (by rw [R.rel.2.2]; exact does) R.rel.2.2 R.rel.1 R.rel.2.1.coins⟩

/-- **From the body to the tick**, for any body in `late` (as in `late_frame`). -/
theorem late_tick {R : Ram → Ram → Prop} {c : Plan.Core} (he : Entry late.Between c)
    (body : ∀ d : Plan.Core, At 0x808F 0xFC d → d.p.regs.p &&& 0x3C = 0x24 → d.p.ram = c.p.ram → Thru late.spec [] d (late.Ran R d.p.ram)) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => late.Between r ∧ R c.p.ram r) c' := by
  rw [← late_spec]
  have quiet : late.spec.out c.p.ram = false := he.ram.mem.quiet late_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := body (Mach.run 5 t).core head.here q5 ram5
  rw [ram5] at body
  intro j hcl
  rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨m, hm, s, d⟩
  · exact Or.inl stop
  · refine Or.inr ⟨m, hm, s, d.here, ⟨⟨d.mem, d.two, by rw [d.same _ (by decide)]; exact he.ram.decimal⟩, d.rel⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [d.same _ (by decide)]; exact he.frame.saved.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.1
    · rw [d.same _ (by decide)]; exact he.frame.saved.2.2
    · have := VS.sub_sound late_low (d.mem.glob 0x778)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨i, hi, e⟩ := this
      rw [← e, UInt8.lt_iff_toNat_lt]
      simp; omega

/-- **A frame of normal control before the pole.** -/
theorem turn_frame (E : Elsewise) (B : Boxes) (hn : n ≤ 401) {c : Plan.Core} (he : Entry late.Between c) (a : Able c.p.ram) (f : Clear c.p.ram)
    (H : Herd n n c.p.ram) (co : Coins c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => late.Between r ∧ Turn n c.p.ram r) c' :=
  late_tick he fun d h hf e =>
    turn_body E B hn h hf (by rw [e]; exact he.ram.two) (by rw [e]; exact he.ram.mem) (by rw [e]; exact a) (by rw [e]; exact f) (by rw [e]; exact H) (by rw [e]; exact co)

/-! ## The class -/

/-- **Between two frames before the pole.** `k` frames that are not paused ago he was where the count starts, and a path leads from there to here. -/
structure Track (k n : Nat) (c : Plan.Core) : Prop where
  entry : Entry late.Between c
  herd : Herd n n c.p.ram
  coins : Coins c.p.ram
  trail : Trail k c.p.ram

/-- **He holds the pole**, behind the frame of the grab: `k` frames of the path came before it. -/
structure Grabbed (k n : Nat) (c : Plan.Core) : Prop where
  entry : Entry late.Between c
  herd : Herd n n c.p.ram
  coins : Coins c.p.ram
  does : c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 5
  /-- At `$A2` or lower this is the ninth frame at the earliest. -/
  ninth : 0xA2 ≤ c.p.ram 0xCE → 8 ≤ k

/-- He has gone into a pipe or fallen into a hole, in the frame from `r`. -/
structure Gone (r : Ram) (n : Nat) (c : Plan.Core) : Prop where
  entry : Entry late.Between c
  herd : Herd n n c.p.ram
  coins : Coins c.p.ram
  does : c.p.ram 0x0E = 3 ∨ c.p.ram 0x0E = 6
  went : ∃ e, Met r e ∧ c.p.ram 0x0E = e 0x0E

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ all := by
  have : (allKept.held.all fun i => all.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem coin_kept : ∀ i ∈ coinCells, i ∈ all := by
  have : (coinCells.all fun i => all.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi

theorem Track.start {c : Plan.Core} (he : Entry late.Between c) (H : Herd n n c.p.ram) (co : Coins c.p.ram) (b : Begins c.p.ram) : Track 0 n c :=
  ⟨he, H, co, Trail.start b⟩

/-- **One tick.** -/
theorem Track.next (E : Elsewise) (B : Boxes) (hn : n ≤ 401) {c : Plan.Core} (h : Track k n c) (a : Able c.p.ram) (f : Clear c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ (Track k n c' ∨ Track (k + 1) (n + 1) c' ∨ Grabbed k (n + 1) c' ∨ Gone c.p.ram (n + 1) c') := by
  obtain ⟨safe, t⟩ := turn_frame E B hn h.entry a f h.herd h.coins
  refine ⟨safe, fun m c' x => ?_⟩
  obtain ⟨one, y⟩ := t m c' x
  have en : Entry late.Between c' := { y with ram := y.ram.1 }
  refine ⟨one, ?_⟩
  cases y.ram.2 with
  | paused same _ =>
    exact .inl ⟨en, h.herd.same fun i hi => same i (foe_kept i hi), fun i hi => by rw [same i (coin_kept i hi)]; exact h.coins i hi,
      h.trail.paused (of_all same).alike⟩
  | goes s q same does real herd coins _ _ _ => exact .inr (.inl ⟨en, herd, coins, h.trail.next same.alike real⟩)
  | grabs s q same does at_ height herd coins _ _ =>
    exact .inr (.inr (.inl ⟨en, herd, coins, does, fun low => h.trail.grab same.alike at_ (by rw [← height]; exact low)⟩))
  | leaves e met does kept herd coins => exact .inr (.inr (.inr ⟨en, herd, coins, does, e, met, kept⟩))

#print axioms turn_frame
#print axioms Track.start
#print axioms Track.next
end Smb.Level.Surface.Steer
