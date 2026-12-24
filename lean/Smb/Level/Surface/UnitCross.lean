import Smb.Level.Surface.UnitTurn
import Smb.Level.Surface.UnitGlide
import Smb.Level.Surface.UnitHold

/-!
# A frame before the pole without `Elsewise` for pixel 2672 to 3135

`Crossing`: he is behind his movement (`$B15A`). From there the frame is followed twice to `$8178`: with `collide_run`, which may end on the pole, and with `short_end`, which says only
that he does not hold it. `Crossing.short` joins the two there. `cross_full` is `Track.full` with it. What is asked beyond `Able` and `Clear`: `runOk` (the check of the collision),
`Purse` (the coins' cells during the collision) and `Above` (the collision above the screen from pixel 3136 on).
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided behindC runOk collide_run)
open Smb.Routine.EnemyBox (at16)

/-- At the enemies, as `collide_run` says it. -/
def Foes (r : Ram) (e : Plan.Core) : Prop := Here 0xAEF6 0xF9 .top e ∧ Has bodyC e.p.ram ∧ (∀ a ∈ saved, e.p.ram a = r a) ∧ Collided r e.p.ram

/-- **Named hypothesis: the collision throws no hammer.** `collide_run` with one more line, for the misc objects' cells `$30`-`$32`. To prove it, `flying`, `gripping` and `gliding` have to
follow them, each as it was or 1 (a coin out of a block). -/
def Purse : Prop := ∀ c : Plan.Core, Here 0xB15A 0xF7 .top c → Has behindC c.p.ram → Coins c.p.ram → Thru late.spec V c (Foes c.p.ram) →
  Thru late.spec V c fun e => Foes c.p.ram e ∧ Coins e.p.ram

/-- **Named hypothesis: `Elsewise` for what is left of it**: he is above the screen, from pixel 3136 on. -/
def Above : Prop := ∀ c : Plan.Core, Here 0xB15A 0xF7 .top c → Has stackC c.p.ram → Has stSteer c.p.ram → Fall.Falls c.p.ram → c.p.ram 0xB5 = 0 →
  802816 ≤ placeR c.p.ram ∧ placeR c.p.ram < 815872 →
  Thru late.spec V c fun d => Here 0xAEF6 0xF9 .top d ∧ Has bodyC d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ Swept c.p.ram d.p.ram

/-- **Behind his movement**: `r` before the frame, `s` at his routine. -/
structure Crossing (r s : Ram) (c : Plan.Core) : Prop where
  here : Here 0xB15A 0xF7 .top c
  stack : Has stackC c.p.ram
  steer : Has stSteer c.p.ram
  falls : Fall.Falls c.p.ram
  steered : Steered r s
  moved : Moved s c.p.ram
  box : Boxed c.p.ram
  time : Clocked r c.p.ram
  base : ∀ a ∈ saved, c.p.ram a = r a
  turn : c.p.ram 0x09 = r 0x09 + 1
  free : c.p.ram 0x747 = 0
  small : c.p.ram 0x756 = 0
  coins : ∀ a ∈ coinCells, c.p.ram a = r a
  held : ∀ a ∈ allKept.held, c.p.ram a = r a

private theorem out_post : ∀ i ∈ coinCells, i < 0x800 ∧ inRanges moveRanges i = false := by decide
private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem coin_foe : ∀ i ∈ coinCells, i ∈ foes := by
  have : (coinCells.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, (a < 0x800 ∧ inRanges moveRanges a = false) ∧ inRanges hitRanges a = false := by decide
private theorem steer_out : ∀ d ∈ stSteer, d.1 < 0x800 ∧ inRanges moveRanges d.1 = false := by decide

/-- **From the start of a frame to the collision**, or a paused frame (the first part of `half_way`). -/
theorem to_collision (B : Boxes) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (a : Able c.p.ram) : Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ ∃ s, Crossing c.p.ram s c' := by
  refine (to_routine_time h hf h2 m a.steer).bind fun c1 k => ?_
  rcases k with ⟨k, k9⟩ | ⟨k, kt, k9⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl ⟨k, k9⟩)
  have s1 : Steered c.p.ram c1.p.ram := ⟨k.same, k.ticks⟩
  have eng := a.eight s1.same
  have stS : Has stSteer c1.p.ram := fun d hd => by
    simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, eng.1]
    · simp [VS.mem, eng.2.1]
    · simp [VS.mem, eng.2.2]
  refine (Thru.drop (B c1 k.here k.stack eng.1 (a.steady m s1.same))).mono fun c2 ⟨⟨h2, k2, m2⟩, bx⟩ => .inr ⟨c1.p.ram, ?_⟩
  have sm := m2.same
  exact {
    here := h2, stack := k2, steered := s1, moved := m2, box := bx
    steer := stS.same fun d hd => sm _ (steer_out d hd).1 (steer_out d hd).2
    falls := by
      have g : Fall.Falls (moveRam c1.p.ram) := by
        rw [Stride.moveRam_eq]
        exact move_falls' (s1.same.dry (mem_dry m).1) (a.falls s1.same) (by rw [eng.1]; decide)
      exact g.congr fun i hi => m2.agree i (by revert i; decide)
    time := fun i hi => (sm i (time_out i hi).1 (time_out i hi).2.1).trans (kt i hi)
    base := fun i hi => (sm i (saved_out i hi).1.1 (saved_out i hi).1.2).trans (k.saved i hi)
    turn := (sm _ (by decide) (by decide)).trans k9
    free := (sm _ (by decide) (by decide)).trans eng.2.2
    small := (sm _ (by decide) (by decide)).trans ((k.same _ (by decide)).trans a.small)
    coins := fun i hi => (sm i (out_post i hi).1 (out_post i hi).2).trans (k.same i (foe_cell (coin_foe i hi)))
    held := fun i hi => (sm i (kept_out i hi).1 (kept_out i hi).2).trans (k.same i (foe_cell (foe_kept i hi))) }

variable {r s : Ram}

/-- **At the pole's columns, on the screen** (as in `half_way`). -/
theorem Crossing.post {c : Plan.Core} (x : Crossing r s c) (a : Able r) (m : late.Mem r) (p : AtPost c.p.ram) : Thru late.spec [] c (Midst r) := by
  obtain ⟨si, so⟩ := a.site m x.steered x.moved p
  refine (Thru.drop (the_hit x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => ?_
  refine (Thru.drop (from_collision_time h3 k3)).mono fun c4 ⟨h4, b, a4, s4, t4, n4⟩ => ⟨h4, b, fun i hi => ?_, fun co i hi => ?_, fun n H => ?_, fun i hi => ?_,
    n4.trans ((hm _ (by decide) (by decide)).trans x.turn), (a4 _ (all_cell (by decide))).trans ((hm _ (by decide) (by decide)).trans x.free),
    (a4 _ (all_cell (by decide))).trans ((hm _ (by decide) (by decide)).trans x.small),
    .post _ _ _ x.steered x.moved x.box p hit a4, a.did m x.steered x.moved p hit a4⟩
  · exact (s4 i hi).trans ((hm i (saved_out i hi).1.1 (saved_out i hi).2).trans (x.base i hi))
  · have f := coin_foe i hi
    rw [a4 i (all_cell (foe_cell f)), hm i (foe_out i f).1 (foe_out i f).2, x.coins i hi]; exact co i hi
  · refine H.same fun i hi => ?_
    have f := foe_kept i hi
    rw [a4 i (all_cell (foe_cell f)), hm i (foe_out i f).1 (foe_out i f).2, x.held i hi]
  · exact (t4 i hi).trans ((hm i (time_out i hi).1 (time_out i hi).2.2.1).trans (x.time i hi))

/-- **Anywhere else, from what the collision swept** (as in `half_way`). -/
theorem Crossing.swept {c d : Plan.Core} (x : Crossing r s c) (a : Able r) (m : late.Mem r) (p : ¬ AtPost c.p.ram) (h : Here 0xAEF6 0xF9 .top d)
    (b : Has bodyC d.p.ram) (sv : ∀ i ∈ saved, d.p.ram i = c.p.ram i) (w : Swept c.p.ram d.p.ram) : Midst r d := by
  refine ⟨h, b, fun i hi => (sv i hi).trans (x.base i hi), fun co => w.coins fun i hi => by rw [x.coins i hi]; exact co i hi, fun n H => w.herd n (H.same x.held),
    fun i hi => (w.time i hi).trans (x.time i hi), (w.calm _ (by simp)).trans x.turn, (w.calm _ (by simp)).trans x.free, (w.calm _ (by simp)).trans x.small,
    .far _ _ x.steered x.moved x.box p w, ?_⟩
  have s1 := x.steered.same
  rcases w.does with e | e
  · refine .goes _ _ s1 e ⟨a.sink m s1 x.steered x.moved, w.height e, fun one two => ?_⟩
    have far : ¬ NearPole c.p.ram := fun n => p ⟨n, two⟩
    exact ⟨a.moves m s1 one, x.moved.agree, fun n => (far n).elim, fun n => (far n).elim, a.gain m s1 x.moved (w.push e), (w.push e).most⟩
  · exact .leaves e

/-- **From the enemies to the end of the frame** (the second part of `turn_body`). -/
theorem Midst.ends {n : Nat} (hn : n ≤ 401) {c : Plan.Core} (k : Midst r c) (a : Able r) (f : Clear r) (H : Herd n n r) (co : Coins r) :
    Thru late.spec V c (late.Ran (Turn n) r) := by
  have H1 := k.herd n H
  have co1 : Coins c.p.ram := k.coins co
  cases k.did with
  | goes s q same does real =>
    obtain ⟨⟨w, g⟩, np⟩ := f _ k.met does
    refine (Thru.both (half_ctrl hn hn k.here k.body H1 co1 g (a.left k.time) np) (nine_kept k.here k.body does) (List.mem_singleton.2 rfl)
      (fun _ R => R.here.pc) (fun _ x => x.1)).mono fun c2 ⟨R, _, nine⟩ =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (k.saved i hi), ?_⟩
    obtain ⟨h', sp⟩ := R.rel
    refine .goes s q same ?_ (real.then (spared_alike sp)) h' sp.coins (nine.trans k.turn) (sp.own _ (by decide) (by decide) |>.trans k.free)
      (sp.own _ (by decide) (by decide) |>.trans k.small)
    rcases sp.does with d | ⟨d, _⟩
    · exact d.trans does
    · rw [does] at d; exact absurd d (by decide)
  | grabs s q same does at_ height =>
    refine (half_grip (by omega) (by omega) k.here k.body H1 co1 does).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (k.saved i hi), ?_⟩
    obtain ⟨h', sp⟩ := R.rel
    exact .grabs s q same (sp.does.imp (fun d => d.trans does) And.right) at_ ((spared_height sp).trans height) h' sp.coins (sp.own _ (by decide) (by decide) |>.trans k.free)
      (sp.own _ (by decide) (by decide) |>.trans k.small)
  | leaves does =>
    exact (half_pipe (by omega) (by omega) k.here k.body H1 co1 does).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (k.saved i hi), .leaves _ k.met (by rw [R.rel.2.2]; exact does) R.rel.2.2 R.rel.1 R.rel.2.1.coins⟩

/-- `Turn`, or he has gone into a pipe or a hole, and nothing is said of the enemies' half then but the slots and the coins. -/
def Turned (n : Nat) (r r' : Ram) : Prop := Turn n r r' ∨ ((r' 0x0E = 3 ∨ r' 0x0E = 6) ∧ Herd (n + 1) (n + 1) r' ∧ Coins r')

theorem Turned.full {n : Nat} {r r' : Ram} (t : Turned n r r') : Wide.FullTurn r r' := t.elim Turn.full fun t => .leaves t.1

/-- **Short of the pole, pixel 2672 to 3135.** -/
theorem Crossing.short (ok : runOk = true) (P : Purse) {n : Nat} (hn : n ≤ 401) {c : Plan.Core} (x : Crossing r s c) (a : Able r) (m : late.Mem r) (f : Clear r)
    (H : Herd n n r) (co : Coins r) (p : Short c.p.ram) : Thru late.spec V c (late.Ran (Turned n) r) := by
  have q8 : c.p.ram 0x0E = 8 := by simpa [VS.mem] using x.steer (0x0E, .set [8]) (by simp [stSteer])
  have co0 : Coins c.p.ram := fun i hi => by rw [x.coins i hi]; exact co i hi
  have H0 : Herd n n c.p.ram := H.same x.held
  have off : ¬ AtPost c.p.ram := fun k => by have := k.1.1; have := p.2; omega
  have bh := behind_of x.stack x.steer
  have one : Thru late.spec V c (late.Ran (fun r r' => Turned n r r' ∨ r' 0x0E = 4 ∨ r' 0x0E = 5) r) := by
    refine (P c x.here bh co0 (collide_run ok x.here bh)).bind fun d ⟨⟨h, b, sv, C⟩, cd⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd H0
    have piped (e : d.p.ram 0x0E = 3 ∨ d.p.ram 0x0E = 6) : Thru late.spec V d (late.Ran (fun r r' => Turned n r r' ∨ r' 0x0E = 4 ∨ r' 0x0E = 5) r) :=
      (half_pipe (by omega) (by omega) h b Hd cd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi),
        .inl (.inr ⟨by rw [R.rel.2.2]; exact e, R.rel.1, R.rel.2.1.coins⟩)⟩
    rcases Collided.mode C q8 with e | e | e | e
    · exact ((x.swept a m off h b sv (Collided.swept C e p.1 (by have := p.2; omega) fun _ => cd)).ends hn a f H co).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, R.same, .inl (.inl R.rel)⟩
    · exact piped (.inl e)
    · exact piped (.inr e)
    · exact (half_grip (by omega) (by omega) h b Hd cd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi),
        .inr (R.rel.2.does.imp (fun k => k.trans e) And.right)⟩
  refine (Thru.both one (short_end x.here x.stack x.steer x.falls.state p) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun c' ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
  exact R.rel.resolve_right fun k => k.elim o.ne.1 o.ne.2

/-- **The body of a frame**, from `$808F` to `$8178`: `turn_body` with `Above` for `Elsewise`. -/
theorem cross_body (ok : runOk = true) (P : Purse) (A : Above) (B : Boxes) {n : Nat} (hn : n ≤ 401) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : late.Mem c.p.ram) (a : Able c.p.ram) (f : Clear c.p.ram) (H : Herd n n c.p.ram) (co : Coins c.p.ram) :
    Thru late.spec [] c (late.Ran (Turned n) c.p.ram) := by
  refine (to_collision B h hf h2 m a).bind fun c1 k => ?_
  rcases k with k | ⟨s, x⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .inl (.paused k.1.same k.2)⟩
  have up {c2 : Plan.Core} (R : late.Ran (Turn n) c.p.ram c2) : late.Ran (Turned n) c.p.ram c2 := ⟨R.here, R.flags, R.mem, R.two, R.same, .inl R.rel⟩
  have w := a.where m x.steered.same x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.post a m p).bind fun c2 M => (Thru.drop (M.ends hn a f H co)).mono fun _ => up
  rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
  · exact Thru.drop (x.short ok P hn a m f H co ⟨w.1, l⟩)
  · have z : c1.p.ram 0xB5 = 0 := (byte_two (a.low _ _ x.steered x.moved)).resolve_right fun e => p ⟨⟨l, w.2⟩, e⟩
    exact Thru.drop ((A c1 x.here x.stack x.steer x.falls z ⟨l, w.2⟩).bind fun c2 ⟨h, b, sv, sw⟩ => ((x.swept a m p h b sv sw).ends hn a f H co).mono fun _ => up)

/-- **One tick**, as `strides_of_turns` asks for it. -/
theorem cross_full (ok : runOk = true) (P : Purse) (A : Above) (B : Boxes) {k n m : Nat} (hn : n ≤ 401) {c c' : Plan.Core} (h : Track k n c) (a : Able c.p.ram)
    (f : Clear c.p.ram) (t : Tick oneOne c m c') : m = 1 ∧ Wide.FullTurn c.p.ram c'.p.ram :=
  have y := (late_tick h.entry fun d h' hf e =>
    cross_body ok P A B hn h' hf (by rw [e]; exact h.entry.ram.two) (by rw [e]; exact h.entry.ram.mem) (by rw [e]; exact a) (by rw [e]; exact f) (by rw [e]; exact h.herd)
      (by rw [e]; exact h.coins)).2 m c' t
  ⟨y.1, y.2.ram.2.full⟩

#print axioms cross_full
end Smb.Level.Surface.Steer
