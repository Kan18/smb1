import Smb.Level.Surface.FootWalk
import Smb.Level.Surface.FootPost
import Smb.Level.Surface.EightEnds

/-!
# The first eight frames from pixel 3155's node

`Eight k n c`: between two frames, `k` frames that are not paused after the count started; `eight_nonempty` in `EightSome` has a member with `Fit8`. `Eight.next`: one tick from it, for
`k < 8`. The tick is paused, or a step of the path, and `Eight` goes on, behind a step with his footing (`Grounded`), for which the map in front of the tick is asked (`Mapping`); or he is hit (`Hurt`), in a pipe or in a hole, or holds the pole above `$A2`. Nothing is said or asked of the
coins or of the game time. Arguments are the check `runOk` of the collision with the blocks and what the enemies leave alone when none of them reaches him, in the form of `Hits.half_path`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Surface.Falling (Downed runOk)

/-- **The first frames from pixel 3155's node**, between two frames: `k` frames that are not paused after the count started, the goombas after at most `n` movements. -/
structure Eight (k n : Nat) (c : Plan.Core) : Prop where
  entry : Entry late.Between c
  herd : Herd n n c.p.ram
  trail : Trail k c.p.ram
  rested : Rested c.p.ram
  does : c.p.ram 0x0E = 8
  free : c.p.ram 0x747 = 0
  small : c.p.ram 0x756 = 0
  size : c.p.ram 0x70B = 0
  /-- He starts from pixel 3129 to 3153; a frame takes him at most 2.5 pixels to the right and 3.5 to the left. -/
  low : 801024 ≤ placeR c.p.ram + 896 * k
  high : placeR c.p.ram ≤ 807168 + 640 * k

variable {n k : Nat} {r r' s : Ram}

/-- **What a frame does**: `r` before it, `r'` behind it. -/
inductive Turn8 (n : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ all, r' a = r a) (nine : r' 0x09 = r 0x09)
  /-- A step of the path. -/
  | goes (s q : Ram) (same : Same r s) (real : Real s q r') (herd : Herd (n + 1) (n + 1) r') (turn : r' 0x09 = r 0x09 + 1) (does : r' 0x0E = 8) (rested : Rested r')
      (free : r' 0x747 = 0) (small : r' 0x756 = 0) (size : r' 0x70B = 0) (held : Held8 q r') (low : placeR r ≤ placeR r' + 896) (high : placeR r' ≤ placeR r + 640)
      (foot : r' 0xB5 = 1 → Grounded r')
  | hurt (herd : Herd (n + 1) (n + 1) r') (h : Hurt r')
  | leaves (herd : Herd (n + 1) (n + 1) r') (does : r' 0x0E = 3 ∨ r' 0x0E = 6)
  | grabs (s q : Ram) (herd : Herd (n + 1) (n + 1) r') (same : Same r s) (does : r' 0x0E = 4 ∨ r' 0x0E = 5) (height : r' 0xCE = sideInput q 0xCE)
      (at_ : Grabs s q ∨ sideInput q 0xCE < 0xA2)

theorem Alike.grounded (h : Alike r r') (g : r 0xB5 = 1 → Grounded r) (one : r' 0xB5 = 1) : Grounded r' := by
  have e : airOf r' = airOf r := airOf_congr fun i hi => h.2 i (by revert i; decide)
  have k := g (h.1.symm.trans one)
  exact ⟨by rw [h.2 0x1D (by decide), e]; exact k.air, by rw [h.2 0x1D (by decide), e]; exact k.floor⟩

/-- He leaves normal control for `$0E` = `e` at the enemies. -/
theorem leaving_turn {e : UInt8} (he : e = 3 ∨ e = 6) {a : Ram} (H : Herd (n + 1) (n + 1) r') (x : Hurt r' ∨ Leaving e a r') : Turn8 n r r' := by
  rcases x with x | ⟨x | ⟨x, _⟩, _⟩
  · exact .hurt H x
  · exact .leaves H (by rw [x]; exact he)
  · subst x; rcases he with h | h <;> cases h

private theorem foe_all : ∀ i ∈ allKept.held, i ∈ all := by
  have : (allKept.held.all fun i => all.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi

section
variable (half : ∀ {n : Nat} {m : UInt16} {c : Plan.Core}, n ≤ 401 → Here 0xAEF6 0xF9 .top c → Has bodyC c.p.ram → Herd n n c.p.ram → Right m c.p.ram →
  Thru late.spec V c (late.Ran (fun r r' => Herd (n + 1) (n + 1) r' ∧ r' 0x09 = r 0x09 ∧
    (Hits.Out r' ∨ (r' 0x0E = 8 ∧ ∀ i ∈ 0xB5 :: Soon.pathCells, r' i = r i))) c.p.ram))
include half

/-- **From the enemies to the end of the frame**, with his footing. -/
theorem At8.ends (hn : n ≤ 401) {c : Plan.Core} (x : At8 n r c) (ft : c.p.ram 0x0E = 8 → c.p.ram 0xB5 = 1 → Grounded c.p.ram) : Thru late.spec V c (late.Ran (Turn8 n) r) := by
  cases x.how with
  | goes s q same real size free small armed right held low high =>
    obtain ⟨m, g⟩ := right
    refine (goes_half half hn x.here x.body x.herd g size free small armed real).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨H, w | w⟩ := R.rel
    · exact .hurt H w
    · exact .goes s q same w.real H (w.turn.trans x.turn) w.does w.rested w.free w.small w.size (held.then w.alike fun i hi => w.own i (by revert i; decide)) (by rw [w.place]; exact low) (by rw [w.place]; exact high)
        (w.alike.grounded (ft g.does))
  | grabs s q same does height at_ _ =>
    refine (else_half (by omega) (.inr (.inl rfl)) x.here x.body x.herd does).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨H, w | ⟨w, ce⟩⟩ := R.rel
    · exact .hurt H w
    · exact .grabs s q H same (w.imp id And.right) (ce.trans height) at_
  | leaves does =>
    have he : c.p.ram 0x0E = 3 ∨ c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 6 := does.imp id .inr
    exact (else_half (by omega) he x.here x.body x.herd rfl).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), leaving_turn does R.rel.1 R.rel.2⟩

/-- **Short of the pole**: `Crossing.to_foes` followed to the end, and `short_end`, which says that he does not hold the pole there. -/
theorem Crossing.short8 (ok : runOk = true) (hn : n ≤ 401) {c : Plan.Core} (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r)
    (H : Herd n n r) (mp : Mapping r) (kl : ∀ a ∈ low, c.p.ram a = r a) (lo : 787200 ≤ placeR r) (hi : placeR r < 851200) (p : Short c.p.ram) (nz : c.p.ram 0xB5 ≠ 0) :
    Thru late.spec V c (late.Ran (Turn8 n) r) := by
  have one : Thru late.spec V c (late.Ran (fun r r' => Turn8 n r r' ∨ r' 0x0E = 4 ∨ r' 0x0E = 5) r) := by
    refine (x.to_foes ok f m r8 w mp kl lo hi p nz).bind fun d ⟨⟨h, b, sv, C⟩, W⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    have piped (e : d.p.ram 0x0E = 3 ∨ d.p.ram 0x0E = 6) : Thru late.spec V d (late.Ran (fun r r' => Turn8 n r r' ∨ r' 0x0E = 4 ∨ r' 0x0E = 5) r) :=
      (else_half (by omega) (e.imp id .inr) h b Hd rfl).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi),
        .inl (leaving_turn e R.rel.1 R.rel.2)⟩
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · exact (At8.ends half hn ⟨h, b, sr, Hd, (Collided.fast C e _ (by decide)).trans x.turn, (W e).1⟩ fun e => (W e).2.2.1).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, R.same, .inl R.rel⟩
    · exact piped (.inl e)
    · exact piped (.inr e)
    · refine (else_half (by omega) (.inr (.inl rfl)) h b Hd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), ?_⟩
      obtain ⟨Hr, w | ⟨w, _⟩⟩ := R.rel
      · exact .inl (.hurt Hr w)
      · exact .inr (w.imp id And.right)
  refine (Thru.both one (short_end x.here x.stack x.steer x.falls.state p) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun c' ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
  exact R.rel.resolve_right fun k => k.elim o.ne.1 o.ne.2

/-- **The body of a frame**, from `$808F` to `$8178`. -/
theorem body8 (ok : runOk = true) (hn : n ≤ 401) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit8 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0) (w : Rested c.p.ram)
    (H : Herd n n c.p.ram) (mp : Mapping c.p.ram) (lo : 794752 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) : Thru late.spec [] c (late.Ran (Turn8 n) c.p.ram) := by
  refine (cross_low h hf h2 m f.toFit7 e8 z z7 z6).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, kl⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .paused k.1.same k.2⟩
  have wh := f.moved m x.steered.same x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.post_on f m e8 w H (by omega) (by omega) p).bind fun c2 ⟨M, g⟩ => Thru.drop (M.ends half hn fun e => (g e).1)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.sky_on f m e8 w H (by omega) (by omega) zero).bind fun c2 ⟨M, g⟩ => M.ends half hn fun _ => g.1)
  have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
  have l : placeR c1.p.ram < 802816 := by
    rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  exact Thru.drop (x.short8 half ok hn f m e8 w H mp kl (by omega) (by omega) ⟨by omega, l⟩ zero)

/-- **How a tick from `Eight` ends**: `c` before it, `c'` behind it. -/
inductive Next8 (k n : Nat) (c c' : Plan.Core) : Prop
  | paused (h : Eight k n c') (same : Same c.p.ram c'.p.ram) (nine : c'.p.ram 0x09 = c.p.ram 0x09)
  /-- A step of the path: `s` at the start of his routine, `q` behind his movement. -/
  | goes (h : Eight (k + 1) (n + 1) c') (s q : Ram) (same : Same c.p.ram s) (real : Real s q c'.p.ram) (held : Held8 q c'.p.ram) (nine : c'.p.ram 0x09 = c.p.ram 0x09 + 1)
      (foot : c'.p.ram 0xB5 = 1 → Grounded c'.p.ram)
  /-- Something interrupts him: `$0E` is 9 to `$C` and `$747` = `$FF`. -/
  | hurt (herd : Herd (n + 1) (n + 1) c'.p.ram) (h : Hurt c'.p.ram)
  /-- Into a pipe or a hole. -/
  | leaves (herd : Herd (n + 1) (n + 1) c'.p.ram) (does : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6)
  /-- He takes hold of the pole, higher up than `$A2`. -/
  | grabs (herd : Herd (n + 1) (n + 1) c'.p.ram) (does : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) (high : c'.p.ram 0xCE < 0xA2)

/-- **One tick in the first eight frames.** -/
theorem Eight.next (ok : runOk = true) (hk : k < 8) (hn : n ≤ 401) {c : Plan.Core} (h : Eight k n c) (f : Fit8 c.p.ram) (mp : Mapping c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ Next8 k n c c' := by
  have lo := h.low
  have hi := h.high
  have t := late_tick (R := Turn8 n) h.entry fun d h' hf e => by
    have en := h.entry.ram
    exact body8 half ok hn h' hf (by rw [e]; exact en.two) (by rw [e]; exact en.mem) (by rw [e]; exact f) (by rw [e]; exact h.does) (by rw [e]; exact h.size)
      (by rw [e]; exact h.free) (by rw [e]; exact h.small) (by rw [e]; exact h.rested) (by rw [e]; exact h.herd) (by rw [e]; exact mp) (by rw [e]; omega) (by rw [e]; omega)
  refine ⟨t.1, fun m c' x => ?_⟩
  obtain ⟨one, y⟩ := t.2 m c' x
  have en : Entry late.Between c' := { y with ram := y.ram.1 }
  refine ⟨one, en, ?_⟩
  cases y.ram.2 with
  | paused same nine =>
    have al := (of_all same).alike
    have kc (i : UInt16) (hi : i ∈ cells) : c'.p.ram i = c.p.ram i := same i (all_cell hi)
    have p : placeR c'.p.ram = placeR c.p.ram := place_same al.2
    have dn {j : Foe} (hj : j = 0 ∨ j = 1) : Downed j c.p.ram → Downed j c'.p.ram :=
      Falling.Untouched.downed hj fun i hi => same i (foe_all i (List.mem_append_left _ hi))
    refine .paused ⟨en, h.herd.same fun i hi => same i (foe_all i hi), h.trail.paused al, ?_, (kc _ (by decide)).trans h.does, (kc _ (by decide)).trans h.free,
      (kc _ (by decide)).trans h.small, (kc _ (by decide)).trans h.size, by rw [p]; exact lo, by rw [p]; exact hi⟩ (of_all same) nine
    unfold Rested; rw [same 0x791 (all_tick (by decide))]
    exact h.rested.imp id (.imp id fun ⟨a, b, d⟩ => ⟨a, dn (.inl rfl) b, dn (.inr rfl) d⟩)
  | goes s q same real herd turn does rested free small size held l u foot =>
    exact .goes ⟨en, herd, h.trail.next same.alike real, rested, does, free, small, size, by omega, by omega⟩ s q same real held turn foot
  | hurt herd g => exact .hurt herd g
  | leaves herd does => exact .leaves herd does
  | grabs s q herd same does height at_ =>
    refine .grabs herd does ?_
    rw [height]
    rcases at_ with g | g
    · rcases u8_split (sideInput q 0xCE) 0xA2 with a | a
      · exact a
      · have := h.trail.grab same.alike g a; omega
    · exact g
end

#print axioms Eight.next
end Smb.Level.Surface.Steer
