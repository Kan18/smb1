import Smb.Level.Surface.EightFit
import Smb.Level.Surface.WideSlow
import Smb.Level.Surface.WideHalts
import Smb.Level.Surface.WideStart
import Smb.Level.Surface.PoleStart

/-!
# The first eight frames from pixel 3155's node, as a leg

`eight_leg`: from `Fitted 0 n` and the clock (`Timely`, `Tied`) to one of three ends: `Loose`, behind 8 frames that were not paused; or he took the pole on the way, above `$A2`
(`Onto`, from what is known in front of that tick, `Takes8`); or a node of `Rest`. One tick is `Fitted.tick`. The area `last` and the clock go along by `Nearing.next`; a tick that is
not paused moves `$77F`. From charge 1416 on nothing has to be known (`late_rest`), so the goombas have moved at most 400 times.

What is asked for is the map: `Maps8 X Y`, a class `Y` that a tick of these 8 frames keeps and that says `Mapping` and the pole's rows (`Shaft`); and `GrabFree`, `$747` = 0 behind a grab.

He is stopped: the leg does not go on from what `Then8.hurt` says, but from `Nearing.ends`, the frame of a small Mario short of pixel 3192.5 whatever the enemies do (`Fitted.ranged`):
it gives `Arrested`, and from there `halted_rest` waits 40 frames in the lane of `near`.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Steer (Fitted Then8 Eight)

variable {X Y Onto : Smb.Level.Cls} {k n q : Nat} {c c' : Plan.Core}

/-! ## A frame that stops him -/

theorem last_stale : (gAt last.G 0x6FF).sub (.set [0, 1, 2, 3, 0xFD, 0xFE, 0xFF]) = true := by native_decide

theorem stale_last {r : Ram} (m : last.Mem r) : stale r := by
  have h := VS.sub_sound last_stale (m.glob 0x6FF)
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
  unfold stale
  rcases h with h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem shown_d {a : HC} (h : a.D ≤ 236) : Stride.shown a = true := by
  unfold Stride.shown; generalize a.D = d at *; simp only [decide_eq_true_eq]; bv_decide

private theorem low_c {p l : UInt16} (i : 4 ≤ p - l ∧ p - l ≤ 236) (lo : 3000 ≤ p) (hi : p < 4096) : 2683 ≤ l := by bv_decide

/-- By the pole he is short of pixel 3192.5, on the screen, and the screen is far to the right: what `Nearing.ends` asks for. -/
theorem _root_.Smb.Level.Surface.Steer.Fitted.ranged (h : Fitted k n c) (hk : k ≤ 8) (m : last.Mem c.p.ram) : Ranged 1261 c.p.ram ∧ (hc c.p.ram).L < 0xFF00 := by
  have lo := h.eight.low
  have hi := h.eight.high
  have i := h.fit.inside
  have pq : 3000 ≤ Push.px c.p.ram ∧ Push.px c.p.ram < 4096 := by
    have := (c.p.ram 0x400).toNat_lt
    rw [Steer.px_place] at lo hi; omega
  have np : (hc c.p.ram).P.toNat = Push.px c.p.ram := Steer.px_at c.p.ram
  have l1 : 2683 ≤ (hc c.p.ram).L := low_c (p := (hc c.p.ram).P) i (by rw [UInt16.le_iff_toNat_le, np]; exact pq.1) (by rw [UInt16.lt_iff_toNat_lt, np]; exact pq.2)
  refine ⟨⟨⟨⟨h.fit.edge, shown_d i.2, h.fit.speed, h.fit.airy.speed, h.fit.state⟩, stale_last m⟩, h.eight.size, ?_, ?_⟩, h.fit.world⟩
  · rw [screen_left]; exact UInt16.le_iff_toNat_le.1 l1
  · have p := Soon.pace_place i h.fit.world
    omega

theorem _root_.Smb.Level.Surface.Steer.Fitted.calm (h : Fitted k n c) : Calm8 c.p.ram := ⟨h.eight.does, h.eight.free, h.eight.small⟩

/-! ## The map behind a tick -/

/-- **The map in the 8 frames**: `Y` is kept, and says what `Fitted.tick` asks for. -/
structure Maps8 (X Y : Smb.Level.Cls) : Prop where
  map : ∀ {q c}, Y q c → Mapping c.p.ram
  shaft : ∀ {q c}, Y q c → Entry late.Between c → c.p.ram 0x0E = 8 → 802176 ≤ placeR c.p.ram → Shaft c.p.ram
  next : ∀ {k n q c c'}, k < 8 → 1246 ≤ q → q < 1416 → Nearing q c → X q c → Fitted k n c → Y q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 → Y (q + 1) c'

/-- Behind a tick that leaves him in normal control he is on the screen, and by the pole. -/
theorem _root_.Smb.Level.Surface.Steer.Fitted.shown (h : Fitted k n c) (hk : k < 8) (hn : n ≤ 401) (mp : Mapping c.p.ram) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) :
    Inside c'.p.ram ∧ (hc c'.p.ram).L < 0xFF00 ∧ 793856 ≤ placeR c'.p.ram ∧ placeR c'.p.ram ≤ 812288 := by
  obtain ⟨_, en, y⟩ := (h.eight.tick hk hn h.fit mp).2 1 c' t
  have go {j m : Nat} (E : Eight j m c') (hj : j ≤ 8) (i : Inside c'.p.ram) : Inside c'.p.ram ∧ (hc c'.p.ram).L < 0xFF00 ∧ 793856 ≤ placeR c'.p.ram ∧ placeR c'.p.ram ≤ 812288 := by
    have := E.low
    have := E.high
    exact ⟨i, Steer.world_of i (by omega) (by omega), by omega, by omega⟩
  cases y with
  | paused E same _ => exact go E (by omega) (same.inside h.fit.inside)
  | goes E s p same real held _ _ =>
    have lo := E.low
    have hi := E.high
    have pq : 768768 ≤ placeR p ∧ placeR p < 1048576 := by
      obtain ⟨a, b⟩ := held.side
      have := (p 0x400).toNat_lt
      have := (c'.p.ram 0x400).toNat_lt
      rw [Steer.px_place] at lo hi ⊢; omega
    exact go E (by omega) ((h.room.step h.fit h.eight.entry.ram.mem same real held pq.1 pq.2).inside (by omega))
  | hurt _ g => exact absurd e8 g.1.ne
  | leaves _ e => rcases e with e | e <;> rw [e] at e8 <;> cases e8
  | grabs _ e _ => rcases e with e | e <;> rw [e] at e8 <;> cases e8

/-- **One tick**, with the map from `Y`. -/
theorem Maps8.tick (M : Maps8 X Y) (hk : k < 8) (hn : n ≤ 401) (lo : 1246 ≤ q) (hi : q < 1416) (N : Nearing q c) (x : X q c) (y : Y q c) (h : Fitted k n c) (t : Tick oneOne c 1 c') :
    Then8 k n c c' := by
  have mp := M.map y
  refine ((h.tick hk hn mp fun m c1 t1 e8 far => ?_).2 1 c' t).2.2
  obtain ⟨rfl, en, _⟩ := (h.eight.tick hk hn h.fit mp).2 m c1 t1
  obtain ⟨i, w, p1, p2⟩ := h.shown hk hn mp t1 e8
  have y' := M.next hk lo hi N x h y t1 e8
  obtain ⟨r1, r2⟩ := place_right i (by omega)
  have mem := en.ram.mem
  exact ⟨(M.map y').there (shown_d i.2) r2 (by rw [screen_left]; exact UInt16.lt_iff_toNat_lt.1 w) r1, M.shaft y' en e8 far, late_small mem, late_live mem, e8, (Steer.mem_dry mem).1⟩

/-! ## In front of the grab -/

/-- **Where he and the screen are in these 8 frames**: from pixel 3104.5 to 3170.5, and 8 to 232 pixels right of the screen's left edge. -/
structure Front (r : Ram) : Prop where
  low : 794752 ≤ placeR r
  high : placeR r ≤ 811648
  left : Scroll.screen r + 8 ≤ Push.px r
  right : Push.px r ≤ Scroll.screen r + 232

theorem _root_.Smb.Level.Surface.Steer.Fitted.front (h : Fitted k n c) (hk : k < 8) : Front c.p.ram := by
  have lo := h.eight.low
  have hi := h.eight.high
  have l := h.room.left
  have u := h.room.right
  have w := UInt16.lt_iff_toNat_lt.1 h.fit.world
  have pq : 3000 ≤ Push.px c.p.ram ∧ Push.px c.p.ram < 4096 := by
    have := (c.p.ram 0x400).toNat_lt
    rw [Steer.px_place] at lo hi; omega
  have np : (hc c.p.ram).P.toNat = Push.px c.p.ram := Steer.px_at c.p.ram
  have d : (hc c.p.ram).D.toNat = (65536 - (hc c.p.ram).L.toNat + (hc c.p.ram).P.toNat) % 65536 := by unfold HC.D; exact UInt16.toNat_sub _ _
  simp only [show (0xFF00 : UInt16).toNat = 65280 from rfl] at w
  have sc := screen_left c.p.ram
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **What the tick says in which he takes the pole**, `Onto` behind it. Whoever proves it has the state in front of it: his place and the screen (`Fitted.front`), and the map (`Y`). -/
def Takes8 (X Y Onto : Smb.Level.Cls) : Prop := ∀ {k n q c c'}, k < 8 → Fitted k n c → Nearing q c → X q c → Y q c → X (q + 1) c' → Tick oneOne c 1 c' → Clings (q + 1) c' →
  c'.p.ram 0xCE < 0xA2 → Onto (q + 1) c'

/-- **Behind the tick in which he takes the pole nothing has interrupted him**: `$747` = 0. `grab_free` in `EightFree` has it from the frame of `IdleRoam`. -/
def GrabFree : Prop := ∀ {q c c'}, Nearing q c → q < 1910 → Tick oneOne c 1 c' → (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) → c'.p.ram 0x747 = 0

/-! ## The leg -/

/-- What is carried: `k` frames that were not paused, the goombas after at most `n` movements. -/
structure Riding8 (X Y : Smb.Level.Cls) (N E M q k n : Nat) (c : Plan.Core) : Prop where
  fits : Fitted k n c
  timely : Timely q c
  along : X q c
  map : Y q c
  late : 1246 + k ≤ q
  room : 1015 + n ≤ q
  moves : Tied (N + k) E M q c.p.ram

/-- Where the leg starts. -/
def Starts8 (X Y : Smb.Level.Cls) (N E M q : Nat) (c : Plan.Core) : Prop := (∃ n, 1015 + n ≤ q ∧ Fitted 0 n c) ∧ Timely q c ∧ 1246 ≤ q ∧ Tied N E M q c.p.ram ∧ X q c ∧ Y q c

/-- **The first eight frames**, with what is known of him behind them. -/
theorem eight_leg_fitted (A : CarriedOn X) (Mp : Maps8 X Y) (Fr : GrabFree) (grab : Takes8 X Y Onto) (N E M : Nat) :
    Leg oneOne 1910 (Starts8 X Y N E M) fun q c => (Loose N E M q c ∧ X q c ∧ Y q c ∧ ∃ n, 1015 + n ≤ q ∧ Fitted 8 n c) ∨ (Onto q c ∧ GrippedBy 8 N E M q c.p.ram) ∨ Rest X q c := by
  let On : Smb.Level.Cls := fun q c => (Loose N E M q c ∧ X q c ∧ Y q c ∧ ∃ n, 1015 + n ≤ q ∧ Fitted 8 n c) ∨ (Onto q c ∧ GrippedBy 8 N E M q c.p.ram) ∨ Rest X q c
  let I : Smb.Level.Cls := fun q c => q < 1416 ∧ ∃ k n, k < 8 ∧ Riding8 X Y N E M q k n c
  let B : Smb.Level.Cls := fun q c => (1416 ≤ q ∧ Nearing q c) ∨ (1246 ≤ q ∧ Timely q c ∧ Arrested c ∧ X q c)
  have tail : Leg oneOne 1910 B On := (late_rest.or (halted_rest A)).mono (fun _ _ h => h) fun _ _ _ h => .inr (.inr h)
  have main : Leg oneOne 1910 I On := by
    refine Leg.comp (B := B) (Leg.of_inv I (fun _ _ h => h) (fun q c hq ⟨_, k, n, _, h⟩ => ((⟨h.timely, h.fits.calm⟩ : Nearing q c).next hq).1)
      fun q c m c' hq ⟨hi, k, n, hk, h⟩ t _ => ?_) tail
    have lo := h.late
    have rm := h.room
    have near : Nearing q c := ⟨h.timely, h.fits.calm⟩
    obtain ⟨rfl, T, sk⟩ := (near.next hq).2 m c' t
    have play := T.entry.ram.mem.base.2.1
    have x' : X (q + 1) c' := A.next h.along (by unfold Gone Leaves; rw [near.calm.engine]; decide) t
    have ph' := Area.tied last_fits near.entry near.untouched.timer near.idle near.untouched.task near.calm.timer (near.toTimely.hundred hq) h.moves t play
    have mapped (e8 : c'.p.ram 0x0E = 8) : Y (q + 1) c' := Mp.next hk (by omega) hi near h.along h.fits h.map t e8
    -- still in normal control
    have on {k' n' : Nat} (hk' : k' < 8) (R : Riding8 X Y N E M (q + 1) k' n' c') : I (q + 1) c' ∨ B (q + 1) c' ∨ On (q + 1) c' := by
      by_cases l : q + 1 < 1416
      · exact .inl ⟨l, k', n', hk', R⟩
      · exact .inr (.inl (.inl ⟨by omega, T, R.fits.calm⟩))
    cases Mp.tick hk (by omega) (by omega) hi near h.along h.map h.fits t with
    | paused f same nine =>
      exact on hk ⟨f, T, x', mapped f.eight.does, by omega, by omega, ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2)⟩
    | goes f s p same real held nine =>
      have ph' : Tied (N + (k + 1)) E M (q + 1) c'.p.ram := ph'.resolve_right fun h => Smb.Level.Pipe.up_one h.1 nine
      by_cases l : k + 1 = 8
      · obtain rfl : k = 7 := by omega
        exact .inr (.inr (.inl ⟨⟨⟨T, f.calm⟩, by omega, ph'⟩, x', mapped f.eight.does, n + 1, by omega, f⟩))
      · exact on (by omega) ⟨f, T, x', mapped f.eight.does, by omega, by omega, ph'⟩
    | hurt herd g =>
      obtain ⟨ra, w⟩ := h.fits.ranged (Nat.le_of_lt hk) near.entry.ram.mem
      have o := g.1
      unfold Hits.Out at o
      cases ((near.ends ra (by decide) w).2 1 c' t).2 with
      | free calm _ => exact absurd calm.engine g.1.ne
      | grabs on => rcases on with e | e <;> rw [e] at o <;> exact absurd o (by decide)
      | leaves e => rcases e with e | e <;> rw [e] at o <;> exact absurd o (by decide)
      | halts a => exact .inr (.inl (.inr ⟨by omega, T, a, x'⟩))
    | leaves herd e =>
      rcases e with e | e
      · exact .inr (.inr (.inr (.inr (T.sunk (by omega) (sk e)))))
      · exact .inr (.inr (.inr (.inr (T.dead (by omega) e))))
    | grabs herd on high =>
      have free : c'.p.ram 0x747 = 0 := Fr near hq t on
      exact .inr (.inr (.inr (.inl ⟨grab hk h.fits near h.along h.map x' t ⟨T, on, free⟩ high, gripped_from near hq h.moves (by omega) t play on⟩)))
  refine (main.or tail).mono (fun q c ⟨⟨n, hn, f⟩, T, lo, ph, x, y⟩ => ?_) fun _ _ _ h => h
  by_cases l : q < 1416
  · exact .inl ⟨l, 0, n, by decide, f, T, x, y, lo, hn, ph⟩
  · exact .inr (.inl ⟨by omega, T, f.calm⟩)

/-- **The first eight frames from pixel 3155's node.** -/
theorem eight_leg (A : CarriedOn X) (Mp : Maps8 X Y) (Fr : GrabFree) (grab : Takes8 X Y Onto) (N E M : Nat) :
    Leg oneOne 1910 (Starts8 X Y N E M) fun q c => (Loose N E M q c ∧ X q c) ∨ (Onto q c ∧ GrippedBy 8 N E M q c.p.ram) ∨ Rest X q c :=
  (eight_leg_fitted A Mp Fr grab N E M).mono (fun _ _ h => h) fun _ _ _ h => h.imp (fun h => ⟨h.1, h.2.1⟩) id

/-- **From small Mario's node**, for a class `Z` that says `Fitted` there: the start of `short_stretch_by`. -/
theorem eight_leg_short {Z : Smb.Level.Cls} (A : CarriedOn X) (Mp : Maps8 X Y) (Fr : GrabFree) (grab : Takes8 X Y Onto) (start : ∀ {q c}, ShortWith X q c → Z q c → Y q c ∧ ∃ n, 1015 + n ≤ q ∧ Fitted 0 n c) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => (ShortWith X q c ∧ Z q c) ∧ Tied N E M q c.p.ram) fun q c => (Loose N E M q c ∧ X q c) ∨ (Onto q c ∧ GrippedBy 8 N E M q c.p.ram) ∨ Rest X q c :=
  (eight_leg A Mp Fr grab N E M).mono (fun q c ⟨⟨s, z⟩, ph⟩ => by
    obtain ⟨lo, h⟩ := short_nearing s
    obtain ⟨y, f⟩ := start s z
    exact ⟨f, h.toTimely, lo, ph, s.2.2, y⟩) fun _ _ _ h => h

#print axioms eight_leg_fitted
#print axioms eight_leg
#print axioms eight_leg_short
end Smb.Level.Surface.Wide
