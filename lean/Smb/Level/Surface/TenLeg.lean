import Smb.Level.Surface.TenthTick
import Smb.Level.Surface.Holds
import Smb.Level.Surface.WideNode

/-!
# Small Mario's first ten moves behind pixel 3155's node, from one class

`ten_start` is `Ends.start` of `WideClose` for `Home.Hold`. All that is known of him on the way is in one class `X` that every tick keeps (`CarriedOn`):

* `Gives X F`: what `X` says in normal control. It is what `node_ten` and `Fitted10.next` ask for; no class for the map alone (`Maps8`) and no room on the screen (`Room8`) is needed;
* `Takes F`: what the tick of a grab says, as `Home.Seized`. A high grab costs 133. A low one is not before move 9 (`Eight.tick`), and then `FairHold` (`Fitted10.low`) makes it 125;
* `free`: what `P d` is behind ten moves, for every `d` from 10 on, as the exact number is not known.

`Loosed` says `9 ≤ d`. Whoever wants `10 ≤ d` in `Frees.grab` puts it into `P d`: `free` has it, and `Frees.stay` and `Frees.next` keep it.

`ten_leg`: from `Fitted10 0`, for who is at pixel 3130 or more at the node. `far_ten`: the others are short of pixel 3155 behind each of the ten moves, and cannot take the pole; that is `far_leg` with
one move more. `node_ten`: `Fitted10 0` at the node, from the classes that are carried from the exit pipe (`posed_whole`).
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Steer (Eight Fit8 Fitted10 Rove)
open Smb.Level.Surface.Soon (FairHold pace_place)
open Smb.Level.Surface.Home (Hold Kind HighGrab nearing_grab)
open Smb.Level.Surface.Grab (Grabbed)

variable {X F : Smb.Level.Cls} {P Z : Nat → Smb.Level.Cls} {N E M q k n : Nat} {c c' : Plan.Core}

/-! ## What is asked -/

/-- **What `X` says in normal control.** `F` is what is known there: of who is at pixel 3130 or further (`sure`), and from then on as long as he stays in control (`goes`); a Mario who was hit may lack it for some
frames before that. -/
structure Gives (X F : Smb.Level.Cls) : Prop where
  sure : ∀ {q c}, X q c → q < 1416 → c.p.ram 0x0E = 8 → 801280 ≤ placeR c.p.ram → F q c
  goes : ∀ {q c c'}, X q c → F q c → q < 1415 → c.p.ram 0x0E = 8 → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 → F (q + 1) c'
  /-- With room on the screen: a late Mario may stand at its edges, but nobody does who is fast enough for the ten moves. -/
  fit : ∀ {q c}, F q c → q < 1416 → c.p.ram 0x0E = 8 → 791040 ≤ placeR c.p.ram → gap c.p.ram ≤ 236 → Fit8 c.p.ram
  maps : ∀ {q c}, F q c → q < 1416 → c.p.ram 0x0E = 8 → Mapping c.p.ram
  rove : ∀ {q c}, F q c → q < 1416 → c.p.ram 0x0E = 8 → Rove c.p.ram
  herd : ∀ {q c}, F q c → q < 1416 → c.p.ram 0x0E = 8 → Herded q c
  /-- `FrontOf.Comes.brisk_far` gives it. -/
  brisk : ∀ {q c}, F q c → q < 1416 → c.p.ram 0x0E = 8 → c.p.ram 0xB5 = 1 → 805888 ≤ placeR c.p.ram → FrontOf.Brisk (footOf c.p.ram)
  /-- A frame gives him 4 pixels more room on the left at most, and a paused one none. The screen does not go back. -/
  wider : ∀ {q c c'}, X q c → F q c → q < 1415 → c.p.ram 0x0E = 8 → 791040 ≤ placeR c.p.ram → gap c.p.ram ≤ 236 → Tick oneOne c 1 c' → c'.p.ram 0x0E = 8 →
    placeR c.p.ram ≤ placeR c'.p.ram + 896 ∧ gap c'.p.ram ≤ gap c.p.ram + 4 ∧ (c'.p.ram 9 = c.p.ram 9 → gap c'.p.ram = gap c.p.ram) ∧ Scroll.screen c.p.ram ≤ Scroll.screen c'.p.ram

/-- He is in one of the ten moves: from pixel 3097.5 to 3175.5 in front of the tick. -/
def Among (r : Ram) : Prop := 792960 ≤ placeR r ∧ placeR r ≤ 812928

/-- **What the tick says in which he takes the pole.** The screen stood at pixel 2953 or more at the node, so it stands behind 2944. -/
structure Takes (F : Smb.Level.Cls) : Prop where
  /-- Above `$A2`. -/
  high : ∀ {q c c'}, q < 1416 → Among c.p.ram → 2944 ≤ Scroll.screen c.p.ram → Nearing q c → F q c → Tick oneOne c 1 c' → Clings (q + 1) c' → Grabbed 5 6 c.p.ram c'.p.ram →
    c'.p.ram 0xCE < 0xA2 → Hold 133 (q + 1) c'
  /-- From `$A2` on. -/
  low : ∀ {q c c'}, q < 1416 → Among c.p.ram → 2944 ≤ Scroll.screen c.p.ram → Nearing q c → F q c → Tick oneOne c 1 c' → Clings (q + 1) c' → Grabbed 5 6 c.p.ram c'.p.ram →
    0xA2 ≤ c'.p.ram 0xCE → Home.LowSeen c'

/-- **What is known behind the ten moves.** -/
def Freed (X : Smb.Level.Cls) (P : Nat → Smb.Level.Cls) : Prop := ∀ {d q c}, 10 ≤ d → Nearing q c → X q c → P d q c

/-! ## In front of a tick -/

private theorem shown_d {a : HC} (h : a.D ≤ 236) : Stride.shown a = true := by
  unfold Stride.shown; generalize a.D = d at *; simp only [decide_eq_true_eq]; bv_decide
private theorem low_c {p l : UInt16} (i : 4 ≤ p - l ∧ p - l ≤ 236) (lo : 3000 ≤ p) (hi : p < 4096) : 2683 ≤ l := by bv_decide

theorem among (E : Eight k n c) (hk : k ≤ 9) : Among c.p.ram := by
  have := E.low; have := E.high; unfold Among; omega

/-- `Fitted.ranged` for ten moves. -/
theorem ranged_ten (E : Eight k n c) (f : Fit8 c.p.ram) (hk : k ≤ 9) (m : last.Mem c.p.ram) : Ranged 1261 c.p.ram ∧ (hc c.p.ram).L < 0xFF00 := by
  obtain ⟨lo, hi⟩ := among E hk
  have i := f.inside
  have pq : 3000 ≤ Push.px c.p.ram ∧ Push.px c.p.ram < 4096 := by
    have := (c.p.ram 0x400).toNat_lt
    rw [Steer.px_place] at lo hi; omega
  have np : (hc c.p.ram).P.toNat = Push.px c.p.ram := Steer.px_at c.p.ram
  have l1 : 2683 ≤ (hc c.p.ram).L := low_c (p := (hc c.p.ram).P) i (by rw [UInt16.le_iff_toNat_le, np]; exact pq.1) (by rw [UInt16.lt_iff_toNat_lt, np]; exact pq.2)
  refine ⟨⟨⟨⟨f.edge, shown_d i.2, f.speed, f.airy.speed, f.state⟩, stale_last m⟩, E.size, ?_, ?_⟩, f.world⟩
  · rw [screen_left]; exact UInt16.le_iff_toNat_le.1 l1
  · have p := pace_place i f.world
    omega

/-- **Behind ten moves or more.** -/
theorem loosed_ten (h : Nearing q c) (lo : 1254 ≤ q) (t : Tied (N + 10) E M q c.p.ram) (p : ∀ d, 10 ≤ d → P d q c) : Loosed P N E M q c := by
  obtain ⟨n, n1, n2, n3, n4⟩ := t
  exact ⟨h, lo, n - N, by omega, by omega, by rw [show N + (n - N) = n by omega]; exact n3, by omega, p _ (by omega)⟩

/-! ## The grab -/

/-- **The tick of a grab in one of the ten moves.** -/
theorem Takes.took (G : Gives X F) (Tk : Takes F) (hk : k ≤ 9) (hn : n ≤ 401) (hq : q < 1910) (early : q < 1416) (h : Fitted10 k n c) (seen : 2944 ≤ Scroll.screen c.p.ram) (near : Nearing q c) (x : F q c)
    (ph : Tied (N + k) E M q c.p.ram) (t : Tick oneOne c 1 c') (C : Clings (q + 1) c') (play : c'.p.ram 0x772 = 3) : ∃ j, Hold j (q + 1) c' ∧ Took j N E M (q + 1) c'.p.ram := by
  have a := among h.eight hk
  have g := nearing_grab near t C
  rcases u8_split (c'.p.ram 0xCE) 0xA2 with l | l
  · exact ⟨133, Tk.high early a seen near x t C g l, (gripped_from (w := 8) near hq ph (by omega) t play C.on).took (by decide)⟩
  -- not in the first eight
  have late : 8 ≤ k := by
    refine Nat.le_of_not_lt fun small => ?_
    cases ((h.eight.tick small hn h.fit (G.maps x early near.calm.engine)).2 1 c' t).2.2 with
    | paused e _ _ => rcases C.on with o | o <;> rw [e.does] at o <;> cases o
    | goes e _ _ _ _ _ _ _ => rcases C.on with o | o <;> rw [e.does] at o <;> cases o
    | hurt _ e =>
      have o := e.1
      unfold Hits.Out at o
      rcases C.on with e | e <;> rw [e] at o <;> exact absurd o (by decide)
    | leaves _ e => rcases C.on with o | o <;> rw [o] at e <;> exact absurd e (by decide)
    | grabs _ _ high => exact u8_absurd high l
  exact ⟨125, (Kind.seenFair (Tk.low early a seen near x t C g l) ((h.low hk hn t C.on).resolve_left fun k => u8_absurd k l)).hold,
    (gripped_from (w := 0) near hq ph (by omega) t play C.on).took (by decide)⟩

/-! ## The leg -/

/-- What is carried: `k` moves, the goombas after at most `n` movements. -/
structure Riding10 (X F : Smb.Level.Cls) (N E M q k n : Nat) (c : Plan.Core) : Prop where
  fits : Fitted10 k n c
  timely : Timely q c
  along : X q c
  fine : q < 1416 → F q c
  late : 1246 + k ≤ q
  room : 1015 + n ≤ q
  moves : Tied (N + k) E M q c.p.ram
  wide : gap c.p.ram ≤ 177 + 4 * k
  seen : 2944 ≤ Scroll.screen c.p.ram

theorem Riding10.near (h : Riding10 X F N E M q k n c) : Nearing q c := ⟨h.timely, h.fits.eight.does, h.fits.eight.free, h.fits.eight.small⟩

/-- **The first ten moves**, from pixel 3130 on. -/
theorem ten_leg (A : CarriedOn X) (G : Gives X F) (Tk : Takes F) (free : Freed X P) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => ∃ n, Riding10 X F N E M q 0 n c)
      fun q c => Loosed P N E M q c ∨ (∃ k, Hold k q c ∧ Took k N E M q c.p.ram) ∨ Rest X q c := by
  let On : Smb.Level.Cls := fun q c => Loosed P N E M q c ∨ (∃ k, Hold k q c ∧ Took k N E M q c.p.ram) ∨ Rest X q c
  let I : Smb.Level.Cls := fun q c => q < 1416 ∧ ∃ k n, k ≤ 9 ∧ Riding10 X F N E M q k n c
  let B : Smb.Level.Cls := fun q c => (1416 ≤ q ∧ Nearing q c) ∨ (1246 ≤ q ∧ Timely q c ∧ Arrested c ∧ X q c)
  have tail : Leg oneOne 1910 B On := (late_rest.or (halted_rest A)).mono (fun _ _ h => h) fun _ _ _ h => .inr (.inr h)
  have main : Leg oneOne 1910 I On := by
    refine Leg.comp (B := B) (Leg.of_inv I (fun _ _ h => h) (fun q c hq ⟨_, k, n, _, h⟩ => (h.near.next hq).1) fun q c m c' hq ⟨hi, k, n, hk, h⟩ t _ => ?_) tail
    have lo := h.late
    have rm := h.room
    have near := h.near
    have e8 := near.calm.engine
    obtain ⟨rfl, T, sk⟩ := (near.next hq).2 m c' t
    have play := T.entry.ram.mem.base.2.1
    have x' : X (q + 1) c' := A.next h.along (by unfold Gone Leaves; rw [e8]; decide) t
    have ph' := Area.tied last_fits near.entry near.untouched.timer near.idle near.untouched.task near.calm.timer (near.toTimely.hundred hq) h.moves t play
    obtain ⟨ra, w⟩ := ranged_ten h.fits.eight h.fits.fit hk near.entry.ram.mem
    -- still under control
    have b := among h.fits.eight hk
    have g := h.wide
    have on {k' n' : Nat} (calm : Calm8 c'.p.ram) (hk' : k' ≤ 9) (R : Riding10 X F N E M (q + 1) k' n' c') : I (q + 1) c' ∨ B (q + 1) c' ∨ On (q + 1) c' := by
      by_cases l : q + 1 < 1416
      · exact .inl ⟨l, k', n', hk', R⟩
      · exact .inr (.inl (.inl ⟨by omega, T, calm⟩))
    cases ((near.ends ra (by decide) w).2 1 c' t).2 with
    | free calm _ =>
      by_cases l15 : q + 1 = 1416
      · exact .inr (.inl (.inl ⟨by omega, T, calm⟩))
      obtain ⟨w1, w2, w3, w4⟩ := G.wider h.along (h.fine hi) (by omega) e8 (by unfold Among at b; omega) (by omega) t calm.engine
      have fn' : F (q + 1) c' := G.goes h.along (h.fine hi) (by omega) e8 t calm.engine
      have f' := G.fit fn' (by omega) calm.engine (by unfold Among at b; omega) (by omega)
      rcases h.fits.next hk (by omega) (G.maps (h.fine hi) hi e8) (G.brisk (h.fine hi) hi e8) t calm.engine f' (fun _ => G.rove fn' (by omega) calm.engine) with ⟨f, nine⟩ | ⟨f, nine⟩
      · exact on calm hk ⟨f, T, x', fun _ => fn', by omega, by omega, ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2), by rw [w3 nine]; exact g, Nat.le_trans h.seen w4⟩
      have ph' : Tied (N + (k + 1)) E M (q + 1) c'.p.ram := ph'.resolve_right fun h => Smb.Level.Pipe.up_one h.1 nine
      by_cases l : k + 1 = 10
      · obtain rfl : k = 9 := by omega
        have nr : Nearing (q + 1) c' := ⟨T, calm⟩
        exact .inr (.inr (.inl (loosed_ten nr (by omega) ph' fun d hd => free hd nr x')))
      · exact on calm (by omega) ⟨f, T, x', fun _ => fn', by omega, by omega, ph', by omega, Nat.le_trans h.seen w4⟩
    | grabs o => exact .inr (.inr (.inr (.inl (Tk.took G hk (by omega) hq hi h.fits h.seen near (h.fine hi) h.moves t ⟨T, o, grab_free near hq t o⟩ play))))
    | leaves e =>
      rcases e with e | e
      · exact .inr (.inr (.inr (.inr (T.sunk (by omega) (sk e)))))
      · exact .inr (.inr (.inr (.inr (T.dead (by omega) e))))
    | halts a => exact .inr (.inl (.inr ⟨by omega, T, a, x'⟩))
  refine (main.or tail).mono (fun q c ⟨n, h⟩ => ?_) fun _ _ _ h => h
  by_cases l : q < 1416
  · exact .inl ⟨l, 0, n, by decide, h⟩
  · exact .inr (.inl ⟨by omega, h.near⟩)

/-! ## Far back -/

/-- `Slower` from below pixel 3130: short of pixel 3155 behind the tenth move too. -/
def Slower10 (n : Nat) (_ : Smb.Bound.Opening33.X) (p : Nat) : Prop := 1262 ≤ n ∧ p < 801280 + 640 * (n - 1262)

theorem slower_ten : Runner 3155 1272 Slower10 where
  move {n x p x' p'} hn h s := by
    obtain ⟨d, _, hp, hd⟩ := s.succ
    obtain ⟨a, b⟩ := h
    exact ⟨by omega, by omega⟩
  short _ h := by obtain ⟨a, b⟩ := h; omega
  slow h := by obtain ⟨a, b⟩ := h; omega

/-- `stopped_rest`, for `j` = 10 too. -/
theorem stopped_ten (A : CarriedOn X) (j : Nat) (hj : j ≤ 10) :
    Leg oneOne 1910 (fun q c => 1246 ≤ q ∧ 1246 + j ≤ q ∧ Timely q c ∧ Stage Never (1262 + j) c ∧ ¬ Down c.p.ram ∧ X q c ∧ 38793 + 23 * j ≤ left c.p.ram + 24 * q) (Rest X) := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, _, hq, t, s, dn, x, b⟩
  have a := t.clock
  refine (onward_never walk_checks near_checks A (c₀.p.ram 0x762) 1910 q₀ (1262 + j) (9624 - left c₀.p.ram) (by omega) (by omega)).mono (fun _ _ h => h)
    (fun q c hq ⟨k, h1, h2, p, y⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, dn, ⟨⟨t.untouched.timer, t.untouched.task, by omega⟩, t.up, rfl, t.untouched⟩, x⟩
  have l := p.ticking.left
  rcases y with ⟨e, s, dn, y⟩ | f | f
  · exact ⟨.late, s.near.1, s.near.2, by omega, p.pole, p.up, dn, y, s.timer, by omega, by omega, s.hither dn (by decide)⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact sink_node (f.sinking p (by omega)) p.ticking.timer (by omega) (by omega)

/-- **Below pixel 3130** he does not get to the pole in ten moves. -/
theorem far_ten (A : CarriedOn X) (free : Freed X P) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => ShortWith X q c ∧ pace c.p.ram < 801280 ∧ Tied N E M q c.p.ram) fun q c => Loosed P N E M q c ∨ Rest X q c := by
  have K1 := walk_checks
  have K2 := near_checks
  let I : Smb.Level.Cls := fun q c => ∃ k, k < 10 ∧ 1246 + k ≤ q ∧ Stage Slower10 (1262 + k) c ∧ Calm8 c.p.ram ∧ Untouched c.p.ram ∧ c.p.ram 0x759 = 0 ∧ 10000 ≤ left c.p.ram + q ∧
    38793 + 23 * k ≤ left c.p.ram + 24 * q ∧ Tied (N + k) E M q c.p.ram ∧ X q c
  let B : Smb.Level.Cls := fun q c => ∃ j, j ≤ 10 ∧ 1246 ≤ q ∧ 1246 + j ≤ q ∧ Timely q c ∧ Stage Never (1262 + j) c ∧ ¬ Down c.p.ram ∧ X q c ∧ 38793 + 23 * j ≤ left c.p.ram + 24 * q
  have tail : Leg oneOne 1910 B (Rest X) := by
    rintro q₀ c₀ ⟨j, hj, h⟩
    exact stopped_ten A j hj q₀ c₀ h
  refine Leg.comp (B := B) (E := fun q c => Loosed P N E M q c ∨ Rest X q c) ?_ (tail.mono (fun _ _ h => h) fun _ _ _ h => .inr h)
  refine Leg.of_inv I (fun q c ⟨s, p, ph⟩ => ?_) (fun q c _ ⟨k, hk, _, s, ca, _⟩ => ?_) fun q c m c' lt ⟨k, hk, hq, s, ca, u, up, l, v, ph, x⟩ t _ => ?_
  · obtain ⟨lo, h⟩ := short_nearing s
    refine ⟨0, by decide, lo, s.2.1.swap fun _ _ => ⟨Nat.le_refl _, by omega⟩, h.calm, h.untouched, h.up, h.clock, h.units, ph, s.2.2⟩
  · exact (s.next K1 K2 slower_ten (by decide) (by omega) (by rintro (e | e) <;> rw [ca.engine] at e <;> cases e)).1
  have d : ¬ Down c.p.ram := by rintro (e | e) <;> rw [ca.engine] at e <;> cases e
  have N0 : Nearing q c := ⟨stage_timely s u up l (by omega), ca⟩
  obtain ⟨_, T, sk⟩ := (N0.next (by omega)).2 m c' t
  obtain ⟨rfl, y⟩ := (s.next K1 K2 slower_ten (by decide) (by omega) d).2 m c' t
  have play := T.entry.ram.mem.base.2.1
  have runs := (Area.clock_runs last_fits N0.entry u.timer u.task (by rw [ca.engine]; decide) (tick_of main_spec t) play).2.2.2
  have v' : 38793 + 23 * (k + 1) ≤ left c'.p.ram + 24 * (q + 1) := by unfold Play.left at v ⊢; omega
  have x' : X (q + 1) c' := A.next x (by unfold Gone Leaves; rw [ca.engine]; decide) t
  have ph' := Area.tied last_fits N0.entry u.timer N0.idle u.task ca.timer (N0.toTimely.hundred (by omega)) ph t play
  obtain ⟨_, _, z6⟩ := s.size walk_sizes near_sizes K1 K2 slower_ten (by decide) (by omega) ca.engine ca.small t
  rcases y with ⟨d', s'⟩ | f | f
  · by_cases e8 : c'.p.ram 0x0E = 8
    · have ca' : Calm8 c'.p.ram := ⟨e8, s'.timer e8, z6.resolve_right (by rw [e8]; decide)⟩
      rcases s.turn K1 K2 slower_ten (by decide) (by omega) ca.engine t with ⟨h9, _⟩ | ⟨h9, _⟩
      · exact .inl ⟨k, hk, by omega, s.paused K1 K2 slower_ten (by decide) (by omega) ca.engine t h9, ca', T.untouched, T.up, T.clock, by omega,
          ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2), x'⟩
      have ph' : Tied (N + (k + 1)) E M (q + 1) c'.p.ram := ph'.resolve_right fun h => Smb.Level.Pipe.up_one h.1 h9
      by_cases last : k + 1 = 10
      · obtain rfl : k = 9 := by omega
        have near : Nearing (q + 1) c' := ⟨T, ca'⟩
        exact .inr (.inr (.inl (loosed_ten near (by omega) ph' fun d hd => free hd near x')))
      · exact .inl ⟨k + 1, by omega, by omega, s', ca', T.untouched, T.up, T.clock, v', ph', x'⟩
    · exact .inr (.inl ⟨k + 1, by omega, by omega, by omega, T, s'.stopped e8, d', x', v'⟩)
  · exact .inr (.inr (.inr (T.dead (by omega) f.engine)))
  · exact .inr (.inr (.inr (T.sunk (by omega) (sk f.engine))))

/-! ## The start -/

/-- **`Fitted10 0` at the node**, from pixel 3130 on. `C` is `posed_whole`; `room` is `Screened.right`. -/
theorem node_ten (G : Gives X F) (C : Carry Z fun r => Posed r ∧ Opened r) (room : ∀ {q c}, Z 231 q c → gap c.p.ram ≤ 177) (h : ShortAt X (Under Z) q c)
    (fast : 801280 ≤ pace c.p.ram) (hq : q < 1416) : ∃ n, 1015 + n ≤ q ∧ Fitted10 0 n c ∧ gap c.p.ram ≤ 177 ∧ 2944 ≤ Scroll.screen c.p.ram ∧ F q c := by
  have at_ : AtPole c := h.2.1
  have x := h.1.2.2
  obtain ⟨K, z⟩ := ShortAt.known (C.weaken fun _ => And.left) h fast hq
  have ca := (short_nearing h.1).2.calm
  have g := room z
  have scr : Scroll.screen c.p.ram < 3155 := by
    have := screen_pace c.p.ram; have := at_.place; omega
  have world : (hc c.p.ram).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; exact Nat.lt_trans scr (by decide))
  have e := pace_place K.posed.inside world
  have fn : F q c := G.sure x hq ca.engine (by omega)
  have f := G.fit fn hq ca.engine (by omega) (by omega)
  have S := K.sound
  obtain ⟨n, _, R⟩ := (G.herd fn hq ca.engine).resolve_right (by omega)
  have p := at_.place
  have begins (one : c.p.ram 0xB5 = 1) : placeR c.p.ram < 802048 ∨ Soon.From (footOf c.p.ram) := by
    rcases (by omega : placeR c.p.ram < 802048 ∨ 802048 ≤ placeR c.p.ram) with l | l
    · exact .inl l
    · exact (K.posed.flat (by omega)).begins one at_ f.airy f.inside f.world
  exact ⟨n, R.clock, .start ⟨R.entry, R.herd, Steer.Trail.start ⟨by omega, fun one => (begins one).imp (fun l => by omega) id⟩, S.quiet, ca.engine, ca.timer, ca.small,
    S.play.size, by omega, by omega⟩ f (by omega) begins, g, by have := place_gap (r := c.p.ram) (by omega) (UInt16.lt_trans world (by decide)); have := screen_left c.p.ram; omega, fn⟩

/-- **The first ten moves of small Mario behind the node**: `Ends.start`. `C` is `posed_whole`. -/
theorem ten_start (A : CarriedOn X) (G : Gives X F) (Tk : Takes F) (free : Freed X P) (C : Carry Z fun r => Posed r ∧ Opened r)
    (room : ∀ {q c}, Z 231 q c → gap c.p.ram ≤ 177) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => (ShortAt X (Under Z) q c ∧ q ≤ 1282) ∧ Tied N E M q c.p.ram)
      fun q c => Loosed P N E M q c ∨ (∃ k, Hold k q c ∧ Took k N E M q c.p.ram) ∨ Rest X q c := by
  rintro q₀ c₀ ⟨⟨s, hq⟩, ph⟩
  rcases Nat.lt_or_ge (pace c₀.p.ram) 801280 with l | l
  · exact (far_ten A free N E M).mono (fun _ _ h => h) (fun _ _ _ h => h.imp id .inr) q₀ c₀ ⟨s.1, l, ph⟩
  · obtain ⟨n, hn, f, g, sc, fn⟩ := node_ten G C room s l (by omega)
    obtain ⟨lo, h⟩ := short_nearing s.1
    exact ten_leg A G Tk free N E M q₀ c₀ ⟨n, f, h.toTimely, s.1.2.2, fun _ => fn, lo, hn, ph, by omega, sc⟩

/-- It fits. -/
example (A : CarriedOn X) (G : Gives X F) (Tk : Takes F) (free : Freed X P) := ten_start A G Tk free posed_whole fun h => h.screened.1.right

#print axioms ten_leg
#print axioms far_ten
#print axioms ten_start
end Smb.Level.Surface.Wide
