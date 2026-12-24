import Smb.Exec.PoleSoonTenA
import Smb.Exec.PoleSoonTenB
import Smb.Exec.PoleSoonTenC
import Smb.Level.Surface.NinthLow
import Smb.Level.Surface.PoleFront

/-!
# The low grabs of the first ten runs

`ram_fair_ten`: from below pixel 3153 (`placeR` < 807168) every low grab in one of the first ten runs leaves `FairHold`, if he comes down beside the block as `FrontOf.Brisk` says, in every run
before the grab's. The search is `Smb.Exec.PoleSoonFall`. `ram_fair` (the ninth run, from below pixel 3152.7) does without `Brisk`.

`Forth` is `Goes` without `idle`: every `Frame` moves him. `Met s f`: the search's state `f` is what he is in, and in the block's row `f.k` bounds the movements down to the floor.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Exec.PoleSoon (HS FS need drop succ over aloft after enter fewer fallMoves inFall rows startRows startsAt fallPlaces fallLo fallWide fallLayers fallStep fallOk nearer
  fair unfair mark ten_a ten_b ten_c)
open Smb.Exec.PoleRight (cells keys)
open Smb.Exec.PoleBase (sv base beside bools Way Mode risesOn)
open Smb.Bound.Opening33 (X stopped readX)
open Smb.Level.Surface.FrontOf (Front Brisk Low quick quick_next treads_height Comes5)

/-! ## The layers -/

@[irreducible] def LT (a b : Int) : List ByteArray := fallLayers tt rk 10 a b

structure Tenth (a b : Int) : Prop where
  start : ∀ q ∈ fallPlaces a b, ∀ s ∈ startsAt q, drop nearer 10 s.s = true ∨ inFall rk ((LT a b)[10]!) s = true
  step : ∀ r, r < 10 → fallStep tt rk r ((LT a b)[r + 1]!) ((LT a b)[r]!) = true

theorem tenth {a b : Int} (ok : fallOk 10 a b = true) : Tenth a b := by
  have k : ((fallPlaces a b).all (fun q => (startsAt q).all fun s => drop nearer 10 s.s || inFall rk ((LT a b)[10]!) s) &&
      (List.range 10).all fun r => fallStep tt rk r ((LT a b)[r + 1]!) ((LT a b)[r]!)) = true := by unfold LT tt rk; exact ok
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.mem_range] at k
  exact ⟨k.1, k.2⟩

theorem mem_fallPlaces {a b q : Int} (h : a ≤ q) (k : q < b) : q ∈ fallPlaces a b :=
  List.mem_map.2 ⟨(q - a).toNat, List.mem_range.2 (by omega), by omega⟩

/-- Only in the block's row is there a count. -/
def Counts (f : FS) : Prop := f.s.mode ≠ some .falls → f.k = 0

theorem fall_facts {r : Nat} {h h' : ByteArray} (ok : fallStep tt rk r h h' = true) {f : FS} (i : inFall rk h f = true) (kx : f.s.x ∈ keys) (z : Counts f) :
    unfair tt f.s = false ∧ ∀ u ∈ fallMoves tt f, drop nearer r u.s = true ∨ inFall rk h' u = true := by
  have i' := i
  unfold inFall at i'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at i'
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, _⟩ := i'
  obtain ⟨⟨q, x, m, t⟩, k⟩ := f
  simp only at a b c d kx
  have row : (m, k) ∈ rows := by
    by_cases e : m = some .falls
    · subst e
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · obtain rfl : k = 0 := z e
      cases m with
      | none => decide
      | some m => cases m <;> first | decide | exact absurd rfl e
  have ht : t ∈ Exec.PoleSoon.hits := by
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases this with e | e | e | e | e <;> rw [e] <;> decide
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ok q (mem_fallPlaces a b)) x kx) (m, k) row) t ht
  simp only [i, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at this
  exact this

/-! ## The steps -/

/-- **One movement**: `Goes` without `idle`. -/
inductive Forth (s s' : Spot) : Prop
  | mk {y : X} {m : Int} {b : AirS} : Presses s.foot s.hit y m b → Lands y m b s'.foot → Falls s.foot b s'.foot → Topped s'.foot →
      (b.p < 0xA500 → s'.foot.p = m) →
      (0xA500 ≤ b.p → 3136 ≤ m / 256 → m / 256 < 3200 → (s'.hit &&& 3).toNat =
        mark (m / 256) (decide (0xA800 ≤ b.p)) (decide (b.p < 0xB000)) (decide (0x8000 ≤ b.w)) (rightOf y)) → Forth s s'

theorem Forth.goes {s s' : Spot} (h : Forth s s') : Goes s s' := by
  cases h with
  | mk a b c d e f => exact .step a b c d e f

structure Met (s : Spot) (f : FS) : Prop where
  sees : Sees s.foot s.hit f.s
  zero : Counts f
  count : f.s.mode = some .falls → quick f.k s.foot.air

theorem quick_more {n : Nat} : ∀ {a : AirS}, quick n a → quick (n + 1) a := by
  induction n with
  | zero => exact fun h => .inl h
  | succ n ih => exact fun h => h.imp id ih
theorem quick_mono {n k : Nat} {a : AirS} (h : n ≤ k) (q : quick n a) : quick k a := by
  induction h with
  | refl => exact q
  | step _ ih => exact quick_more ih

theorem moves_succ {t : Exec.PoleSoon.Tabs} {f u : FS} (h : u ∈ fallMoves t f) : u.s ∈ succ t f.s := by
  unfold fallMoves at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨o, ho, rfl⟩⟩))
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
    have : ∃ o ∈ bools, after f.s w o = u.s := by
      unfold Exec.PoleSoon.landed at h
      split at h
      · exact absurd h List.not_mem_nil
      split at h
      · split at h
        · exact absurd h List.not_mem_nil
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h; exact ⟨o, ho, rfl⟩
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h; exact ⟨o, ho, rfl⟩
    obtain ⟨o, ho, e⟩ := this
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨o, ho, e⟩⟩))

/-- Before a movement that leaves him at `$A5` or lower he is not past pixel 3162. -/
theorem front_before {c : Foot} (ft : Front c) (l : Level c) (near : c.p / 16 < 50896) {y : X} {m : Int} {b : AirS} (mv : Round.Treads c y m b) (low : 0xA500 ≤ b.p) :
    c.p < 809472 ∧ (c.air.p < 0xA500 → c.p < 807936) := by
  have side : c.air.p < 0xA500 → c.p < 807936 := fun h => by
    have := (l.moved mv.moved).1 h low
    unfold beside at this
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega
  refine ⟨?_, side⟩
  by_cases s : c.p < 807936
  · omega
  rcases u16_split c.air.p 0xA500 with h | h
  · exact absurd (side h) s
  · cases ft (by omega) h <;> omega

theorem front_step {s s' : Spot} (fr : From s.foot) (ft : Front s.foot) (br : Brisk s.foot) (near : s.foot.p / 16 < 50896) (g : Forth s s') : Front s'.foot := by
  cases g with
  | @mk y m b mv ld f top place mk =>
    rcases u16_split b.p 0xA500 with hb | low
    · exact fun _ h => (u16_absurd (ld.high hb).1 h).elim
    · by_cases n1 : 802816 ≤ m
      · exact (ft.next fr.inv.1 fr.inv.2 br (front_before ft fr.inv.2 near mv.treads low).1 mv.treads ld n1 low).1
      · intro p; have := (ld.far low).1; omega

/-- **A movement is one of the search's**, or it ends far from the pole. -/
theorem met_next {s s' : Spot} {f : FS} (fr : From s.foot) (ft : Front s.foot) (br : Brisk s.foot) (me : Met s f) (near : f.s.q < 50896) (g : Forth s s') :
    s'.foot.p / 16 < 50200 ∨ ∃ u ∈ fallMoves tt f, Met s' u := by
  have ok := fr.inv.1.1
  have l := fr.inv.2
  obtain ⟨se, zero, count⟩ := me
  obtain ⟨h, k⟩ := f
  simp only at se count near
  cases g with
  | @mk y m b mv ld fl top place mk =>
    obtain ⟨ran, em⟩ := Round.treads_ran ok mv.treads
    have vs := sv_small ran.speed
    have hq := se.q
    rcases u16_split b.p 0xA500 with hb | low5
    · right
      obtain ⟨a5, hv⟩ := ld.high hb
      obtain ⟨stop, hs, ev⟩ := cut (o := false) (by simpa using hv)
      refine ⟨⟨aloft h (cells (ofX y)) stop, 0⟩, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, over_at ok l se mv hb, List.mem_map.2 ⟨stop, hs, rfl⟩⟩),
        ⟨?_, ?_, a5, .inl rfl⟩, fun _ => rfl, fun e => by cases e⟩
      · show h.q + sv y.v = s'.foot.p / 16
        rw [place hb]; omega
      · show Exec.Launch.stoppedL (cells (ofX y)) (if stop then 0 else y.v) = _
        have ev : s'.foot.x.v = if stop then 0 else y.v := by simpa using ev
        rw [← ev, ld.speeds]; rfl
    · obtain ⟨d1, d2, _⟩ := ld.far low5
      by_cases n1 : 3136 ≤ m / 256
      · right
        have hi := front_before ft l (by omega) mv.treads low5
        have m0 := (ft.next fr.inv.1 l br hi.1 mv.treads ld (by omega) low5).2.1
        have n2 : m / 256 < 3200 := by omega
        obtain ⟨w, mem, fits⟩ := ways_at ok l se mv low5
        obtain ⟨t, is, _, tn⟩ := lands_is ld fits low5
        have pl := ld.near low5 n1 n2
        have mk := mk low5 n1 n2
        have et := tn n1 n2
        have rise : risesOn (m / 256) true = true := by unfold risesOn; simp; omega
        have et' : t = w.to := by rw [et, rise]; simp
        rw [← fits.1, ← fits.2.1, ← fits.2.2.1] at pl mk
        generalize ho : base (m / 256) w.low w.feet w.up y.v (rightOf y) = o at pl
        obtain ⟨pp, pv⟩ := pl
        obtain ⟨stop, hs, ev⟩ := cut pv
        have e1 : h.q + sv (cells (ofX y)).v = m / 16 := by show h.q + sv y.v = _; omega
        have e2 : m / 16 / 16 = m / 256 := by omega
        have eu : after h (cells (ofX y), w) stop = ⟨m / 16 + 16 * o.1, Exec.Launch.stoppedL (cells (ofX y)) s'.foot.x.v, some t, (s'.hit &&& 3).toNat⟩ := by
          unfold after
          simp only [e1, e2]
          show (⟨m / 16 + 16 * (base (m / 256) w.low w.feet w.up y.v (rightOf y)).1,
            Exec.Launch.stoppedL (cells (ofX y)) (if (base (m / 256) w.low w.feet w.up y.v (rightOf y)).2 || stop then 0 else y.v),
            some (if w.up && !risesOn (m / 256) true then .falls else w.to), mark (m / 256) w.low w.feet w.up (rightOf y)⟩ : HS) = _
          rw [ho, ← ev, ← et, ← mk]
        have sees : Sees s'.foot s'.hit (after h (cells (ofX y), w) stop) := by
          rw [eu]
          refine ⟨?_, ?_, is, .inr rfl⟩
          · show m / 16 + 16 * o.1 = s'.foot.p / 16
            omega
          · show Exec.Launch.stoppedL (cells (ofX y)) s'.foot.x.v = cells (ofX s'.foot.x)
            rw [ld.speeds]; rfl
        have mode : (after h (cells (ofX y), w) stop).mode = some w.to := by rw [eu, ← et']
        have bump : (w.up && !risesOn ((h.q + sv (cells (ofX y)).v) / 16) true) = false := by rw [e1, e2, rise]; simp
        have into {k' : Nat} (hu : (⟨after h (cells (ofX y), w) stop, k'⟩ : FS) ∈ Exec.PoleSoon.landed ⟨h, k⟩ (cells (ofX y), w)) (z : w.to ≠ .falls → k' = 0)
            (c : w.to = .falls → quick k' s'.foot.air) : ∃ u ∈ fallMoves tt ⟨h, k⟩, Met s' u :=
          ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem, hu⟩), sees, fun e => z fun q => e (by rw [mode, q]), fun e => c (by rw [mode] at e; exact Option.some.inj e)⟩
        by_cases ef : w.to = .falls
        · -- in the block's row
          have fb : b.p < 0xB000 ∧ b.w < 0x8000 := by have := fits.2.2.2; rw [ef] at this; exact this
          have air := (ld.sinks low5 fb.1 fb.2).2
          have hd (j : Nat) (e : fewer ⟨h, k⟩ = some j) (q : quick j b) : ∃ u ∈ fallMoves tt ⟨h, k⟩, Met s' u := by
            refine into (k' := j) ?_ (fun n => absurd ef n) fun _ => by rw [air]; exact q
            unfold Exec.PoleSoon.landed
            simp only [bump, ef, e, Bool.false_eq_true, ite_false, ite_true]
            exact List.mem_map.2 ⟨stop, hs, rfl⟩
          cases (treads_height fr.inv.1 l mv.treads low5).1 with
          | floor p => exact (u16_absurd fb.1 p).elim
          | rises _ w' _ => exact (u16_absurd fb.2 w').elim
          | second _ w' _ => exact (u16_absurd fb.2 w').elim
          | falls p w' st cw cp e =>
            rcases u16_split s.foot.air.p 0xA500 with a5 | a5
            · -- from above
              obtain ⟨n, qn, o⟩ := br.enters (hi.2 a5) st cw a5 (by rw [← e]; exact low5)
              obtain ⟨j, hj, qj⟩ := quick_next qn (by rw [← e]; exact p)
              obtain rfl : j = n := by omega
              have ne : h.mode ≠ some .falls := fun q => by
                have := se.row; rw [q] at this; exact u16_absurd a5 this.2.1
              have xv : h.x.v = s.foot.x.v := by rw [se.x]; rfl
              refine hd (enter h.x.v) ?_ (quick_mono ?_ (by rw [e]; exact qj))
              · unfold fewer; simp only
              · unfold enter; rw [xv]; split <;> omega
            · have m1 : h.mode = some .falls := by
                have r := se.row
                obtain ⟨⟨h1, h2, h3⟩, H2, H3⟩ := heights
                cases hm : h.mode with
                | none => rw [hm] at r; exact (u16_absurd r a5).elim
                | some t0 =>
                  rw [hm] at r
                  cases t0 with
                  | floor => exact absurd r.1 st
                  | falls => rfl
                  | f1 => rw [r.2] at cw; exact (u16_absurd cw h3).elim
                  | f2 => exact (u16_absurd cw (H2 _ r.2).2.2.1).elim
                  | s1 => exact (u16_absurd cw (H3 _ r.2).1.2.2).elim
                  | s2 => obtain ⟨z, hz, h2⟩ := r.2; exact (u16_absurd cw ((H3 z hz).2 _ h2).2.2.1).elim
              obtain ⟨j, hj, qj⟩ := quick_next (count m1) (by rw [← e]; exact p)
              refine hd j ?_ (by rw [e]; exact qj)
              unfold fewer; simp only [m1]; rw [ite_eq_right (by omega)]; congr 1; omega
        · refine into (k' := 0) ?_ (fun _ => rfl) fun q => absurd q ef
          unfold Exec.PoleSoon.landed
          simp only [bump, ef, Bool.false_eq_true, ite_false]
          exact List.mem_map.2 ⟨stop, hs, rfl⟩
      · left; omega

/-! ## To the paths -/

/-- **Every low grab in one of the next `r` movements is `fair`**, if he is `Brisk` before each movement that is not the grab's, from pixel 3148 on (805888): further left
ten movements do not take him to the pole. -/
def Fairly : Nat → Spot → Prop
  | 0, _ => True
  | r + 1, s => (∀ y m b, Presses s.foot s.hit y m b → LowHold m b → fair (m / 16) (stopped y y.v).md (cells (ofX y)).xa = true) ∧
      ((805888 ≤ s.foot.p → Brisk s.foot) → ∀ s', Forth s s' → Fairly r s')

theorem Clear.fairly {r : Nat} : ∀ {s : Spot}, Clear r s → Fairly r s := by
  induction r with
  | zero => exact fun _ => trivial
  | succ r ih => exact fun c => ⟨fun y m b mv g => absurd g (c.1 y m b mv), fun _ s' g => ih (c.2 s' g.goes)⟩

/-- `nearer_clear`, one movement more. -/
theorem nearer_ten {r : Nat} (hr : r ≤ 10) {s : Spot} (pl : Placed s.foot) (p : s.foot.p / 16 < nearer r) : Clear r s := by
  by_cases r9 : r ≤ 9
  · exact nearer_clear r9 pl p
  obtain rfl : r = 10 := by omega
  have e : nearer 10 = 50408 - 40 := by decide
  exact back (a := 50408) (by decide) (by decide) (fun s pl p => nearer_clear (by decide) pl (by rw [show nearer 9 = 50408 by decide]; exact p)) s pl (by omega)

theorem run_ten {a b : Int} (T : Tenth a b) : ∀ r : Nat, r ≤ 10 → ∀ s : Spot, ∀ f : FS, From s.foot → Front s.foot → Met s f → f.s.q + 40 * r < 50896 →
    (drop nearer r f.s = true ∨ inFall rk ((LT a b)[r]!) f = true) → Fairly r s := by
  intro r
  induction r with
  | zero => intros; trivial
  | succ r ih =>
    intro hr s f fr ft me near k
    have pl := fr.placed
    have hq := me.sees.q
    by_cases far0 : f.s.q < nearer (r + 1)
    · exact (nearer_ten hr pl (by rw [← hq]; exact far0)).fairly
    have facts : (f.s.mode = some .s2 → unfair tt f.s = false) ∧ ∀ u ∈ fallMoves tt f, drop nearer r u.s = true ∨ inFall rk ((LT a b)[r]!) u = true := by
      rcases k with k | k
      · unfold drop at k
        simp only [Bool.or_eq_true, decide_eq_true_eq, far0, or_false] at k
        refine ⟨fun e => ?_, fun u hu => ?_⟩
        · rw [e] at k; exact absurd k (by show ¬ r + 1 < 1; omega)
        · have := need_next (moves_succ hu)
          left; unfold drop; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
      · have x := fall_facts (T.step r (by omega)) k (by rw [me.sees.x]; exact pl.sane.key) me.zero
        exact ⟨fun _ => x.1, x.2⟩
    refine ⟨fun y m b mv g => fair_last pl me.sees facts.1 mv g, fun br s' g => ?_⟩
    have br := br (by unfold nearer at far0; split at far0 <;> omega)
    have fr' := fr.next g.goes
    have ft' := front_step fr ft br (by omega) g
    have gone (p : s'.foot.p / 16 < 50200) : Fairly r s' := (nearer_ten (by omega) fr'.placed (by unfold nearer; split <;> omega)).fairly
    rcases met_next fr ft br me (by omega) g with p | ⟨u, hu, me'⟩
    · exact gone p
    · rcases goes_far pl.sane g.goes (by omega) with p | p
      · exact ih (by omega) s' u fr' ft' me' (by rw [me'.sees.q]; push_cast at near; omega) (facts.2 u hu)
      · exact gone p

theorem startRow_mem {v : UInt8} (t : Option Mode) : ∃ k, (t, k) ∈ startRows v ∧ (t ≠ some .falls → k = 0) ∧ (t = some .falls → k = if sv v ≤ 12 then 3 else 2) := by
  unfold startRows
  cases t with
  | none => exact ⟨0, by simp, fun _ => rfl, fun e => by cases e⟩
  | some m =>
    cases m with
    | falls => exact ⟨_, by simp, fun e => absurd rfl e, fun _ => rfl⟩
    | _ => exact ⟨0, by simp, fun _ => rfl, fun e => by cases e⟩

theorem start_ten {a b : Int} (T : Tenth a b) (a0 : 50368 ≤ a) (b0 : b ≤ 50448) (s : Spot) (fr : From s.foot) (br : Brisk s.foot) (p : a ≤ s.foot.p / 16) (p' : s.foot.p / 16 < b) :
    Fairly 10 s := by
  have pl := fr.placed
  obtain ⟨t, is⟩ := pl.row
  obtain ⟨k, mem, z, kf⟩ := startRow_mem (v := s.foot.x.v) t
  let f : FS := ⟨⟨s.foot.p / 16, cells (ofX s.foot.x), t, 4⟩, k⟩
  refine run_ten T 10 (Nat.le_refl 10) s f fr (fun h => by omega) ⟨⟨rfl, rfl, is, .inl rfl⟩, z, fun e => ?_⟩ (by show s.foot.p / 16 + 40 * ((10 : Nat) : Int) < 50896; omega)
    (T.start _ (mem_fallPlaces p p') f (List.mem_flatMap.2 ⟨_, pl.sane.key, List.mem_map.2 ⟨(t, k), mem, rfl⟩⟩))
  have e : t = some .falls := e
  rw [e] at is
  obtain ⟨n, qn, o⟩ := br.inside (by omega) is.1 is.2.2.2 is.2.1 is.2.2.1
  refine quick_mono ?_ qn
  show n ≤ k
  rw [kf e]; split <;> omega

/-- **From below pixel 3153 every low grab in the next ten movements is `fair`.** -/
theorem fairly_ten (s : Spot) (fr : From s.foot) (br : 805888 ≤ s.foot.p → Brisk s.foot) (p : s.foot.p < 807168) : Fairly 10 s := by
  by_cases f : s.foot.p / 16 < 50368
  · exact (nearer_ten (Nat.le_refl 10) fr.placed (by rw [show nearer 10 = 50368 by decide]; exact f)).fairly
  by_cases f1 : s.foot.p / 16 < 50422
  · exact start_ten (tenth ten_a) (by decide) (by decide) s fr (br (by omega)) (by omega) f1
  by_cases f2 : s.foot.p / 16 < 50436
  · exact start_ten (tenth ten_b) (by decide) (by decide) s fr (br (by omega)) (by omega) f2
  · exact start_ten (tenth ten_c) (by decide) (by decide) s fr (br (by omega)) (by omega) (by omega)

theorem Fairly.path {r n : Nat} {w : Nat → Spot} (c : Fairly r (w 0)) (hn : n < r) (brisk : ∀ i, i < n → 805888 ≤ (w i).foot.p → Brisk (w i).foot) (path : ∀ i, i < n → Forth (w i) (w (i + 1)))
    {y : X} {m : Int} {b : AirS} (mv : Presses (w n).foot (w n).hit y m b) (g : LowHold m b) : fair (m / 16) (stopped y y.v).md (cells (ofX y)).xa = true := by
  induction n generalizing r w with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact c.1 y m b mv g
  | succ n ih =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact ih (w := fun i => w (i + 1)) (c.2 (brisk 0 (by omega)) _ (path 0 (by omega))) (by omega) (fun i hi => brisk (i + 1) (by omega)) (fun i hi => path (i + 1) (by omega)) mv

/-! ## On the RAM -/

/-- `goes` for `Forth`: the proof there never uses `idle`. -/
theorem goes_forth {s : Spot} {r : Ram} {y : X} (inv : Round.Inv s.foot ∧ Level s.foot) (t : Site r) (hx : readX r = stopped y y.v)
    (mv : Presses s.foot s.hit y (placeR r) (airOf r)) : Forth s ⟨footOf (collided r), collided r 0x490⟩ := by
  rcases Site.near inv t mv.treads with h | h
  · obtain ⟨a, b, d⟩ := collides h hx s.foot
    refine .mk mv a b d (fun low => ?_) fun low _ _ => ?_
    · have low : r 0xCE < 0xA5 := by rw [← (cat_lt (r 0xCE) (r 0x416)).1]; exact low
      obtain ⟨hd, sd, box, B⟩ := h.behind
      have k4 : collided r 0x400 = r 0x400 := B.keep _ (by decide)
      show placeR (collided r) = placeR r
      rw [place_c h.page, place_c B.page, k4, B.x, no_push h.x1 h.x2 h.y1 (under_a5 low) box]
    · have low : 0xA5 ≤ r 0xCE := by rw [← (cat_ge (r 0xCE) (r 0x416)).2.1]; exact low
      obtain ⟨hd, sd, box, e⟩ := hit_is h
      have er : rightOf y = (r 0x45 == 1) := by
        have a : r 0x45 = (stopped y y.v).md := congrArg X.md hx
        rw [a]; exact (stopped_md y y.v).1.symm
      obtain ⟨_, _, g8, _, _⟩ := cat_ge (r 0xCE) (r 0x416)
      have d1 : decide (0xA800 ≤ (airOf r).p) = decide (0xA8 ≤ r 0xCE) := by show decide (0xA800 ≤ cat _ _) = _; simp only [g8]
      have d2 : decide ((airOf r).p < 0xB000) = decide (r 0xCE < 0xB0) := by show decide (cat _ _ < 0xB000) = _; simp only [(cat_lt (r 0xCE) (r 0x416)).2.1]
      have d3 : decide (0x8000 ≤ (airOf r).w) = decide (0x80 ≤ r 0x9F) := by show decide (0x8000 ≤ cat _ _) = _; simp only [(cat_ge (r 0x9F) (r 0x433)).2.2.2.2]
      have f := (r 0x400).toNat_lt
      have em : placeR r / 256 = 3072 + (r 0x86).toNat := by rw [place_c h.page]; omega
      show (collided r 0x490 &&& 3).toNat = _
      rw [e, hit_mark h.x1 h.x2 low h.y2 box h.dn, em, d1, d2, d3, er, mark_at h.x1 h.x2]
  · obtain ⟨a, b, d⟩ := collides_above h hx s.foot
    refine .mk mv a b d (fun _ => ?_) fun low => ?_
    · obtain ⟨_, _, a⟩ := h.air
      have k {i : UInt16} (n : i ≠ 0x9F) (n1 : i ≠ 0x1D) (n4 : i ≠ 0x490) : collided r i = r i :=
        (h.behind n4).trans ((a.keeps n).trans (bgcPre_other r n1 n4))
      show placeR (collided r) = placeR r
      unfold placeR
      rw [k (by decide) (by decide) (by decide), k (by decide) (by decide) (by decide), k (by decide) (by decide) (by decide)]
    · exact (u16_absurd (below_a5 (cat_above _ _ h.y)) low).elim

variable {w p : Nat → Ram} {n : Nat} {q r r' : Ram}

/-- **A frame by the pole is a movement.** -/
theorem Frame.steps (f : Frame r q r') (inv : Round.Inv (footOf r) ∧ Level (footOf r)) (n : NearPole q) : Forth (spotOf r) (spotOf r') := by
  have t := f.site n
  obtain ⟨y, hx, mv⟩ := presses_at f.moves f.move t.screen
  have g := Soon.goes_forth (s := spotOf r) inv t hx mv
  rwa [show (⟨footOf (collided q), collided q 0x490⟩ : Spot) = spotOf (collided q) from rfl, ← spot_congr (f.back n)] at g

theorem frames_steps (start : From (footOf (w 0))) (path : ∀ i, i < n → Frame (w i) (p i) (w (i + 1)) ∧ NearPole (p i)) :
    ∀ i, i < n → Forth (spotOf (w i)) (spotOf (w (i + 1))) := fun i hi =>
  Frame.steps (path i hi).1 (start.path (w := fun i => spotOf (w i)) (n := i) fun j hj => frames_path start.inv path j (by omega)).inv (path i hi).2

/-- **`Frame`s, up to ten runs**: `w i` is the state at his routine in the run `i + 1`, `p i` the state at its collision, `q` that at the collision of the last, `n + 1`. A low grab there
is `fair`. `brisk` is asked for before each run but the last, from pixel 3148 on. `first` is asked for only where the first run
leaves him left of pixel 3136, outside of `NearPole`; `from_ram` gives it. -/
theorem ram_fair_ten (hn : n ≤ 9) (start : From (footOf (w 0))) (place : placeR (w 0) < 807168)
    (first : placeR (p 0) < 3136 * 256 → placeR (w 1) < 802688 ∨ From (footOf (w 1)))
    (brisk : ∀ i, i < n → 805888 ≤ placeR (w i) → Brisk (footOf (w i))) (path : ∀ i, i < n → Frame (w i) (p i) (w (i + 1)))
    (M : Moves (w n)) (a : AgreeM q (moveRam (w n))) (t : Site q) (soft : Soft q) (h : Holds q) (low : 0xA2 ≤ sideInput q 0xCE) : FairHold q := by
  by_cases all : ∀ i, i < n → NearPole (p i)
  · obtain ⟨y, hx, mv⟩ := presses_at M a t.screen
    have both := fun i hi => And.intro (path i hi) (all i hi)
    have go := frames_path start.inv both
    have g := hold_low (w := fun i => spotOf (w i)) start go t mv h low
    have k : fair (placeR q / 16) (stopped y y.v).md (cells (ofX y)).xa = true := by
      cases n with
      | zero =>
        have c := Clear.fairly (clear8 (spotOf (w 0)) start.placed (by show placeR (w 0) / 16 < _; omega))
        exact c.path (n := 0) (w := fun i => spotOf (w i)) (by decide) (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i hi => absurd hi (Nat.not_lt_zero i)) mv g
      | succ n => exact (fairly_ten (spotOf (w 0)) start (brisk 0 (by omega)) place).path (w := fun i => spotOf (w i)) (by omega) brisk (frames_steps start both) mv g
    refine fair_hold ?_
    rw [show q 0x45 = (stopped y y.v).md from congrArg X.md hx, show q 0x700 = y.xa from congrArg X.xa hx]; exact k
  -- he was left of pixel 3136: then he is too far away
  · exfalso
    have run (i k : Nat) (hk : i + k ≤ n) : placeR (w (i + k)) ≤ placeR (w i) + 640 * k := by
      induction k with
      | zero => simp
      | succ k ih => have := ih (by omega); have := (path (i + k) (by omega)).gain; rw [← Nat.add_assoc]; push_cast; omega
    have e4 := place_step M a
    have e5 := hold_px t soft h low
    -- not after the first run
    have later (j : Nat) (hj : j < n) (j0 : 0 < j) : NearPole (p j) := by
      apply Classical.byContradiction
      intro far
      have e0 := run 0 j (by omega)
      rw [Nat.zero_add] at e0
      have e1 := place_step (path j hj).moves (path j hj).move
      have e2 := (path j hj).push
      have e3 := run (j + 1) (n - (j + 1)) (by omega)
      rw [show j + 1 + (n - (j + 1)) = n by omega] at e3
      unfold NearPole at far
      omega
    obtain ⟨j, hj, far⟩ : ∃ i, i < n ∧ ¬ NearPole (p i) := by
      simpa only [Classical.not_forall, not_imp, exists_prop] using all
    obtain rfl : j = 0 := by
      by_cases j0 : j = 0
      · exact j0
      · exact absurd (later j hj (by omega)) far
    have e1 := place_step (path 0 hj).moves (path 0 hj).move
    have e2 : placeR (w 1) ≤ placeR (p 0) + 256 := (path 0 hj).push
    have left : placeR (p 0) < 3136 * 256 := by unfold NearPole at far; omega
    have e3 := run 1 (n - 1) (by omega)
    rw [show 1 + (n - 1) = n by omega] at e3
    rcases first left with f | f
    · omega
    · obtain ⟨y, _, mv⟩ := presses_at M a t.screen
      have go : ∀ i, i < n - 1 → Goes (spotOf (w (i + 1))) (spotOf (w (i + 1 + 1))) :=
        frames_path (w := fun i => w (i + 1)) (p := fun i => p (i + 1)) f.inv fun i hi => ⟨path (i + 1) (by omega), later (i + 1) (by omega) (by omega)⟩
      have en : n - 1 + 1 = n := by omega
      have mv' : Presses (spotOf (w (n - 1 + 1))).foot (spotOf (w (n - 1 + 1))).hit y (placeR q) (airOf q) := by rw [en]; exact mv
      have g := hold_low (w := fun i => spotOf (w (i + 1))) (n := n - 1) f go t mv' h low
      have c : Clear 9 (spotOf (w 1)) := nearer_clear (Nat.le_refl 9) f.placed (by
        show placeR (w 1) / 16 < nearer 9
        rw [show nearer 9 = 50408 by decide]; omega)
      exact c.path (w := fun i => spotOf (w (i + 1))) (n := n - 1) (by omega) go mv' g

#print axioms fairly_ten
#print axioms ram_fair_ten
end Smb.Level.Surface.Soon
