import Smb.Level.Surface.LagFrame
import Smb.Level.Surface.LagLate
import Smb.Level.Surface.AcheWhole
import Smb.Level.Surface.PerchHeights
import Smb.Level.Play.LagRest

/-!
# Who has the screen far behind him comes late: a frame in which he is hurt and his routine runs

`hurt_run`: such a frame (`HurtMove`) in the numbers of `Lag`: his routine as in normal control, or he does not move, as his size changes; and then nothing, a stop or a push. `$785` stands still.

`Ailing m r`: what is carried while he is hurt. Down to `$747` = 205 his size changes in every frame, and it is `Sharp`: his `$785` is the true one. From 204 on he may move, in 3 frames; there `$785` is counted up to 3 higher
(`held`), as if it ran, and that costs 2 movements, and 2 more for each push (`pain`, 6 at most). `Ailing.move`: one frame, one movement.
-/
namespace Smb.Level.Surface.Wide
open Smb.Level Smb.Level.Play Smb.Level.Fall Stride Smb.Level.Surface
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC)
open Smb.Bound.Opening33 (X readX stopped)
open Smb.Level.Play.Ache (Runs HurtMove)
open Smb.Level.Play.Lag
open Smb.Level.Surface.Steer (pipe block)
open Smb.Sim

variable {r r' c d z : Ram} {w m : Nat}

/-- His numbers, with `k` for `$785`. -/
def spotAt (r : Ram) (k : Nat) : Lag.Spot := spotX (placeR r) (hc r).L.toNat k (readX r)
theorem spot_at (r : Ram) : spotOf r = spotAt r (r 0x785).toNat := rfl

theorem drift_ease (D : Drift r r') (G : Gait r) : Gait r' ∧ ∀ k, Ease (spotAt r k) (spotAt r' k) := by
  obtain ⟨_, l, p⟩ := dist_drift D
  have own {i : UInt16} (hi : i ∈ mine) : r' i = r i := D.own i hi
  have x (v : UInt8) (h : r' 0x57 = v) : readX r' = { readX r with v := v } := by
    simp only [readX, h, own (i := 0x705) (by decide), own (i := 0x33) (by decide), own (i := 0x45) (by decide), own (i := 0x700) (by decide), own (i := 0x703) (by decide)]
  unfold Gait spotAt Ease
  rw [l, p]
  rcases D.speed with v | v
  · have x : readX r' = readX r := x _ v
    rw [x]; exact ⟨G, fun _ => .inl rfl⟩
  · have x : readX r' = Lag.still (readX r) := x _ v
    rw [x]; exact ⟨(law_still _ G).1, fun _ => .inr (still_owes G)⟩

/-! ## He does not move -/

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
/-- While `$785` is not 0 the screen stands. -/
theorem still_kept (a : HC) (lock lr : UInt8) (t : a.t785 ≠ 0) : (scC a lock lr).L = a.L := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.R, HC.P, HC.D, pos16] at *
  simp only [scC, HC.P, HC.L, HC.R, pos16]
  bv_decide
theorem law_stopped (x : X) (g : gait x = true) (v : UInt8) (h : v = x.v ∨ v = 0) : stopped x v = x ∨ stopped x v = Lag.still x := by
  obtain ⟨v', f, face, md, xa, rs⟩ := x
  simp only [gait, stopped, Lag.still, bne, X.mk.injEq] at *
  bv_decide
end

/-- **While his size changes.** -/
theorem rest_run (st : Play.Sizing c d) (g : Hale c) (world : (hc c).L < 0xFF00) (low : 16 ≤ (hc c).L.toNat)
    (s : c 0x785 = 0 → ((c 0x755).toNat : Int) ≤ dist c + 4 ∧ dist c ≤ (c 0x755).toNat + 4) (G : Gait c) :
    (readX d = readX c ∨ readX d = Lag.still (readX c)) ∧ (hc c).L.toNat ≤ (hc d).L.toNat ∧ ((hc d).L.toNat = (hc c).L.toNat ∨ 73 ≤ dist d) ∧ (c 0x785 ≠ 0 → (hc d).L.toNat = (hc c).L.toNat) ∧
      (placeR d ≤ placeR c ∨ (placeR d : Int) ≤ 256 * (hc d).L.toNat + 255) := by
  have R := sized_whole st g world low s
  have ag := st.agree g.firm.falls.state
  obtain ⟨lock, lr, hm⟩ := hc_size c
  have hd : hc d = scC (hc c) lock lr := (agree_hc ag).trans hm
  have e {i : UInt16} (hi : Mcell i = true) : d i = sizeRam c i := ag i hi
  have x : readX d = stopped (readX c) (d 0x57) := by
    rw [e (i := 0x57) (by decide), ← Perched.size_read c]
    simp only [readX, e (i := 0x57) (by decide), e (i := 0x705) (by decide), e (i := 0x33) (by decide), e (i := 0x45) (by decide), e (i := 0x700) (by decide), e (i := 0x703) (by decide)]
  refine ⟨by rw [x]; exact law_stopped _ G _ (by rw [e (i := 0x57) (by decide)]; exact Perched.size_speed c), R.edge.1, R.moves, fun t => congrArg _ (by rw [hd]; exact still_kept _ _ _ t), ?_⟩
  have b := still_back (hc c) lock lr g.stale g.firm.edge world (UInt16.le_iff_toNat_le.2 low) g.firm.shown
  rw [← hd] at b
  have a1 := at32_place c; have a2 := at32_place d
  have b1 : placeR c < 65536 * 256 := by
    have h1 := (c 0x6D).toNat_lt; have h2 := (c 0x86).toNat_lt; have h3 := (c 0x400).toNat_lt
    unfold placeR; omega
  rcases b with b | b
  · have ld := R.edge.2
    have lw := UInt16.lt_iff_toNat_lt.1 world
    rw [show (0xFF00 : UInt16).toNat = 65280 from rfl] at lw
    have k := (dist_shown (decide_eq_true (by rw [b]; decide) : shown (hc d) = true) (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by have := R.edge.1; omega)).2.2.1 R.shown.1
    unfold gap at k; rw [b] at k
    have k : dist d = 0 := by rw [← k]; rfl
    have := place_px d
    have := px_pos d
    have e : dist d = Push.px d - (hc d).L.toNat := rfl
    exact .inr (by omega)
  · have b := UInt32.le_iff_toNat_le.1 b
    exact .inl (by omega)

/-! ## The frame -/

/-- **His routine, and then nothing, a stop or a push.** `c` and `d` are the states in front of his routine and behind it. -/
theorem hurt_run (h : HurtMove r r') (hw : w ≤ 65000) (W : Whole w r) (eA : r 0x0E = 0xA) (G : Gait r) (u : r 0x723 = 0) {wall : Int} (left : (placeR r' : Int) < 256 * (wall + 1)) :
    ∃ c d, Gait r' ∧ (∀ k, Ease (spotAt r k) (spotAt c k)) ∧
      (∀ K K', (2 ≤ K → r 0x785 ≠ 0) → (K ≤ 1 → r 0x785 = 0 ∨ r 0x70B = 1) → K' ≤ K - 1 → ∃ t, Go (spotAt c K) (spotAt d K') t) ∧
      (r 0x70B = 1 → r 0x785 ≠ 0 → ∀ C P m k, Sharp C P m (spotAt c k) → Sharp C P m (spotAt d k)) ∧
      (r' 0x785 = r 0x785 ∧ (∀ k, Ease (spotAt d k) (spotAt r' k)) ∨ r' 0x785 = 16 ∧ ∀ k' k, k ≤ 16 → Push wall (spotAt d k') (spotAt r' k)) := by
  have l := W.low; have hi := W.high
  obtain ⟨c, d, z, h1, o, h2, h3, h4, h5⟩ := h.run
  obtain ⟨a1, a2, a3⟩ := dist_drift h1
  obtain ⟨Gc, E⟩ := drift_ease h1 G
  have wc : (hc c).L < 0xFF00 := by rw [a2]; exact UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)
  have lc : 16 ≤ (hc c).L.toNat := by rw [a2]; omega
  have gc := h1.hale W.hale
  have rd : c 0x785 = 0 → ((c 0x755).toNat : Int) ≤ dist c + 4 ∧ dist c ≤ (c 0x755).toNat + 4 := fun t => by
    rw [o 0x755 (by decide), a1]
    refine (W.seen.read W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)).resolve_left fun k => ?_
    rw [← o 0x785 (by decide), t] at k; exact absurd k (by decide)
  have R := runs_whole h2 gc wc lc rd
  have side : c 0x785 = r 0x785 := o _ (by decide)
  have size : c 0x70B = r 0x70B := o _ (by decide)
  have d5 : d 0x785 = r 0x785 := (h2.elim (fun m => m.2.same _ (by decide) (by decide)) fun m => m.same _ (by decide) (by decide)).trans side
  -- his routine
  have run : Gait d ∧ (∀ K K', (2 ≤ K → r 0x785 ≠ 0) → (K ≤ 1 → r 0x785 = 0 ∨ r 0x70B = 1) → K' ≤ K - 1 → ∃ t, Go (spotAt c K) (spotAt d K') t) ∧
      (r 0x70B = 1 → r 0x785 ≠ 0 → ∀ C P m k, Sharp C P m (spotAt c k) → Sharp C P m (spotAt d k)) := by
    rcases h2 with ⟨z0, st⟩ | st
    · have S : Steer c := ⟨z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
      have rn := routine_whole st S wc lc rd
      have e := (o 0x0E (by decide)).trans eA
      have z0' := size.symm.trans z0
      have go (K K' : Nat) (k1 : 2 ≤ K → r 0x785 ≠ 0) (k2 : K ≤ 1 → r 0x785 = 0 ∨ r 0x70B = 1) (k3 : K' ≤ K - 1) := routine_lag st S (.inr e) wc lc rn Gc ((o _ (by decide)).trans u) (k := K) (k' := K')
        (fun h => by rw [side]; exact k1 h) (fun h => by rw [side]; exact (k2 h).resolve_right fun q => by rw [z0'] at q; exact absurd q (by decide)) k3
      refine ⟨?_, fun K K' k1 k2 k3 => (go K K' k1 k2 k3).2.imp fun _ p => p.1, fun q => absurd (z0'.symm.trans q) (by decide)⟩
      by_cases t : r 0x785 = 0
      · exact (go 0 0 (by omega) (fun _ => .inl t) (by omega)).1
      · exact (go 2 0 (fun _ => t) (by omega) (by omega)).1
    · obtain ⟨x, e1, e2, e3, e4⟩ := rest_run st gc wc lc rd Gc
      have dd := place_px d
      have px : dist d = Push.px d - (hc d).L.toNat := rfl
      have e4' : (placeR d : Int) ≤ placeR c ∨ (placeR d : Int) ≤ 256 * ((hc d).L.toNat : Int) + 255 := e4.imp (fun h => by omega) id
      refine ⟨?_, fun K K' k1 _ k3 => ⟨_, Go.rest Gc gc.firm.speed x (by omega) (e2.imp (fun h => by omega) fun h => by omega) (fun h => ?_) e4' k3⟩, fun _ t C P m k q => ?_⟩
      · unfold Gait; rcases x with x | x <;> rw [x]
        · exact Gc
        · exact (law_still _ Gc).1
      · have := e3 (by rw [side]; exact k1 h); omega
      · have el := e3 (by rw [side]; exact t)
        have b := Sharp.back q (x := placeR d) (e4'.imp id fun h => by show (placeR d : Int) ≤ 256 * ((hc c).L.toNat : Int) + 255; omega)
        have b' : Sharp C P m (spotX (placeR d) (hc d).L.toNat k (readX c)) := by rw [el]; exact b
        unfold spotAt
        rcases x with x | x <;> rw [x]
        · exact b'
        · exact b'.halt (still_owes Gc)
  obtain ⟨Gd, go, back⟩ := run
  -- behind it
  have R5 := R.edge; have wc' := UInt16.lt_iff_toNat_lt.1 wc
  rw [show (0xFF00 : UInt16).toNat = 65280 from rfl] at wc'
  obtain ⟨q1, q2⟩ := shoved_whole h3 h4 h5 R.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)
  have k {i : UInt16} (hi : i ∈ ([0x705, 0x33, 0x45, 0x700, 0x703, 0x400] : List UInt16)) : r' i = d i := by
    rw [h4.own i (by revert i; decide)]
    rcases h3 with rfl | p
    · rfl
    · exact p.1 _ (by revert i; decide)
  have cells (v : UInt8) (hv : r' 0x57 = v) : readX r' = { readX d with v := v } := by
    simp only [readX, hv, k (i := 0x705) (by decide), k (i := 0x33) (by decide), k (i := 0x45) (by decide), k (i := 0x700) (by decide), k (i := 0x703) (by decide)]
  have stop (v : r' 0x57 = 0) : readX r' = Lag.still (readX d) := cells _ v
  have g0 : gait (Lag.still (readX d)) = true := (law_still _ Gd).1
  rcases q2 with ⟨t, v, _, p⟩ | ⟨t, v, p⟩
  · have two : Gait r' ∧ ∀ k, Ease (spotAt d k) (spotAt r' k) := by
      unfold Gait spotAt Ease
      rw [q1, p]
      rcases v with v | v
      · have x : readX r' = readX d := cells _ v
        rw [x]; exact ⟨Gd, fun _ => .inl rfl⟩
      · rw [stop v]; exact ⟨g0, fun _ => .inr (still_owes Gd)⟩
    exact ⟨c, d, two.1, E, go, back, .inl ⟨t.trans d5, two.2⟩⟩
  · refine ⟨c, d, by unfold Gait; rw [stop v]; exact g0, E, go, back, .inr ⟨t, fun k' k hk => ?_⟩⟩
    unfold spotAt
    rw [q1, stop v]
    refine Push.of Gd hk ?_ left
    rcases p with ⟨_, _, p⟩ | ⟨v', _, p⟩
    · exact .inr (by omega)
    · exact .inl ⟨v', by omega⟩

/-! ## What is carried -/

/-- The course from the exit pipe on for whoever is hurt on the way. -/
def sore : Course := { pipe with wait := 3 }

/-- `$785`, as if it ran in the last 3 frames too. -/
def held (r : Ram) : Nat := if (r 0x785).toNat = 0 then 0 else (r 0x785).toNat + ((r 0x747).toNat - 201)
/-- What that has cost. -/
def pain (r : Ram) : Nat := if (r 0x747).toNat = 204 then 2 else if (r 0x747).toNat = 203 then 4 else 6

/-- **While he is hurt**, after at most `m` movements. -/
def Ailing (m : Nat) (r : Ram) : Prop :=
  205 ≤ (r 0x747).toNat ∧ Sharp sore block m (spotOf r) ∨ (r 0x747).toNat ≤ 204 ∧ Slow sore block (m + pain r) (spotAt r (held r))

theorem Ailing.start (h : 205 ≤ (r 0x747).toNat) (l : Slow pipe block m (spotOf r)) : Ailing m r := .inl ⟨h, Slow.sharp (C := sore) l⟩

/-- **One frame.** `late`: his routine runs as in normal control only from `$747` = 204 on. -/
theorem Ailing.move (h : HurtMove r r') (hw : w ≤ 65000) (W : Whole w r) (eA : r 0x0E = 0xA) (G : Gait r) (u : r 0x723 = 0) (left : (placeR r' : Int) < 256 * 3061)
    (lo : 202 ≤ (r 0x747).toNat) (late : 205 ≤ (r 0x747).toNat → r 0x70B = 1) (l : Ailing m r) : Gait r' ∧ Ailing (m + 1) r' := by
  obtain ⟨c, d, G', E, go, back, p⟩ := hurt_run h hw W eA G u (wall := sore.wall) left
  refine ⟨G', ?_⟩
  have tm := h.timer
  have hP : sore.wall + 2 ≤ block := by decide
  have ne : (r 0x785).toNat = 0 ↔ r 0x785 = 0 := ⟨fun h => UInt8.toNat_inj.1 h, fun h => by rw [h]; rfl⟩
  have set (t : r' 0x785 = 16) : (r' 0x785).toNat = 16 := by rw [t]; rfl
  rcases l with ⟨hi, l⟩ | ⟨hi, l⟩
  · -- his size changes
    have one := late hi
    have s : Sharp sore block (m + 1) (spotOf r') := by
      rw [spot_at] at l ⊢
      have l := l.ease (E _)
      rcases p with ⟨t, p⟩ | ⟨t, p⟩
      · rw [t]
        by_cases k : r 0x785 = 0
        · obtain ⟨_, g⟩ := go (r 0x785).toNat (r 0x785).toNat (fun h => by have := ne.2 k; omega) (fun _ => .inr one) (by have := ne.2 k; omega)
          exact (l.go hP g (.inl rfl)).ease (p _)
        · exact ((back one k _ _ _ _ l).ease (p _)).mono (by omega)
      · obtain ⟨_, g⟩ := go (r 0x785).toNat ((r 0x785).toNat - 1) (fun h k => by have := ne.2 k; omega) (fun _ => .inr one) (Nat.le_refl _)
        exact l.go hP g (.inr (.inr (p _ _ (by rw [set t]; omega))))
    by_cases last : 205 ≤ (r' 0x747).toNat
    · exact .inl ⟨last, s⟩
    · have e : (r' 0x747).toNat = 204 := by omega
      refine .inr ⟨by omega, ?_⟩
      have pn : pain r' = 2 := by unfold pain; rw [e]; rfl
      rw [pn]
      unfold held
      split <;> rename_i k
      · rw [spot_at, k] at s; exact s.slow.mono (by omega)
      · exact s.bump (k := (r' 0x785).toNat + ((r' 0x747).toNat - 201)) (by show 1 ≤ (r' 0x785).toNat; omega) (by show _ ≤ (r' 0x785).toNat + 3; omega) (by decide)
  · -- he may move
    have l := l.ease (E _)
    have pn : pain r + 2 ≤ pain r' ∨ (r' 0x747).toNat = 201 ∧ pain r' = 6 ∧ pain r = 6 := by unfold pain; (repeat' split) <;> omega
    have hr : held r = 0 ∧ r 0x785 = 0 ∨ r 0x785 ≠ 0 ∧ 2 ≤ held r ∧ held r = (r 0x785).toNat + ((r 0x747).toNat - 201) := by
      unfold held
      split <;> rename_i k
      · exact .inl ⟨rfl, ne.1 k⟩
      · exact .inr ⟨fun q => k (ne.2 q), by omega, rfl⟩
    obtain ⟨t', g⟩ := go (held r) (held r - 1) (fun h => by rcases hr with q | q; omega; exact q.1) (fun h => by rcases hr with q | q; exact .inl q.2; omega) (Nat.le_refl _)
    refine .inr ⟨by omega, ?_⟩
    rcases p with ⟨t, p⟩ | ⟨t, p⟩
    · have e : held r' = held r - 1 := by
        have t := congrArg UInt8.toNat t
        rcases hr with ⟨q1, q2⟩ | ⟨q1, q2, q3⟩
        · have := ne.2 q2; rw [q1]; unfold held; rw [if_pos (by omega)]
        · have : (r 0x785).toNat ≠ 0 := fun h => q1 (ne.1 h)
          rw [q3]; unfold held; rw [if_neg (by omega)]; omega
      rw [e]
      exact ((l.tick hP g (.inl rfl)).ease (p _)).mono (by omega)
    · have s := l.pushed hP g (p _ 16 (Nat.le_refl _))
      have e : held r' = 16 + ((r' 0x747).toNat - 201) := by unfold held; rw [set t, if_neg (by decide)]
      rw [e]
      rcases pn with pn | ⟨q1, q2, q3⟩
      · exact (s.bump (k := 16 + ((r' 0x747).toNat - 201)) (by show 1 ≤ 16; omega) (by show _ ≤ 16 + 3; omega) (by decide)).mono (by omega)
      · rw [q1]; exact s.slow.mono (by omega)

/-- **When it ends**, at `$747` = 201, `$785` is the true one again. -/
theorem Ailing.ends (l : Ailing m r) (e : (r 0x747).toNat = 201) : Slow sore block (m + 6) (spotOf r) := by
  rcases l with ⟨h, _⟩ | ⟨_, l⟩
  · omega
  · have a : pain r = 6 := by unfold pain; rw [e]; rfl
    have b : held r = (r 0x785).toNat := by unfold held; split <;> omega
    rw [a, b] at l; exact l

#print axioms hurt_run
#print axioms Ailing.move
end Smb.Level.Surface.Wide
