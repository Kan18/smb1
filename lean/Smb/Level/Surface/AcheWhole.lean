import Smb.Level.Play.AcheMove
import Smb.Level.Surface.WideWhole

/-!
# On the screen while he is hurt

`ache_whole`: a frame in which he is hurt and his routine runs (`Play.Ache.HurtMove`), whether his size changes or not, keeps `Whole p` left of pixel `p` - 4, in any area. While his size changes he does not
move, but the screen may go on by what is left of an earlier frame, 3 pixels at most; so the distance can fall to 73 then, and hence the 4 pixels.
-/
namespace Smb.Level.Surface.Wide
open Smb.Level Smb.Level.Play Smb.Level.Fall Stride
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC)
open Smb.Level.Play.Ache (Runs HurtMove)

/-! ## The scroll handler alone -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- With what an earlier frame has left in `$6FF`. -/
theorem still_screen (a : HC) (lock lr : UInt8) (x : a.xs ≤ 3 ∨ 0xFD ≤ a.xs) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true)
    (s : a.t785 = 0 → a.p755.toUInt16 ≤ a.D + 4 ∧ a.D + 1 ≤ a.p755.toUInt16 + 5) :
    let b := scC a lock lr
    (a.L ≤ b.L ∧ b.L ≤ a.L + 3 ∧ (b.L = a.L ∨ 73 ≤ b.D)) ∧ (b.D ≤ 239 ∧ a.D + 1 ≤ b.D + 4 ∧ b.D + 1 ≤ a.D + 4) ∧ at32 b ≤ at32 a + 1024 ∧ at32 a ≤ at32 b + 256 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  simp only [scC, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- It never takes him to the right, but to the screen's left edge. -/
theorem still_back (a : HC) (lock lr : UInt8) (x : a.xs ≤ 3 ∨ 0xFD ≤ a.xs) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true) :
    (scC a lock lr).D = 0 ∨ at32 (scC a lock lr) ≤ at32 a := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  simp only [scC, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

variable {r r' c d y z : Ram} {p : Nat}

/-- `pace` is his place, or that of the pixel behind the screen's edge if he is at the edge. -/
theorem pace_split (s : shown (hc r) = true) (w : (hc r).L < 0xFF03) (low : 16 ≤ (hc r).L.toNat) :
    (1 ≤ dist r → (pace r : Int) = placeR r) ∧ (dist r ≤ 0 → pace r = 256 * ((hc r).L.toNat + 1) + (r 0x400).toNat) := by
  obtain ⟨a, b, c, d⟩ := dist_shown s w low
  have w' := UInt16.lt_iff_toNat_lt.1 w
  simp only [show (0xFF03 : UInt16).toNat = 65283 from rfl] at w'
  refine ⟨fun g => pace_gap (by have := c (by omega); omega) w, fun g => ?_⟩
  have k : (hc r).D = 0 ∨ (hc r).D = 0xFFFF := by
    rcases Int.lt_or_le (dist r) 0 with n | n
    · exact .inr (d n)
    · exact .inl (UInt16.toNat_inj.1 (by have := c n; unfold gap at this; show _ = 0; omega))
  have e : ¬ ((hc r).D < 0x8000 ∧ 1 ≤ (hc r).D) := by rcases k with k | k <;> rw [k] <;> decide
  have s := (r 0x400).toNat_lt
  unfold Stride.pace Stride.q32
  rw [ite_eq_right e, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_add]
  simp only [UInt16.toNat_toUInt32, UInt8.toNat_toUInt32, show (hc r).sub = r 0x400 from rfl, show (256 : UInt32).toNat = 256 from rfl, show (1 : UInt32).toNat = 1 from rfl]
  omega
/-- So it is his place or up to 2 pixels more. -/
theorem pace_place (s : shown (hc r) = true) (w : (hc r).L < 0xFF03) (low : 16 ≤ (hc r).L.toNat) : placeR r ≤ pace r ∧ (pace r : Int) ≤ placeR r + 512 := by
  obtain ⟨a, b⟩ := pace_split s w low
  obtain ⟨u, _⟩ := dist_shown s w low
  have := place_px r
  rcases Int.lt_or_le 0 (dist r) with g | g
  · have := a (by omega); omega
  · have := b g; omega

/-- What one run of his routine does, with the movement or without. -/
structure Carried (c d : Ram) : Prop where
  shown : 0 ≤ dist d ∧ dist d ≤ 239
  near : dist c ≤ dist d + 3 ∧ dist d ≤ dist c + 3
  edge : (hc c).L.toNat ≤ (hc d).L.toNat ∧ (hc d).L.toNat ≤ (hc c).L.toNat + 3
  moves : (hc d).L.toNat = (hc c).L.toNat ∨ 73 ≤ dist d
  right : placeR d ≤ placeR c + 1024
  left : placeR c ≤ placeR d + 640

/-- While his size changes. -/
theorem sized_whole (st : Play.Sizing c d) (g : Hale c) (world : (hc c).L < 0xFF00) (low : 16 ≤ (hc c).L.toNat)
    (s : c 0x785 = 0 → ((c 0x755).toNat : Int) ≤ dist c + 4 ∧ dist c ≤ (c 0x755).toNat + 4) : Carried c d := by
  obtain ⟨lock, lr, hm⟩ := hc_size c
  have hd : hc d = scC (hc c) lock lr := (agree_hc (st.agree g.firm.falls.state)).trans hm
  have wc : (hc c).L < 0xFF03 := UInt16.lt_trans world (by decide)
  obtain ⟨c1, c2, c3, c4⟩ := dist_shown g.firm.shown wc low
  have b7 := (c 0x755).toNat_lt
  have s : (hc c).t785 = 0 → (hc c).p755.toUInt16 ≤ (hc c).D + 4 ∧ (hc c).D + 1 ≤ (hc c).p755.toUInt16 + 5 := by
    intro t
    have s := s t
    show (c 0x755).toUInt16 ≤ _ ∧ _ ≤ (c 0x755).toUInt16 + 5
    by_cases g : 0 ≤ dist c
    · have g := c3 g
      unfold gap at g
      constructor <;> simp only [UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt8.toNat_toUInt16, show (4 : UInt16).toNat = 4 from rfl, show (5 : UInt16).toNat = 5 from rfl, show (1 : UInt16).toNat = 1 from rfl] <;> omega
    · rw [c4 (by omega)]
      have : c 0x755 ≤ 3 := UInt8.le_iff_toNat_le.2 (by show _ ≤ 3; omega)
      revert this; generalize c 0x755 = u; intro this
      bv_decide
  obtain ⟨⟨n1, n2, n3⟩, ⟨k3, k4, n5⟩, k1, k2⟩ := still_screen (hc c) lock lr g.stale g.firm.edge world (UInt16.le_iff_toNat_le.2 low) g.firm.shown s
  rw [← hd] at n1 n2 n3 k3 k4 n5 k1 k2
  have ld := UInt16.lt_of_le_of_lt n2 (show (hc c).L + 3 < 0xFF03 by revert world; generalize (hc c).L = u; intro w; bv_decide)
  have low1 := UInt16.le_iff_toNat_le.1 n1
  have sd : shown (hc d) = true := decide_eq_true (by revert k3; generalize (hc d).D = u; intro w; bv_decide)
  obtain ⟨d1, d2, d3, d4⟩ := dist_shown sd ld (by omega)
  have k3 := UInt16.le_iff_toNat_le.1 k3
  have d0 : 0 ≤ dist d := by
    rcases Int.lt_or_le (dist d) 0 with h | h
    · rw [d4 h] at k3; exact absurd k3 (by decide)
    · exact h
  have d3 : ((hc d).D.toNat : Int) = dist d := d3 d0
  have c3 : 0 ≤ dist c → ((hc c).D.toNat : Int) = dist c := c3
  have plus {u : UInt16} {t : Int} (h : 0 ≤ t ∧ (u.toNat : Int) = t ∧ t ≤ 300 ∨ t = -1 ∧ u = 0xFFFF) : ((u + 1).toNat : Int) = t + 1 ∧ ((u + 4).toNat : Int) = t + 4 := by
    rcases h with ⟨a, b, e⟩ | ⟨rfl, rfl⟩
    · constructor <;> rw [UInt16.toNat_add] <;> simp only [show (1 : UInt16).toNat = 1 from rfl, show (4 : UInt16).toNat = 4 from rfl] <;> omega
    · exact ⟨rfl, rfl⟩
  have pc := plus (u := (hc c).D) (t := dist c) (by
    rcases Int.lt_or_le (dist c) 0 with h | h
    · exact .inr ⟨by omega, c4 h⟩
    · exact .inl ⟨h, c3 h, by omega⟩)
  have pd := plus (u := (hc d).D) (t := dist d) (.inl ⟨d0, d3, by omega⟩)
  have k4 := UInt16.le_iff_toNat_le.1 k4
  have n5 := UInt16.le_iff_toNat_le.1 n5
  have n2 := UInt16.le_iff_toNat_le.1 n2
  have lw := UInt16.lt_iff_toNat_lt.1 world
  have a1 := at32_place c
  have a2 := at32_place d
  have b1 : placeR c < 65536 * 256 := by
    have h1 := (c 0x6D).toNat_lt; have h2 := (c 0x86).toNat_lt; have h3 := (c 0x400).toNat_lt
    unfold placeR; omega
  have b2 : placeR d < 65536 * 256 := by
    have h1 := (d 0x6D).toNat_lt; have h2 := (d 0x86).toNat_lt; have h3 := (d 0x400).toNat_lt
    unfold placeR; omega
  have k1 := UInt32.le_iff_toNat_le.1 k1
  have k2 := UInt32.le_iff_toNat_le.1 k2
  rw [UInt32.toNat_add] at k1 k2
  rw [UInt16.toNat_add] at n2
  simp only [show (1024 : UInt32).toNat = 1024 from rfl, show (256 : UInt32).toNat = 256 from rfl, show (239 : UInt16).toNat = 239 from rfl, show (3 : UInt16).toNat = 3 from rfl, show (0xFF00 : UInt16).toNat = 65280 from rfl] at k1 k2 k3 n2 lw
  refine ⟨by omega, by omega, by omega, n3.imp (congrArg _) fun h => ?_, by omega, by omega⟩
  have h := UInt16.le_iff_toNat_le.1 h
  simp only [show (73 : UInt16).toNat = 73 from rfl] at h; omega

theorem runs_whole (h : Runs c d) (g : Hale c) (world : (hc c).L < 0xFF00) (low : 16 ≤ (hc c).L.toNat)
    (s : c 0x785 = 0 → ((c 0x755).toNat : Int) ≤ dist c + 4 ∧ dist c ≤ (c 0x755).toNat + 4) : Carried c d := by
  rcases h with ⟨z, st⟩ | st
  · have R := routine_whole st ⟨z, g.firm.edge, g.firm.shown, g.firm.speed, g.firm.falls⟩ world low s
    exact ⟨R.shown, R.near, R.edge, R.moves.imp id fun h => by omega, by have := R.right; omega, R.left⟩
  · exact sized_whole st g world low s

/-- The numbers behind such a run and the push. -/
theorem runs_hale (h : Runs c d) (g : Hale c) (n : c 0x0E ≠ 0x0B) (world : (hc c).L < 0xFF00) (p : z = d ∨ Push.Shoved d z) : Hale z := by
  have p := p.imp id Push.Shoved.pushed
  rcases h with ⟨z0, st⟩ | st
  · exact (body_moved n ⟨z0, g.firm.edge, g.firm.shown, g.firm.speed, g.firm.falls⟩ world st (.refl _ _) rfl p).1
  · exact (body_sized g st world (.refl _ _) rfl p).1

/-- **`pace` gains 640 at most**, whether his size changes or not. (While it changes: 256, by a push.) -/
theorem ache_pace (hp : p ≤ 65000) (W : Whole p r) (h : HurtMove r r') (n : r 0x0E ≠ 0x0B) : pace r' ≤ pace r + 640 := by
  have l := W.low; have u := W.high
  have w3 : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  obtain ⟨c, d, z, h1, o, h2, h3, h4, h5⟩ := h.run
  obtain ⟨a1, a2, a3⟩ := dist_drift h1
  have wc : (hc c).L < 0xFF00 := by rw [a2]; exact UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)
  have lc : 16 ≤ (hc c).L.toNat := by rw [a2]; omega
  have gc := h1.hale W.hale
  have nc : c 0x0E ≠ 0x0B := by rw [o 0x0E (by decide)]; exact n
  have R := runs_whole h2 gc wc lc fun t => by
    rw [o 0x755 (by decide), a1]
    refine (W.seen.read W.hale.firm.shown w3 (by omega)).resolve_left fun k => ?_
    rw [← o 0x785 (by decide), t] at k; exact absurd k (by decide)
  rw [h4.pace, ← h1.pace]
  rcases h2 with ⟨z0, st⟩ | st
  · have x := (body_moved nc ⟨z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩ wc st (.refl _ _) rfl (h3.imp id Push.Shoved.pushed)).2.1
    have := allowL_le (speed_ok gc.firm.speed)
    omega
  · obtain ⟨lock, lr, hm⟩ := hc_size c
    have hd : hc d = scC (hc c) lock lr := (agree_hc (st.agree gc.firm.falls.state)).trans hm
    have b := still_back (hc c) lock lr gc.stale gc.firm.edge wc (UInt16.le_iff_toNat_le.2 lc) gc.firm.shown
    rw [← hd] at b
    have sub : d 0x400 = c 0x400 := congrArg HC.sub hd
    have R3 := R.shown; have R5 := R.edge; have R6 := R.moves
    rw [a2] at R5 R6
    have wd : (hc d).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
    obtain ⟨eL, q⟩ := shoved_whole h3 (.refl z) rfl R3 wd (by omega)
    have H := runs_hale (.inr st) gc nc wc h3
    obtain ⟨p1, p2⟩ := pace_split H.firm.shown (by rw [eL]; exact wd) (by rw [eL]; omega)
    obtain ⟨q1, q2⟩ := pace_place gc.firm.shown (UInt16.lt_trans wc (by decide)) lc
    obtain ⟨_, q3⟩ := pace_split gc.firm.shown (UInt16.lt_trans wc (by decide)) lc
    have eL := congrArg UInt16.toNat eL
    have pz := place_px z; have pd := place_px d; have pc := place_px c
    have ec := congrArg UInt16.toNat a2
    have es := congrArg UInt8.toNat sub
    have a1 := at32_place c
    have a2' := at32_place d
    have b1 : placeR c < 65536 * 256 := by
      have h1 := (c 0x6D).toNat_lt; have h2 := (c 0x86).toNat_lt; have h3 := (c 0x400).toNat_lt
      unfold placeR; omega
    -- his place in front of the push
    have back : dist d = 0 ∨ placeR d ≤ placeR c := by
      rcases b with b | b
      · have k := (dist_shown (decide_eq_true (by rw [b]; decide) : shown (hc d) = true) wd (by omega)).2.2.1 R3.1
        unfold gap at k; rw [b] at k; exact .inl (by rw [← k]; rfl)
      · have b := UInt32.le_iff_toNat_le.1 b; exact .inr (by omega)
    have top : 1 ≤ dist d ∧ placeR d ≤ pace c ∨ dist d = 0 ∧ placeR d + 256 ≤ pace c := by
      rcases Int.lt_or_le 0 (dist d) with g | g
      · exact .inl ⟨by omega, by rcases back with k | k <;> omega⟩
      · refine .inr ⟨by omega, ?_⟩
        rcases Int.lt_or_le 0 (dist c) with k | k
        · omega
        · have := q3 k; omega
    rcases Int.lt_or_le 0 (dist z) with g | g
    · have := p1 (by omega)
      rcases q with q | ⟨_, _, q | q⟩ <;> omega
    · have := p2 g
      rcases q with q | ⟨_, _, q | q⟩ <;> omega

/-- `ache_whole`, with the place asked for only where it is needed. -/
theorem ache_all (hp : p ≤ 65000) (W : Whole p r) (h : HurtMove r r') (n : r 0x0E ≠ 0x0B) :
    (placeR r' + 1024 ≤ p * 256 → Whole p r') ∧ ((hc r).L.toNat ≤ (hc r').L.toNat ∧ (hc r').L.toNat ≤ (hc r).L.toNat + 3) ∧ (dist r ≤ dist r' + 4 ∧ dist r' ≤ dist r + 4) ∧
      (dist r' = 240 → r' 0x57 = 0) ∧ placeR r' ≤ placeR r + 1280 ∧ placeR r ≤ placeR r' + 896 := by
  have l := W.low; have u := W.high
  have w3 : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  have s := W.hale.firm.shown
  obtain ⟨c, d, z, h1, o, h2, h3, h4, h5⟩ := h.run
  obtain ⟨a1, a2, a3⟩ := dist_drift h1
  have wc : (hc c).L < 0xFF00 := by rw [a2]; exact UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)
  have lc : 16 ≤ (hc c).L.toNat := by rw [a2]; omega
  have gc := h1.hale W.hale
  have R := runs_whole h2 gc wc lc fun t => by
    rw [o 0x755 (by decide), a1]
    refine (W.seen.read s w3 (by omega)).resolve_left fun k => ?_
    rw [← o 0x785 (by decide), t] at k; exact absurd k (by decide)
  have H := h4.hale (runs_hale h2 gc (by rw [o 0x0E (by decide)]; exact n) wc h3)
  have R1 := R.right; have R2 := R.left; have R3 := R.shown; have R4 := R.near; have R5 := R.edge; have R6 := R.moves
  have d5 : d 0x785 = r 0x785 := (h2.elim (fun m => m.2.same _ (by decide) (by decide)) fun m => m.same _ (by decide) (by decide)).trans (o _ (by decide))
  rw [a1] at R4; rw [a2] at R5 R6; rw [a3] at R1 R2
  obtain ⟨eL, q⟩ := shoved_whole h3 h4 h5 R3 (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)
  rw [d5] at q
  have pl := place_px r'
  have eL := congrArg UInt16.toNat eL
  have ds : dist r ≤ dist r' + 4 ∧ dist r' ≤ dist r + 4 := by rcases q with q | ⟨_, _, q | q⟩ <;> omega
  refine ⟨fun left => ⟨H, by omega, ?_, ?_, ?_⟩, by omega, ds, fun far => ?_, ?_, ?_⟩
  · rcases R6 with e | e
    · omega
    · rcases q with q | ⟨_, _, q | q⟩ <;> omega
  · rcases q with q | ⟨t, _, _⟩
    · omega
    · exact .inr (by rw [t]; rfl)
  · -- `$755`
    refine h.seen.imp id fun ⟨k, odd⟩ => ⟨odd, ?_⟩
    have even : ¬ r 9 &&& 1 = 1 := by
      rw [h.count] at odd
      revert odd; generalize r 9 = v; intro odd; bv_decide
    have e5 := W.seen.2.resolve_right fun k => even k.1
    rcases W.seen.1 with t | t
    · obtain ⟨_, b, g, _⟩ := dist_shown s w3 (by omega)
      have g := g t
      have := gap_low (r := r) (by omega)
      rw [← e5, ← k] at this
      exact .inr (by omega)
    · refine .inl ?_
      rcases q with ⟨q, _⟩ | ⟨q, _⟩
      · rw [q]; omega
      · rw [q]; decide
  · rcases q with q | q
    · omega
    · exact q.2.1
  · rcases q with q | ⟨_, _, q | q⟩ <;> omega
  · rcases q with q | ⟨_, _, q | q⟩ <;> omega

/-- **A frame in which he is hurt and his routine runs keeps `Whole`**, left of pixel `p` - 4. The screen's edge goes on by 3 pixels at most, his distance from it changes by 4 at most, and at distance 240 he
stands still. -/
theorem ache_whole (hp : p ≤ 65000) (W : Whole p r) (h : HurtMove r r') (n : r 0x0E ≠ 0x0B) (left : placeR r' + 1024 ≤ p * 256) :
    Whole p r' ∧ ((hc r).L.toNat ≤ (hc r').L.toNat ∧ (hc r').L.toNat ≤ (hc r).L.toNat + 3) ∧ (dist r ≤ dist r' + 4 ∧ dist r' ≤ dist r + 4) ∧ (dist r' = 240 → r' 0x57 = 0) ∧
      placeR r' ≤ placeR r + 1280 ∧ placeR r ≤ placeR r' + 896 := (ache_all hp W h n).imp (· left) id

#print axioms ache_whole
end Smb.Level.Surface.Wide
