import Smb.Level.Surface.WideRight

/-!
# How far the screen can have gone, by the frames

The screen's left edge never goes back, and it goes on only when he is 80 pixels or more right of it. So whoever stands close to the edge has been 80 pixels right of it before and has
come back since. `Edge l b n`: the edge is still at `l`, or twice (edge + 80 pixels) is at most his place and the 640/256 pixels a frame that `n` frames allow; `b` is a small slack.
In a frame in which the edge stays, he falls back by 640 at most; when it moves, he is 80 pixels from it, and twice his place is his place and what the frames allow.

* `edge_core`: a frame of normal control (`SeeCore`), at any size, leads from `n` to `n + 1`, if the scroll handler reads his place on the screen with an error of at most `b0` (`Scrolls`).
* `edge_drift`: a frame that leaves his place and the screen alone keeps it for `n`, so a paused or an interrupted one.
* `Edge.beside`: where he is less than 16 pixels right of the edge, `n` is at least (his place + 87 pixels) / 2.5, less the slack: 1293 at pixel 3146, 1298 at pixel 3158.
* `Edge.at_node`: at pixel 3155 with `n` ≤ 1262 the screen's edge is at pixel 3096 or left of it.

`Rear` is the same without a count, for the ten moves behind the node: the edge is at pixel 3096 or left of it as long as he is short of pixel 3176.

`Near80` in `WideRight` says less, as it counts his place by a third: there the 16 pixels are possible from `n` = 1284 on.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Model.Play
open Smb.Exec.PoleBase (sv)

/-- **The screen's edge after `n` frames.** `10240 + 640 * n` is how far he can be, as in `Pot`. -/
def Edge (l b n : Nat) (r : Ram) : Prop := (hc r).L.toNat = l ∨ 512 * (((hc r).L.toNat : Int) + 80) ≤ placeR r + (10240 + 640 * n) + b

variable {l b b0 n m : Nat} {r r' : Ram}

theorem Edge.mono (h : Edge l b n r) (l' : n ≤ m) : Edge l b m r := h.imp id fun h => by omega

/-- **A frame that leaves him and the screen where they are.** -/
theorem edge_drift (h : Edge l b n r) (d : Drift r r') : Edge l b n r' := by
  have eL : (hc r').L = (hc r).L := by simp only [hc, HC.L, d.own 0x71A (by decide), d.own 0x71C (by decide)]
  unfold Edge; rw [eL, (drift_gap d).2]; exact h

/-- **What a frame of normal control does to the edge**, at any size: it stays, or he is 80 pixels right of it behind the frame, but for a push of one pixel and the error of `$755`. -/
theorem edge_moves (h : SeeCore r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r) (sn : Scrolls b0 (hc r).D (r 0x755)) :
    (placeR r - 640 ≤ placeR r' ∧ placeR r' ≤ placeR r + 640) ∧ ((hc r').L.toNat = (hc r).L.toNat ∨
      768 * (((hc r').L.toNat : Int) + 80) ≤ 3 * placeR r' + 768 + 2 * b0 ∧ 768 * (((hc r').L.toNat : Int) + 80) ≤ 3 * placeR r + 1920 + 2 * b0) := by
  obtain ⟨c, d, y, z, h1, hl, ht, hs, h2, h3, h4, h5, h6, h7⟩ := h.run
  have own {a : UInt16} (ha : a ∈ mine) := h1.drift.own a ha
  have eL : (hc c).L = (hc r).L := by simp only [hc, HC.L, own (a := 0x71A) (by decide), own (a := 0x71C) (by decide)]
  have eD : (hc c).D = (hc r).D := by
    simp only [hc, HC.D, HC.L, HC.P, own (a := 0x6D) (by decide), own (a := 0x86) (by decide), own (a := 0x71A) (by decide), own (a := 0x71C) (by decide)]
  have gc := h1.drift.hale g
  have S : Steer c := ⟨(h1.keep _ (by decide)).trans z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have wc : (hc c).L < 0xFF00 := by rw [eL]; exact world
  have ic : Inside c := by unfold Inside; rw [eD]; exact i
  obtain ⟨n1, n2, n3, n4, _⟩ := routine_gap h2 S ((h1.keep _ (by decide)).trans e8) wc ic
  obtain ⟨lr, hm⟩ := hc_moved h2.dry.spring
  have hd : hc d = scC (mvC (hc c) (speed c)) (c 0x723) lr := (agree_hc (h2.agree (steady h2.dry S))).trans hm
  have ok := speed_ok S.speed
  obtain ⟨_, k2, _⟩ := sn (hc c) (speed c) (c 0x723) lr ok S.edge wc ic eD hs
  rw [← hd] at k2
  have near {a : UInt16} (ha : a ∈ colliding.held) := h3.col.1 a ha
  obtain ⟨b1, b2⟩ := same_gap (r := d) (r' := y) fun a ha => near (by revert a; decide)
  have y57 : y 0x57 = speed c := (near (by decide)).trans n1
  have yL : (hc y).L = (hc d).L := by simp only [hc, HC.L, near (a := 0x71A) (by decide), near (a := 0x71C) (by decide)]
  obtain ⟨q1, q2⟩ := push_ways h4 h5 h7 (by rw [b1]; exact ⟨n3.1, n3.2.1⟩) (by rw [yL]; exact n4)
  rw [y57, b2, n2, (drift_gap h1.drift).2] at q2
  rw [n2, (drift_gap h1.drift).2] at b2
  rw [(drift_gap h1.drift).2] at n2
  rw [yL] at q1
  have wd := place_gap (r := d) (by omega) n4
  rw [eL, eD] at k2
  have k2 : (hc d).L.toNat = (hc r).L.toNat ∨ 30720 ≤ 384 * gap r + b0 ∧ 30720 ≤ 384 * gap d + b0 := k2.imp (congrArg _) fun h => h
  have L2 : (hc r').L.toNat = (hc d).L.toNat := congrArg _ q1
  have sb := (sv_16 (speed c) ok).2.1
  have pos : speed c < 128 → 0 ≤ sv (speed c) := fun h => by unfold sv; rw [ite_eq_left h]; omega
  have neg : speed c = 0 ∨ 128 ≤ speed c → sv (speed c) ≤ 0 := fun h => by
    unfold sv
    split
    · rename_i lt
      rcases h with h | h
      · rw [h]; decide
      · exact absurd h (UInt8.not_le.2 lt)
    · have := (speed c).toNat_lt; omega
  generalize speed c = v at *
  -- he falls back by 640 at most, and a push takes one pixel
  have back : (placeR r - 640 ≤ placeR r' ∧ placeR r' ≤ placeR r + 640) ∧ placeR d - 256 ≤ placeR r' ∧ placeR d ≤ placeR r + 640 := by
    rcases q2 with ⟨_, _, _, e2⟩ | ⟨_, _, ⟨u, _, e2⟩ | ⟨u, _, e2⟩⟩
    · omega
    · have := pos u; omega
    · have := neg u; omega
  exact ⟨back.1, k2.imp (fun k => by omega) fun k => by omega⟩

/-- **So it leads from `n` to `n + 1`.** `fast` is how far he can be. -/
theorem edge_core (h : SeeCore r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r) (sn : Scrolls b0 (hc r).D (r 0x755))
    (hb : 768 + 4 * b0 ≤ 3 * b) (fast : placeR r ≤ 10240 + 640 * n) (E : Edge l b n r) : Edge l b (n + 1) r' := by
  obtain ⟨_, m⟩ := edge_moves h g z0 e8 world i sn
  unfold Edge at *
  omega

/-- **Less than 16 pixels right of the edge** he has used up the frames. `l` is a place of the edge far to the left. -/
theorem Edge.beside (h : Edge l b n r) (close : gap r < 16) (world : (hc r).L < 0xFF03) (far : 256 * (l + 17 : Int) ≤ placeR r) : placeR r + 32770 ≤ 10240 + 640 * n + b := by
  have p := place_gap (r := r) (by omega) world
  rcases h with h | h <;> omega

/-- So up to frame 1272, ten moves behind the node, he is 16 pixels or more right of it. -/
theorem Edge.clear (h : Edge 2560 b n r) (hb : b ≤ 1024) (hn : n ≤ 1272) (world : (hc r).L < 0xFF03) (far : 3100 * 256 ≤ placeR r) : 16 ≤ gap r := by
  rcases Nat.lt_or_ge (gap r) 16 with l | l
  · have := h.beside l world (by omega); omega
  · exact l

/-- **At the node.** -/
theorem Edge.at_node (h : Edge 2560 b n r) (hb : b ≤ 1024) (hn : n ≤ 1262) (p : placeR r < 3155 * 256) : (hc r).L.toNat ≤ 3096 := by
  rcases h with h | h <;> omega

/-- **On the right side of the pole**, at pixel 3146 or more, he is in frame 1293 or later. -/
theorem Edge.late (h : Edge 2560 b n r) (hb : b ≤ 1024) (close : gap r < 16) (world : (hc r).L < 0xFF03) (p : 3146 * 256 ≤ placeR r) : 1293 ≤ n := by
  have := h.beside close world (by omega); omega

/-! ## Without a count -/

/-- **The screen's edge is at pixel 3096 or left of it.** Whoever is short of pixel 3176 keeps this, as the edge only moves when he is 80 pixels right of it. -/
def Rear (r : Ram) : Prop := (hc r).L.toNat ≤ 3096

theorem Edge.rear (h : Edge 2560 b n r) (hb : b ≤ 1024) (hn : n ≤ 1262) (p : placeR r < 3155 * 256) : Rear r := h.at_node hb hn p

theorem Rear.drift (h : Rear r) (d : Drift r r') : Rear r' := by
  have eL : (hc r').L = (hc r).L := by simp only [hc, HC.L, d.own 0x71A (by decide), d.own 0x71C (by decide)]
  unfold Rear; rw [eL]; exact h

/-- **A frame of normal control**, at any size, keeps it, if he is at pixel 3175.5 at most behind it: ten moves behind the node he is. -/
theorem Rear.next (E : Rear r) (h : SeeCore r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r)
    (sn : r 0x755 = r 0x86 - r 0x71C) (p : placeR r' ≤ 807168 + 640 * 9) : Rear r' := by
  obtain ⟨_, m⟩ := edge_moves h g z0 e8 world i (scrolls_seen sn)
  unfold Rear at *; omega

/-- **By the pole he is 16 pixels or more right of the edge**, so a grab turns him to the right. -/
theorem Rear.clear (h : Rear r) (i : gap r ≤ 240) (world : (hc r).L < 0xFF03) (p : 3112 * 256 ≤ placeR r) : 16 ≤ gap r := by
  have := place_gap i world
  unfold Rear at h; omega

#print axioms edge_moves
#print axioms Rear.next
#print axioms edge_core
#print axioms edge_drift
#print axioms Edge.clear
#print axioms Edge.at_node
#print axioms Edge.late
end Smb.Level.Surface.Wide
