import Smb.Level.Surface.ArcTable

/-!
# The arcs of a Mario who has not jumped: numbers only

Whoever has not jumped since the exit pipe (`Steer.Fresh`) has the gravity `$28`, on the way up and on the way down. So he falls slowly at first, and if he slipped off the top of the pole's block he
would be in its row for 10 frames: `FrontOf.Brisk` would be false. This file says from where he could get onto the block at all. `Origin` lists what sends him on his way right of pixel 2870:

* `any`: at pixel 2870 he may be anywhere, but he does not get higher than 115 pixels above the screen (`Skies.High`), and is not faster upwards than behind a stomp;
* `ledge`: he slips off the last stair, or bumps his head there, or a wall has let him go (from pixel 3041 on there is nothing to stand on but the floor and the block);
* `brick`: he breaks a brick left of pixel 3003;
* `stomp`: he stomps a goomba, with `$CE` at `$68` or more.

Two more are only for who has been hurt. Inside the stairs a wall can push him to the right for 39 frames while his picture shrinks, and he goes on from there as he was. But the hit costs 54 frames, and `n` is 402 at most: from a
late place he does not get to the pole in time. So the reach of these two and of `stomp` is a bound of the place and of `n` together.

* `shoved`: a wall has pushed him, and he rises with 720/256 pixels a frame at most;
* `kick`: he has bumped into something once he moves again.

`Origin.low`: from none of them is he on the block: when he can be at pixel 3156 he is at `$A5` or lower, or on the floor. `Origin.fast`: from pixel 3143.5 on he falls with 4 pixels a frame.

**Not known, and not proved here**: that a stomp needs `$CE` at `$68` or more (`high_stomp`: from `$64` he could still get onto the block), and that there is no brick in the columns 188 and 189.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Sim Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Soon

inductive Origin | any | ledge | brick | stomp | shoved | kick

/-- In 1/256 pixels. `any` is the arc that comes to rest at `$8D` above the screen. -/
def Origin.start : Origin → Start
  | .any => ⟨-0x7300 + 13582, -1024, 0x28, 0x28⟩
  | .ledge => ⟨0x3000, 0, 0x28, 0x28⟩
  | .brick => ⟨0x3000, -512, 0x28, 0x28⟩
  | .stomp => ⟨0x6800, -1024, 0x28, 0x28⟩
  | .shoved => ⟨0x3000, -720, 0x28, 0x28⟩
  | .kick => ⟨0x3000, -512, 0x28, 0x28⟩

/-- He is short of this place `m` frames later; `n` as in `Kind.reach`. -/
def Origin.reach (n m : Nat) : Origin → Int
  | .any => 2870 * 256 + 640 + 640 * m
  | .ledge => 3041 * 256 + 640 + 640 * m
  | .brick => 3003 * 256 + 640 + 640 * m
  | .stomp => 721792 + 128 * (n - m) + 640 * m
  | .shoved => 721792 + 128 * (n - m) + 640 * m
  | .kick => 723712 + 128 * (n - m) + 640 * m

variable {n : Nat} {r s q : Ram}

/-- **He is on one of these arcs.** -/
def Drifts (n : Nat) (r : Ram) : Prop := ∃ (k : Origin) (m : Nat), Above k.start m r ∧ placeR r < k.reach n m

/-- **One frame in the air.** `r` is where he is behind the frame; the screen's edge may have taken him along. -/
theorem Drifts.flight (h : Drifts n s) (f : Flight s q) (p : placeR r ≤ placeR s + 640 ∨ placeR r < 256 * (placeR s / 256 + 3)) : ∃ (k : Origin) (m : Nat), Above k.start m q ∧ placeR r < k.reach (n + 1) m := by
  obtain ⟨k, m, h, l⟩ := h
  refine ⟨k, m + 1, h.flight f (by cases k <;> decide) (by cases k <;> decide), ?_⟩
  cases k <;> simp only [Origin.reach] at l ⊢ <;> omega

/-- He only gets lower and faster. -/
theorem Start.since (a : Start) (d0 : 0 ≤ a.d) {M : Nat} {t w : Int} (h1 : t ≤ (a.at M).1) (h2 : w ≤ (a.at M).2) (w0 : 0 ≤ w) (w1 : w ≤ 1024) :
    ∀ m, M ≤ m → t ≤ (a.at m).1 ∧ w ≤ (a.at m).2 := by
  intro m hm
  obtain ⟨j, rfl⟩ := Nat.le.dest hm
  clear hm
  induction j with
  | zero => exact ⟨h1, h2⟩
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨?_, ?_⟩
    · show t ≤ (a.at (M + j)).1 + (a.at (M + j)).2; omega
    · show w ≤ min 1024 ((a.at (M + j)).2 + if (a.at (M + j)).2 < 0 then a.g else a.d)
      split <;> omega

private theorem any_table : ∀ V : Nat, V < 1025 → let a := Origin.any.start.at ((1024 - V) / 40); a.2 ≤ -(V : Int) ∧ 60 * (a.1 + 0x7300) ≤ ((V : Int) + 30) * (V + 30) := by native_decide
private theorem any_top : (Origin.any.start.at 25).1 ≤ -0x7300 ∧ (Origin.any.start.at 25).2 ≤ 0 := by native_decide

/-- **`any`**: left of pixel 2872.5, whoever is `High` and not faster upwards than behind a stomp. -/
theorem Drifts.any (h : Skies.High r) (v : -1024 ≤ fast r) (g : fast r < 0 → 0x28 ≤ (r 0x709).toNat) (d : 0x28 ≤ (r 0x70A).toNat) (p : placeR r < 735360) : Drifts n r := by
  obtain ⟨h1, h2⟩ := h.climb
  have g' : fast r < 0 → Origin.any.start.g ≤ (r 0x709).toNat := fun u => by have := g u; show (0x28 : Int) ≤ _; omega
  have d' : Origin.any.start.d ≤ (r 0x70A).toNat := by show (0x28 : Int) ≤ _; omega
  by_cases u : fast r < 0
  · have c := h2 (by
      unfold fast signed at u
      split at u
      · omega
      · rename_i k; exact UInt16.le_iff_toNat_le.1 (UInt16.not_lt.1 k))
    have e : fast r = ((cat (r 0x9F) (r 0x433)).toNat : Int) - 65536 := by
      unfold fast signed at u ⊢
      split at u
      · omega
      · rename_i k; rw [ite_eq_right k]
    generalize hw : (cat (r 0x9F) (r 0x433)).toNat = w at c e
    have t := any_table (65536 - w) (by omega)
    simp only at t
    refine ⟨.any, (1024 - (65536 - w)) / 40, ⟨?_, by omega, g', d'⟩, by simp only [Origin.reach]; omega⟩
    have c' : ((65536 - w : Nat) + 30 : Int) * ((65536 - w : Nat) + 30) ≤ 60 * ((tall r).toNat - 0x808D00 : Nat) := by exact_mod_cast c
    unfold drop; omega
  · refine ⟨.any, 25, ⟨Int.le_trans any_top.1 (by unfold drop; omega), Int.le_trans any_top.2 (by omega), g', d'⟩, by simp only [Origin.reach]; omega⟩

def Origin.back : Origin → Nat
  | .any => 113
  | .ledge => 46
  | .brick => 60
  | .stomp => 68
  | .shoved => 68
  | .kick => 59
/-- His speed `m` frames behind a start. -/
theorem Origin.speed (k : Origin) : ∀ m : Nat, min 1024 (k.start.w + 40 * m) ≤ (k.start.at m).2
  | 0 => by show _ ≤ k.start.w; omega
  | m + 1 => by
    have h := k.speed m
    have e : (k.start.at (m + 1)).2 = min 1024 ((k.start.at m).2 + 40) := by
      show min 1024 ((k.start.at m).2 + if (k.start.at m).2 < 0 then k.start.g else k.start.d) = _
      have g : k.start.g = 40 := by cases k <;> rfl
      have d : k.start.d = 40 := by cases k <;> rfl
      rw [g, d]; split <;> rfl
    rw [e]; omega
theorem Origin.back_low (k : Origin) : 0xA500 ≤ (k.start.at k.back).1 ∧ 1024 ≤ (k.start.at k.back).2 := by cases k <;> native_decide

/-- **At pixel 3156 he is below the top of the pole's block.** `p` is where he is behind the frame. -/
theorem Origin.low_at {p : Int} (h : ∃ (k : Origin) (m : Nat), Above k.start m r ∧ p < k.reach n m) (hn : n ≤ 402) (at_ : 807936 ≤ p) : 0xA500 ≤ drop r ∧ 1024 ≤ fast r := by
  obtain ⟨k, m, h, l⟩ := h
  have b : k.back ≤ m := by cases k <;> simp only [Origin.reach, Origin.back] at l ⊢ <;> omega
  have e := k.start.since (by cases k <;> decide) k.back_low.1 k.back_low.2 (by decide) (by decide) m b
  exact ⟨Int.le_trans e.1 h.t, Int.le_trans e.2 h.w⟩
theorem Origin.low (h : Drifts n r) (hn : n ≤ 402) (p : 807936 ≤ placeR r) : 0xA500 ≤ drop r ∧ 1024 ≤ fast r := Origin.low_at h hn p

def Origin.soon : Origin → Nat
  | .any => 108
  | .ledge => 41
  | .brick => 55
  | .stomp => 60
  | .shoved => 60
  | .kick => 58
theorem Origin.soon_fast (k : Origin) : -0x8000 ≤ (k.start.at k.soon).1 ∧ 1024 ≤ (k.start.at k.soon).2 := by cases k <;> native_decide

/-- **From pixel 3143.5 on he falls at 4 pixels a frame.** -/
theorem Origin.fast (h : Drifts n r) (hn : n ≤ 402) (p : 804736 ≤ placeR r) : 1024 ≤ fast r := by
  obtain ⟨k, m, h, l⟩ := h
  have b : k.soon ≤ m := by cases k <;> simp only [Origin.reach, Origin.soon] at l ⊢ <;> omega
  exact Int.le_trans (k.start.since (by cases k <;> decide) k.soon_fast.1 k.soon_fast.2 (by decide) (by decide) m b).2 h.w

/-- **The bound for the stomp is needed**: from `$CE` = `$64` he can be at pixel 3156 above the block's row, 68 frames later and with `n` = 402. -/
theorem high_stomp : ((⟨0x6400, -1024, 0x28, 0x28⟩ : Start).at 68).1 < 0xA500 ∧ 807936 < Origin.stomp.reach 402 68 := by native_decide

#print axioms Drifts.any
#print axioms Drifts.flight
#print axioms Origin.low_at
#print axioms Origin.fast
end Smb.Level.Surface.Arcs
