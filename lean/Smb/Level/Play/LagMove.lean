import Smb.Level.Play.LagStuck
import Smb.Level.Play.LagLaws

/-!
# Who has the screen far behind him comes late: the physics gives what `Go` asks for

`spotX`: the `Spot` of the six cells of his speed, with a place, a screen's edge and `$785`. `Go.of`: with the laws of `LagLaws`, a run of the physics is `Go` as far as the speed goes; the place and the screen are premises here.
`Halt.of`: his speed `$57` set to 0. `Push.of`: the same with a push.
-/
namespace Smb.Level.Play.Lag
open Smb.Bound.Opening33 Smb.Bound.SpeedLink

/-- His speed with its fraction and its sign, in 1/256. -/
def swift (x : X) : Int := (base x).toNat - 0x8000
def spotX (x l : Int) (k : Nat) (y : X) : Spot := ⟨x, l, swift y, k, (owe y).toNat, rushed y, hot y⟩

theorem fwd_nat (x : X) : ((fwd x).toNat : Int) = max (swift x) 0 + 0x8000 := by
  unfold fwd swift
  split <;> rename_i h
  · have := UInt16.lt_iff_toNat_lt.1 h; simp only [show (0x8000 : UInt16).toNat = 32768 from rfl] at *; omega
  · have := UInt16.le_iff_toNat_le.1 (UInt16.not_lt.1 h); simp only [show (0x8000 : UInt16).toNat = 32768 from rfl] at *; omega

theorem swift_of {x : X} (h : x.v < 128) : swift x = 256 * x.v.toNat + x.f.toNat := by
  have h := UInt8.lt_iff_toNat_lt.1 h
  have f := x.f.toNat_lt
  simp only [show (128 : UInt8).toNat = 128 from rfl] at h
  unfold swift base
  rw [UInt16.toNat_add, UInt16.toNat_add, UInt16.toNat_mul]
  simp only [UInt8.toNat_toUInt16, show (256 : UInt16).toNat = 256 from rfl, show (0x8000 : UInt16).toNat = 32768 from rfl]; omega
theorem swift_neg {x : X} (h : 128 ≤ x.v) : swift x < 0 := by
  have : base x < 0x8000 := by obtain ⟨v, f, _, _, _, _⟩ := x; simp only [base] at *; bv_decide
  have := UInt16.lt_iff_toNat_lt.1 this
  simp only [show (0x8000 : UInt16).toNat = 32768 from rfl] at this; unfold swift; omega
theorem swift_still (x : X) : swift (still x) = x.f.toNat := by
  rw [swift_of (show (still x).v < 128 from (by decide : (0 : UInt8) < 128)), show (still x).v.toNat = 0 from rfl, show (still x).f = x.f from rfl]; omega
theorem swift_slow {x : X} : swift x ≤ 255 ↔ x.v = 0 ∨ 128 ≤ x.v := by
  by_cases h : x.v < 128
  · have e := swift_of h
    have f := x.f.toNat_lt
    have z : x.v = 0 ↔ x.v.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.1 h⟩
    have : ¬ 128 ≤ x.v := UInt8.not_le.2 h
    simp only [this, or_false, z]; omega
  · have h := UInt8.not_lt.1 h
    have := swift_neg h
    exact ⟨fun _ => .inr h, fun _ => by omega⟩

section
variable {x : X} {st lr area ab timer sb coll v : UInt8}

theorem base_after : base (after x st lr area ab timer sb coll (stepX x st lr area ab timer 8 sb coll).v) = base (stepX x st lr area ab timer 8 sb coll) := rfl

private theorem nat_le {a b : UInt16} (h : a ≤ b) : a.toNat ≤ b.toNat := UInt16.le_iff_toNat_le.1 h
theorem owe_nat (x : X) : (owe x).toNat ≤ 2 := by
  have : owe x ≤ 2 := by obtain ⟨v, f, a, b, _, _⟩ := x; simp only [owe]; bv_decide
  exact nat_le this
theorem base_nat (ok : speedOk x.v = true) : 22528 ≤ (base x).toNat ∧ (base x).toNat ≤ 43263 := by
  have : 22528 ≤ base x ∧ base x ≤ 43263 := by obtain ⟨v, f, _, _, _, _⟩ := x; simp only [base, speedOk] at *; bv_decide
  exact ⟨nat_le this.1, nat_le this.2⟩

theorem still_owes (g : gait x = true) : Halt (spotX X' L' k' x) (spotX X' L' k' (still x)) := by
  obtain ⟨_, o, w, o2, o1, _, q⟩ := law_still x g
  have f := x.f.toNat_lt
  refine ⟨rfl, rfl, rfl, by show 0 ≤ swift _ ∧ swift _ ≤ 255; rw [swift_still]; omega, ?_, w, fun h => ?_⟩
  · show swift _ ≤ swift _ ∧ (owe _).toNat = (owe _).toNat ∨ swift _ < 0 ∧ (owe _).toNat ≤ 1
    rw [swift_still, o]
    by_cases h : x.v < 128
    · exact .inl ⟨by rw [swift_of h]; omega, rfl⟩
    · have h := UInt8.not_lt.1 h
      exact .inr ⟨swift_neg h, nat_le (o1 fun e => by rw [e] at h; exact absurd h (by decide))⟩
  · rcases q h with q | q | q
    · exact .inl q
    · have := nat_le q; simp only [show (0x8000 + 6400 : UInt16).toNat = 39168 from rfl] at this
      exact .inr (.inl (by show _ ≤ swift x; unfold swift; omega))
    · have := UInt16.lt_iff_toNat_lt.1 q; simp only [show (0x8000 - 6144 : UInt16).toNat = 26624 from rfl] at this
      exact .inr (.inr (by show swift x < _; unfold swift; omega))

/-- **The physics is `Go`.** -/
theorem Go.of {X L X' L' : Int} {k k' : Nat} (g : gait x = true) (ok : speedOk x.v = true) (p : pressed st lr sb) (hv : v = (stepX x st lr area ab timer 8 sb coll).v ∨ v = 0)
    (screen : L ≤ L') (moves : L' = L ∨ 73 ≤ X' / 256 - L') (kept : 2 ≤ k → L' = L) (follow : k ≤ 1 → X' / 256 - L' ≤ X / 256 - L ∨ X' / 256 - L' ≤ 116)
    (place : X' ≤ X + 16 * (if (stepX x st lr area ab timer 8 sb coll).v < 128 then (stepX x st lr area ab timer 8 sb coll).v.toNat else 0 : Nat) ∨ X' ≤ 256 * L' + 255)
    (stop : v = 0 ∨ 128 ≤ v → X' ≤ X ∨ X' ≤ 256 * L' + 255 ∨ X' / 256 - L' = 239) (runs : k' ≤ k - 1) :
    Go (spotX X L k x) (spotX X' L' k' (after x st lr area ab timer sb coll v)) (swift (stepX x st lr area ab timer 8 sb coll)) := by
  have l1 := law_slow x st lr area ab timer sb coll g ok p
  have l2 := law_fast x st lr area ab timer sb coll g ok p
  have l3 := law_range x st lr area ab timer sb coll ok
  have l4 := law_hot x st lr area ab timer sb coll g ok p v hv
  have gy := law_gait x st lr area ab timer sb coll g ok p _ (.inl rfl)
  have e : base (after x st lr area ab timer sb coll (stepX x st lr area ab timer 8 sb coll).v) = base (stepX x st lr area ab timer 8 sb coll) := rfl
  have hc : after x st lr area ab timer sb coll v = after x st lr area ab timer sb coll (stepX x st lr area ab timer 8 sb coll).v ∨
      after x st lr area ab timer sb coll v = still (after x st lr area ab timer sb coll (stepX x st lr area ab timer 8 sb coll).v) ∧ (stepX x st lr area ab timer 8 sb coll).v ≠ 0 := by
    by_cases h : v = (stepX x st lr area ab timer 8 sb coll).v
    · exact .inl (by rw [h])
    · have h0 := hv.resolve_left h
      exact .inr ⟨by rw [h0]; rfl, fun k => h (h0.trans k.symm)⟩
  have ow : (owe (after x st lr area ab timer sb coll v)) = owe (after x st lr area ab timer sb coll (stepX x st lr area ab timer 8 sb coll).v) := by
    rcases hc with h | ⟨h, _⟩ <;> rw [h]
    exact (law_still _ gy).2.1
  have o1 : (stepX x st lr area ab timer 8 sb coll).v ≠ 0 → (owe (after x st lr area ab timer sb coll (stepX x st lr area ab timer 8 sb coll).v)).toNat ≤ 1 :=
    fun h => nat_le ((law_still _ gy).2.2.2.2.1 h)
  simp only [] at l1 l2 l3 l4
  generalize hy : after x st lr area ab timer sb coll (stepX x st lr area ab timer 8 sb coll).v = y at *
  generalize hz : after x st lr area ab timer sb coll v = z at *
  have vz : z.v = v := by rw [← hz]; rfl
  generalize stepX x st lr area ab timer 8 sb coll = w at *
  -- all in numbers
  have bx := base_nat ok
  have n0 := owe_nat x
  have n1 := owe_nat y
  have f0 := fwd_nat x
  have sx : swift x = (base x).toNat - 0x8000 := rfl
  have sw : swift w = (base w).toNat - 0x8000 := rfl
  have c1 : (0x8000 : UInt16).toNat = 32768 := rfl
  have num (q : UInt16) (hq : q.toNat ≤ 2) : (152 * q).toNat = 152 * q.toNat ∧ (40 * q).toNat = 40 * q.toNat := by
    rw [UInt16.toNat_mul, UInt16.toNat_mul]; simp only [show (152 : UInt16).toNat = 152 from rfl, show (40 : UInt16).toNat = 40 from rfl]; omega
  have m0 := num _ n0
  have m1 := num _ n1
  obtain ⟨t1, t2, t3⟩ := l3
  have t1 := nat_le t1
  have t2 := nat_le t2
  have t3 := nat_le t3
  rw [UInt16.toNat_add] at t2 t3
  have fx : (fwd x).toNat ≤ 43263 := by omega
  have low : (if base x < 0x8000 then base x else (0x8000 : UInt16)).toNat = min (base x).toNat 32768 := by
    split <;> rename_i h
    · have := UInt16.lt_iff_toNat_lt.1 h; omega
    · have := UInt16.le_iff_toNat_le.1 (UInt16.not_lt.1 h); omega
  rw [low] at t3
  simp only [show (0x8000 + 10495 : UInt16).toNat = 43263 from rfl, show (456 : UInt16).toNat = 456 from rfl] at t1 t2 t3
  have sums (r q : UInt16) (hr : r.toNat ≤ 43263) (hq : q.toNat ≤ 2) :
      (r + 152 * q).toNat = r.toNat + 152 * q.toNat ∧ (r + 40 * q).toNat = r.toNat + 40 * q.toNat := by
    have := num q hq
    rw [UInt16.toNat_add, UInt16.toNat_add]; omega
  have a1 := sums _ _ (show (base w).toNat ≤ 43263 by omega) n1
  have a0 := sums _ _ fx n0
  have plus (r u : UInt16) (h : r.toNat ≤ 43600) (h' : u.toNat ≤ 456) : (r + u).toNat = r.toNat + u.toNat := by rw [UInt16.toNat_add]; omega
  obtain ⟨u1, u2, u3, u4⟩ := l2
  refine ⟨screen, moves, kept, follow, ?_, ?_, ?_, ?_, by omega, by show swift w ≤ max (swift x) 0 + 456; omega, fun q => ?_, fun q => ?_, fun q s => ?_, by show -swift w ≤ max (-swift x) 0 + 456; omega, fun h => ?_, fun h => ?_, fun h => ?_, runs⟩
  · show X' ≤ X + 16 * max 0 (swift w / 256) ∨ X' ≤ 256 * L' + 255
    refine place.imp (fun h => ?_) id
    split at h <;> rename_i k
    · have := swift_of k; have := w.f.toNat_lt; omega
    · omega
  · intro h
    exact stop (by rw [← vz]; exact swift_slow.1 h)
  · show swift z = swift w ∨ 0 ≤ swift z ∧ swift z ≤ 255 ∧ (owe z).toNat ≤ 1
    rcases hc with h | ⟨h, k⟩
    · exact .inl (by rw [h]; unfold swift; rw [e])
    · refine .inr ?_
      rw [ow, h, swift_still]
      have := y.f.toNat_lt; have := o1 k; omega
  · show (owe z).toNat ≤ 2 ∧ (256 ≤ swift w → (owe z).toNat ≤ 1)
    rw [ow]
    refine ⟨n1, fun h => nat_le (u4 (UInt16.le_iff_toNat_le.2 ?_))⟩
    rw [show (0x8000 + 256 : UInt16).toNat = 33024 from rfl]; omega
  · show swift w + 152 * ((owe z).toNat : Int) ≤ 863 ∧ swift w + 40 * ((owe z).toNat : Int) ≤ 751
    rw [ow]
    obtain ⟨p1, p2⟩ := u2 q
    have p1 := nat_le p1; have p2 := nat_le p2
    simp only [show (0x8000 + 863 : UInt16).toNat = 33631 from rfl, show (0x8000 + 751 : UInt16).toNat = 33519 from rfl] at p1 p2; omega
  · show swift w + 152 * ((owe z).toNat : Int) ≤ max (swift x) 0 + 152 * ((owe x).toNat : Int) + 456 ∧ swift w + 40 * ((owe z).toNat : Int) ≤ max (swift x) 0 + 40 * ((owe x).toNat : Int) + 456
    rw [ow]
    obtain ⟨p1, p2⟩ := u1 q
    have p1 := nat_le p1; have p2 := nat_le p2
    rw [plus (fwd x + 152 * owe x) 456 (by omega) (by decide)] at p1
    rw [plus (fwd x + 40 * owe x) 456 (by omega) (by decide)] at p2
    simp only [show (456 : UInt16).toNat = 456 from rfl] at p1 p2; omega
  · have s : swift x < 6400 := s
    have l1 := l1 q (UInt16.lt_iff_toNat_lt.2 (by rw [show (0x8000 + 6400 : UInt16).toNat = 39168 from rfl]; omega))
    show swift x < 0 ∧ swift w ≤ 455 ∧ (owe z).toNat ≤ 1 ∨ swift w + 152 * ((owe z).toNat : Int) ≤ max (swift x) 0 + 152 * ((owe x).toNat : Int) + (if hot x then 416 else 304) ∧
      swift w + 40 * ((owe z).toNat : Int) ≤ max (swift x) 0 + 40 * ((owe x).toNat : Int) + 416
    rw [ow]
    refine l1.imp (fun ⟨p1, p2, p3⟩ => ?_) fun ⟨p1, p2⟩ => ?_
    · have p1 := UInt16.lt_iff_toNat_lt.1 p1; have p2 := nat_le p2; have p3 := nat_le p3
      simp only [show (0x8000 + 455 : UInt16).toNat = 33223 from rfl, show (1 : UInt16).toNat = 1 from rfl] at p2 p3
      exact ⟨by omega, by omega, p3⟩
    · have p1 := nat_le p1; have p2 := nat_le p2
      rw [plus (fwd x + 152 * owe x) (if hot x then 416 else 304) (by omega) (by split <;> decide)] at p1
      rw [plus (fwd x + 40 * owe x) 416 (by omega) (by decide)] at p2
      simp only [show (416 : UInt16).toNat = 416 from rfl] at p2
      refine ⟨?_, by omega⟩
      cases hh : hot x <;> rw [hh] at p1 <;> simp only [Bool.false_eq_true, ite_true, ite_false, show (416 : UInt16).toNat = 416 from rfl, show (304 : UInt16).toNat = 304 from rfl] at p1 ⊢ <;> omega
  · refine (l4.1 h).imp id (Or.imp (fun p1 => ?_) fun p1 => ?_)
    · have p1 := nat_le p1; simp only [show (0x8000 + 7168 : UInt16).toNat = 39936 from rfl] at p1; omega
    · have p1 := UInt16.lt_iff_toNat_lt.1 p1; simp only [show (0x8000 - 6912 : UInt16).toNat = 25856 from rfl] at p1; omega
  · have p1 := UInt16.lt_iff_toNat_lt.1 (l4.2.1 h); simp only [show (0x8000 + 7168 : UInt16).toNat = 39936 from rfl] at p1; omega
  · refine (l4.2.2 h).imp id (Or.imp (fun p1 => ?_) fun p1 => ?_)
    · have p1 := nat_le p1; simp only [show (0x8000 + 6400 : UInt16).toNat = 39168 from rfl] at p1; omega
    · have p1 := UInt16.lt_iff_toNat_lt.1 p1; simp only [show (0x8000 - 6144 : UInt16).toNat = 26624 from rfl] at p1; omega

/-- **A push** sets `$57` to 0 and `$785` to 16. -/
theorem Push.of {X X' L : Int} {k k' : Nat} {W : Int} (g : gait x = true) (hk : k' ≤ 16) (way : (x.v = 0 ∨ 128 ≤ x.v) ∧ X' = X + 256 ∨ X' = X - 256) (wall : X' < 256 * (W + 1)) :
    Push W (spotX X L k x) (spotX X' L k' (still x)) := by
  have h := still_owes (X' := X) (L' := L) (k' := k) g
  obtain ⟨_, o, w, _, _, fine, _⟩ := law_still x g
  refine ⟨way.imp (fun h => ⟨swift_slow.2 h.1, h.2⟩) id, rfl, h.speed, hk, owe_nat _, fun c => ?_, h.quick, w, wall⟩
  have c : hot x = false := w.symm.trans c
  show swift (still x) + 152 * ((owe (still x)).toNat : Int) ≤ 456
  rw [o, swift_still]
  have f := x.f.toNat_lt
  have n := owe_nat x
  by_cases z : x.v = 0
  · have := nat_le (fine c z)
    rw [UInt16.toNat_add, UInt16.toNat_mul] at this
    simp only [UInt8.toNat_toUInt16, show (152 : UInt16).toNat = 152 from rfl, show (456 : UInt16).toNat = 456 from rfl] at this; omega
  · have := nat_le ((law_still x g).2.2.2.2.1 z)
    simp only [show (1 : UInt16).toNat = 1 from rfl] at this; omega
end

#print axioms Go.of
#print axioms Push.of
end Smb.Level.Play.Lag
