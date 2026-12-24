import Smb.Level.Play.LagMove

/-!
# Who has the screen far behind him comes late: he is hurt

While he is hurt `$785` stands still, and in most of these frames he does not move. Two things follow for the arithmetic of `Lag`:

* `Go.rest`: a frame in which he does not move is a movement too, with the speed that he has. `Sharp.back`: if the screen stands as well, it need not even count as one.
* `Sharp`: `Slow`, and `$785` has kept the screen for 15 movements at most. In 3 frames at most he moves while `$785` stands still. `Sharp.bump`: that is counted beforehand, as if `$785` were up to 3 higher, and costs 2
  movements. A push sets `$785` anew: `Slow.pushed`.
-/
namespace Smb.Level.Play.Lag
open Smb.Bound.Opening33 Smb.Bound.SpeedLink
variable {C : Course} {m k : Nat} {t P : Int} {a b c : Spot}

/-! ## `Sharp` -/

def Sharp (C : Course) (P : Int) (m : Nat) (a : Spot) : Prop := Lagging C.strict m a ∨ Stuck C P m a

theorem Stuck.wide (h : Stuck C.strict P m a) : Stuck C P m a := h.imp id fun ⟨m1, n, o, le, k, r⟩ => ⟨m1, n, o, le, k.wide, r⟩
theorem Slow.sharp (h : Slow C.strict P m a) : Sharp C P m a := h.imp id Stuck.wide
theorem Sharp.slow (h : Sharp C P m a) : Slow C P m a := h.imp Lagging.wide id
theorem Sharp.mono {n : Nat} (h : Sharp C P m a) (l : m ≤ n) : Sharp C P n a :=
  h.imp (·.mono l) (Or.imp id fun ⟨m1, n1, o, le, k⟩ => ⟨m1, n1, o, by omega, k⟩)

/-- One movement, and then nothing, a stop or a push up to `Course.wall`. -/
theorem Sharp.go (hP : C.wall + 2 ≤ P) (h : Sharp C P m a) (g : Go a c t) (p : b = c ∨ Halt c b ∨ Push C.wall c b) : Sharp C P (m + 1) b := by
  rcases h with h | h
  · rcases p with p | p | p
    · exact .inl (h.go g (.inl p))
    · exact .inl ((h.go g (.inl rfl)).halt p)
    · exact .inl (h.go g (.inr p))
  · exact .inr (h.go hP g (p.imp id (Or.imp id .inl)))
/-- Behind a push `$785` is new. -/
theorem Slow.pushed (hP : C.wall + 2 ≤ P) (h : Slow C P m a) (g : Go a c t) (p : Push C.wall c b) : Sharp C P (m + 1) b :=
  h.imp (·.pushed g p) fun h => h.go hP g (.inr (.inr (.inl p)))

theorem Stuck.timer (h : Stuck C P m a) : Stuck C P m { a with k := k } := h
/-- `$785` will stand still for 3 movements. -/
theorem Sharp.bump (h : Sharp C P m a) (k1 : 1 ≤ a.k) (hk : k ≤ a.k + 3) (hw : 3 ≤ C.wait) : Slow C P (m + 2) { a with k := k } :=
  h.elim (fun h => .inl (h.bump k1 hk hw)) fun h => Slow.mono (.inr h.timer) (by omega)
/-- `$785` may be lower. -/
theorem Lagging.less (h : Lagging C m a) (hk : k ≤ a.k) : Lagging C m { a with k := k } := by
  obtain ⟨K, f, i, j, x0, l0, le, h, r⟩ := h
  exact ⟨K, f, i, j, x0, l0, le, h, { r with timer := Nat.le_trans hk r.timer }⟩
theorem Slow.less (h : Slow C P m a) (hk : k ≤ a.k) : Slow C P m { a with k := k } := h.imp (·.less hk) (·.timer)

/-! ## The screen stands and he does not go to the right -/

/-- He may go back, or stand at the screen's left edge. -/
theorem Lagging.back {x : Int} (h : Lagging C m a) (e : x ≤ a.x ∨ x ≤ 256 * a.l + 255) : Lagging C m { a with x := x } := by
  obtain ⟨K, f, i, j, x0, l0, le, h, r⟩ := h
  have p := r.place; have q := r.rim; have d := r.dist
  unfold Spot.dist at d
  exact ⟨K, f, i, j, x0, l0, le, h, { r with place := by show x ≤ _; omega, dist := by show x / 256 - a.l ≤ _; omega }⟩
theorem Stuck.back {x : Int} (h : Stuck C P m a) (e : x ≤ a.x ∨ x ≤ 256 * a.l + 255) : Stuck C P m { a with x := x } :=
  h.imp id fun ⟨m1, n, o, le, k, y, l, w⟩ => ⟨m1, n, o, le, k, y, l, w.imp id fun ⟨j, jn, a1, a2, a3⟩ => ⟨j, jn, a1, e.elim (Int.le_trans · a2) (Int.le_trans · a1), a3⟩⟩
theorem Sharp.back {x : Int} (h : Sharp C P m a) (e : x ≤ a.x ∨ x ≤ 256 * a.l + 255) : Sharp C P m { a with x := x } := h.imp (·.back e) (·.back e)
theorem Slow.back {x : Int} (h : Slow C P m a) (e : x ≤ a.x ∨ x ≤ 256 * a.l + 255) : Slow C P m { a with x := x } := h.imp (·.back e) (·.back e)

theorem Stuck.halt (h : Stuck C P m a) (p : Halt a b) : Stuck C P m b := by
  have s := p.speed
  rcases h with l | ⟨m1, n, o, le, k, x, e, w⟩
  · exact .inl (by rw [p.screen]; exact l)
  · exact .inr ⟨m1, n, o, le, k, x, by rw [p.screen]; exact e, w.imp id fun ⟨j, jn, a1, a2, _⟩ => ⟨j, jn, by rw [p.screen]; exact a1, by rw [p.place]; exact a2, by omega⟩⟩
theorem Sharp.halt (h : Sharp C P m a) (p : Halt a b) : Sharp C P m b := h.imp (·.halt p) (·.halt p)

theorem Slow.halt (h : Slow C P m a) (p : Halt a b) : Slow C P m b := h.imp (·.halt p) (·.halt p)

/-- He is as he was, or stopped. -/
def Ease (a b : Spot) : Prop := b = a ∨ Halt a b
theorem Slow.ease (h : Slow C P m a) (p : Ease a b) : Slow C P m b := p.elim (fun e => by rw [e]; exact h) h.halt
theorem Sharp.ease (h : Sharp C P m a) (p : Ease a b) : Sharp C P m b := p.elim (fun e => by rw [e]; exact h) h.halt

/-! ## A frame in which he does not move -/

section
set_option maxHeartbeats 4000000
theorem law_cool (x : X) (g : gait x = true) (h : hot x = false) : base x < 0x8000 + 7168 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [base, gait, hot, bne] at *
  bv_decide
theorem law_rush (x : X) (h : rushed x = true) : x.v = 0 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [rushed] at *
  bv_decide
end

/-- **He does not move**: `y` is his speed as it was, or he has been stopped. -/
theorem Go.rest {x y : X} {k k' : Nat} {X L X' L' : Int} (g : gait x = true) (ok : speedOk x.v = true) (hy : y = x ∨ y = still x)
    (screen : L ≤ L') (moves : L' = L ∨ 73 ≤ X' / 256 - L') (kept : 2 ≤ k → L' = L) (place : X' ≤ X ∨ X' ≤ 256 * L' + 255) (runs : k' ≤ k - 1) :
    Go (spotX X L k x) (spotX X' L' k' y) (swift x) := by
  have bx := base_nat ok
  have sx : swift x = (base x).toNat - 0x8000 := rfl
  have n0 := owe_nat x
  have f0 := x.f.toNat_lt
  obtain ⟨_, o, w, _, o1, _, q⟩ := law_still x g
  have one : x.v ≠ 0 → (owe x).toNat ≤ 1 := fun h => UInt16.le_iff_toNat_le.1 (o1 h)
  have zero : x.v = 0 → swift x = x.f.toNat := fun h => by
    rw [swift_of (by rw [h]; decide), h, show (0 : UInt8).toNat = 0 from rfl]; omega
  have oy : owe y = owe x := hy.elim (congrArg owe) fun h => (congrArg owe h).trans o
  have wy : hot y = hot x := hy.elim (congrArg hot) fun h => (congrArg hot h).trans w
  have sy : swift y = swift x ∨ 0 ≤ swift y ∧ swift y ≤ 255 ∧ (owe y).toNat ≤ 1 := by
    rcases hy with rfl | rfl
    · exact .inl rfl
    · by_cases h : x.v = 0
      · exact .inl (by rw [swift_still, zero h])
      · exact .inr ⟨by rw [swift_still]; omega, by rw [swift_still]; omega, by rw [o]; exact one h⟩
  refine ⟨screen, moves, kept, fun _ => ?_, ?_, fun _ => ?_, sy, ?_, by omega, by show swift x ≤ max (swift x) 0 + 456; omega, fun h => ?_, fun _ => ?_, fun _ _ => .inr ?_, by show -swift x ≤ max (-swift x) 0 + 456; omega,
    fun h => .inl (wy.symm.trans h), fun h => ?_, fun h => ?_, runs⟩
  · show X' / 256 - L' ≤ X / 256 - L ∨ X' / 256 - L' ≤ 116
    omega
  · show X' ≤ X + 16 * max 0 (swift x / 256) ∨ X' ≤ 256 * L' + 255
    omega
  · exact place.imp id .inl
  · show (owe y).toNat ≤ 2 ∧ (256 ≤ swift x → (owe y).toNat ≤ 1)
    rw [oy]
    exact ⟨n0, fun h => one fun z => by have := zero z; omega⟩
  · have z := zero (law_rush x h)
    show swift x + 152 * ((owe y).toNat : Int) ≤ 863 ∧ swift x + 40 * ((owe y).toNat : Int) ≤ 751
    rw [oy]; omega
  · show swift x + 152 * ((owe y).toNat : Int) ≤ max (swift x) 0 + 152 * ((owe x).toNat : Int) + 456 ∧ swift x + 40 * ((owe y).toNat : Int) ≤ max (swift x) 0 + 40 * ((owe x).toNat : Int) + 456
    rw [oy]; omega
  · show swift x + 152 * ((owe y).toNat : Int) ≤ max (swift x) 0 + 152 * ((owe x).toNat : Int) + (if hot x then 416 else 304) ∧
      swift x + 40 * ((owe y).toNat : Int) ≤ max (swift x) 0 + 40 * ((owe x).toNat : Int) + 416
    rw [oy]; split <;> omega
  · have c := UInt16.lt_iff_toNat_lt.1 (law_cool x g (wy.symm.trans h))
    simp only [show (0x8000 + 7168 : UInt16).toNat = 39936 from rfl] at c; omega
  · rcases hy with rfl | rfl
    · exact .inl h
    · refine (q h).imp id (Or.imp (fun p => ?_) fun p => ?_)
      · have p := UInt16.le_iff_toNat_le.1 p; simp only [show (0x8000 + 6400 : UInt16).toNat = 39168 from rfl] at p; omega
      · have p := UInt16.lt_iff_toNat_lt.1 p; simp only [show (0x8000 - 6144 : UInt16).toNat = 26624 from rfl] at p; omega

#print axioms Go.rest
#print axioms Sharp.bump
end Smb.Level.Play.Lag
