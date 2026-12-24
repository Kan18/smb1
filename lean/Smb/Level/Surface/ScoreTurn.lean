import Smb.Level.Surface.ScoreKit
import Smb.Level.Surface.LateFrame

/-!
# The goombas' scores in the enemies' turns

`Slot k C r`: slot `k` holds a sort `q`, and `C q n` for the time `n` of its number. What is followed is `q.worth`, how often it can still get a new time, and one more as long as the points are still to be added
(`bit n`), against a bound `w`. With the time `t` at the start of the frame: `Fresh`, nothing has happened yet; `Burnt`, behind the fireballs; `Turned`, behind its own turn; `Paid`, behind its number.

Every theorem takes its check as a premise, so nothing here waits for the slow ones.
-/
namespace Smb.Level.Surface.Score
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

variable {k : Foe} {r r' : Ram} {c : Plan.Core} {z t w : Nat} {q q' : Goon}

/-- It can score three times while it walks: as it is trodden flat, as a fireball hits the flat one, and as the defeated one is erased below the screen. -/
def Goon.worth : Goon → Nat | .walk | .woke => 3 | .flat | .stuck => 2 | .dead | .limp => 1 | _ => 0
/-- The points are added at `$2B`. -/
def bit (n : Nat) : Nat := if 0x2B ≤ n then 1 else 0
/-- In this frame they were, or the slot has a new number: the time has gone on from `$2B`. -/
def rung (t n : Nat) : Nat := if t = 0x2B ∧ n ≠ 0x2B then 1 else 0

def Slot (k : Foe) (C : Goon → Nat → Prop) (r : Ram) : Prop := ∃ q : Goon, Has (q.cells k) r ∧ C q (r (numT k)).toNat
/-- On its feet, and flat. -/
def Goon.foot : Goon → Bool | .walk | .woke => true | _ => false
def Goon.low : Goon → Bool | .flat | .stuck => true | _ => false
/-- It was flat at the start of the frame, that is, its state `z` was 4, and it is on its feet: then its worth has gone up by one. -/
def lift (z : Nat) (q : Goon) : Nat := if z = 4 ∧ q.foot = true then 1 else 0
/-- What the state at the start of the frame says of a sort that has not been in its turn. -/
def Fits (z : Nat) (q : Goon) : Prop := (q.foot = true → z ≠ 4) ∧ (q.low = true → z = 4)
def Fresh (z t w : Nat) (q : Goon) (n : Nat) : Prop := n = t ∧ Fits z q ∧ q.worth + bit n ≤ w
def Burnt (z t w : Nat) (q : Goon) (n : Nat) : Prop := Fresh z t w q n ∨ n = 0x30 ∧ (q = .limp ∨ q = .off) ∧ q.worth + 1 + bit t ≤ w
def Turned (z t w : Nat) (q : Goon) (n : Nat) : Prop := n = t ∧ q.worth + bit n ≤ w + lift z q ∨ n = 0x30 ∧ q.worth + 1 + bit t ≤ w + lift z q
def Paid (z t w : Nat) (q : Goon) (n : Nat) : Prop := q.worth + bit n + rung t n ≤ w + lift z q

theorem Slot.imp {C D : Goon → Nat → Prop} (h : Slot k C r) (f : ∀ q n, C q n → D q n) : Slot k D r := let ⟨q, a, b⟩ := h; ⟨q, a, f _ _ b⟩

/-! ## Cells -/

def bend : VS := .set [8, 0xF8]
theorem numT_val : ∀ k : Foe, numT k ≠ k.speed := by decide

/-- Its cells as they are, its speed perhaps turned round. -/
theorem Goon.near (h : Has (q.cells k) r) (e : ∀ a ∈ slotL k, r' a = r a) (s : r' k.speed = r k.speed ∨ bend.mem (r' k.speed) = true) : Has (q.cells k) r' := by
  have e1 : r' k.on = r k.on := e _ (by simp [slotL])
  have e2 : r' k.kind = r k.kind := e _ (by simp [slotL])
  have e3 : r' k.state = r k.state := e _ (by simp [slotL])
  have e4 : r' (numT k) = r (numT k) := e _ (by simp [slotL])
  have sp (h : bend.mem (r k.speed) = true) : bend.mem (r' k.speed) = true := s.elim (fun s => by rw [s]; exact h) id
  intro d hd
  have o := h d hd
  cases q <;> simp only [Goon.cells, footC, paceC, early, newC, some_, deadC, offC, flagC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  · rcases hd with rfl | rfl | rfl | rfl | rfl
    · rw [e1]; exact o
    · rw [e2]; exact o
    · rw [e3]; exact o
    · exact sp o
    · rw [e4]; exact o
  · rcases hd with rfl | rfl | rfl | rfl | rfl
    · rw [e1]; exact o
    · rw [e2]; exact o
    · rw [e3]; exact o
    · exact sp o
    · rw [e4]; exact o
  · rcases hd with rfl | rfl | rfl | rfl | rfl
    · rw [e1]; exact o
    · rw [e2]; exact o
    · rw [e3]; exact o
    · exact sp o
    · rw [e4]; exact o
  · rcases hd with rfl | rfl | rfl | rfl | rfl
    · rw [e1]; exact o
    · rw [e2]; exact o
    · rw [e3]; exact o
    · exact sp o
    · rw [e4]; exact o
  · rcases hd with rfl | rfl | rfl | rfl
    · rw [e1]; exact o
    · rw [e2]; exact o
    · rw [e3]; exact o
    · rw [e4]; exact o
  · rcases hd with rfl | rfl | rfl | rfl
    · rw [e1]; exact o
    · rw [e2]; exact o
    · rw [e3]; exact o
    · rw [e4]; exact o
  · rcases hd with rfl | rfl
    · rw [e1]; exact o
    · rw [e4]; exact o
  · rcases hd with rfl | rfl | rfl
    · rw [e1]; exact o
    · rw [e2]; exact o
    · rw [e4]; exact o

theorem Slot.near {C : Goon → Nat → Prop} (h : Slot k C r) (e : ∀ a ∈ slotL k, r' a = r a) (s : r' k.speed = r k.speed ∨ bend.mem (r' k.speed) = true) : Slot k C r' := by
  obtain ⟨q, a, b⟩ := h
  exact ⟨q, q.near a e s, by rw [e (numT k) (by simp [slotL])]; exact b⟩

theorem soon_iff : Has (early k) r ↔ (r (numT k)).toNat < 0x30 := by
  have e : (r (numT k) < 0x30) ↔ (r (numT k)).toNat < 0x30 := UInt8.lt_iff_toNat_lt
  exact ⟨fun h => e.1 (by simpa using mem_bytes.1 (h _ (List.mem_singleton.2 rfl))), fun h d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simpa using e.2 h)⟩
theorem late_iff : Has (some_ k) r ↔ (r (numT k)).toNat ≤ 0x30 := by
  have e : (r (numT k) ≤ 0x30) ↔ (r (numT k)).toNat ≤ 0x30 := UInt8.le_iff_toNat_le
  exact ⟨fun h => e.1 (by simpa using mem_bytes.1 (h _ (List.mem_singleton.2 rfl))), fun h d hd => by rw [List.mem_singleton.1 hd]; exact mem_bytes.2 (by simpa using e.2 h)⟩

/-- The time of a goomba whose number moves. -/
theorem Goon.soon (h : Has (q.cells k) r) (u : q = .walk ∨ q = .flat ∨ q = .dead) : (r (numT k)).toNat < 0x30 := by
  rcases u with rfl | rfl | rfl <;> exact soon_iff.1 h.right
theorem new_iff : Has (newC k) r ↔ (r (numT k)).toNat = 0x30 := by
  constructor
  · intro h
    have e : r (numT k) = 0x30 := by simpa [VS.mem] using h _ (List.mem_singleton.2 rfl)
    rw [e]; rfl
  · intro h d hd
    have e : r (numT k) = 0x30 := UInt8.toNat_inj.1 h
    rw [List.mem_singleton.1 hd]; simp [VS.mem, e]
/-- The time of one whose number is new. -/
theorem Goon.fresh (h : Has (q.cells k) r) (u : q = .woke ∨ q = .stuck ∨ q = .limp) : (r (numT k)).toNat = 0x30 := by
  rcases u with rfl | rfl | rfl <;> exact new_iff.1 h.right
theorem Goon.late_ (h : Has (q.cells k) r) : (r (numT k)).toNat ≤ 0x30 := by
  cases q
  · exact Nat.le_of_lt (Goon.soon h (.inl rfl))
  · exact Nat.le_of_lt (Goon.soon h (.inr (.inl rfl)))
  · exact Nat.le_of_eq (Goon.fresh h (.inl rfl))
  · exact Nat.le_of_eq (Goon.fresh h (.inr (.inl rfl)))
  · exact Nat.le_of_lt (Goon.soon h (.inr (.inr rfl)))
  · exact Nat.le_of_eq (Goon.fresh h (.inr (.inr rfl)))
  · exact late_iff.1 h.right
  · exact late_iff.1 h.right

/-- The slots 2 to 5, as `Herd` has them; and of the slots 2 to 4 none has a number. -/
structure Others (r : Ram) : Prop where
  rest : ∀ k ∈ ([2, 3, 4] : List Foe), Has (offC k) r ∨ Has (flagC k) r
  six : Has (offC 5) r ∨ Has itemK r
  none : ∀ k ∈ ([2, 3, 4] : List Foe), r (numT k) = 0
theorem Others.same (h : Others r) (e : ∀ a ∈ calm, r' a = r a) : Others r' := by
  refine ⟨fun k hk => ?_, ?_, fun k hk => ?_⟩
  · have e' : r' k.on = r k.on ∧ r' k.kind = r k.kind := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> exact ⟨e _ (by decide), e _ (by decide)⟩
    exact (h.rest k hk).imp (fun h => h.same (by simp [offC, e'.1])) (fun h => h.same (by simp [flagC, e'.1, e'.2]))
  · exact h.six.imp (fun h => h.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e _ (by decide)) (fun h => h.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e _ (by decide))
  · have : r' (numT k) = r (numT k) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> exact e _ (by decide)
    rw [this]; exact h.none k hk

/-! ## A way with several ends -/

theorem ways {hints : String} {pc e : UInt16} {s : UInt8} {x x' : VS} {cs : List LCase} {q : LCase} (hp : late.looseOk hints x x' pc e s cs = true) (hq : q ∈ cs) (sv : ∀ a ∈ bodyStack, a ∈ q.held)
    (h : Here pc s x c) (k : Has q.pre c.p.ram) :
    Thru late.spec V c fun c' => Here e s x' c' ∧ (∃ l ∈ q.posts, Has l c'.p.ram) ∧ ({ held := q.held, loose := q.loose } : Follow).Still c.p.ram c'.p.ram ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a :=
  (Area.went hp hq h.here h.flags h.x k h.mem).mono fun _ w => ⟨⟨w.here, w.flags, w.mem, w.x⟩, w.post, w.still, fun a ha => w.still.1 a (sv a (saved_stack ha))⟩

/-! ## What the ends say -/

theorem Goon.mem_all (q : Goon) : q ∈ Goon.all := by cases q <;> decide

/-- A turn raises the worth only if a flat goomba gets on its feet, and it lowers it unless all stays as it is. -/
theorem next_ok (h : q' ∈ q.next) : q' = q ∨ q'.worth < q.worth ∨ q.up = false ∧ q'.worth = 0 ∨ q.low = true ∧ q'.foot = true := by
  cases q <;> cases q' <;> revert h <;> decide
theorem low_worth : ∀ q : Goon, q.low = true → q.worth = 2 := by intro q; cases q <;> decide
theorem foot_worth : ∀ q : Goon, q.foot = true → q.worth = 3 := by intro q; cases q <;> decide
/-- A flat goomba on its feet again has its old time, or the time was new before. -/
theorem woke_time (h : q' ∈ q.next) (l : q.low = true) (f : q'.foot = true) : q = .flat ∧ q' = .walk ∨ q = .stuck ∧ q' = .woke := by
  cases q <;> cases q' <;> revert h l f <;> decide
theorem lift_low (h : z ≠ 4 ∨ q.foot = false) : lift z q = 0 := by
  unfold lift; rcases h with h | h <;> simp [h]

/-- The time over a turn: as it was, or `$30` if the goomba was up. -/
theorem time_over {m : Follow} (hh : q.up = false → numT k ∈ m.held) (hl : q.up = true → (numT k, VS.set [0x30]) ∈ m.loose) (s : m.Still r r') :
    r' (numT k) = r (numT k) ∨ q.up = true ∧ (r' (numT k)).toNat = 0x30 := by
  cases u : q.up
  · exact .inl (s.1 _ (hh u))
  · exact (s.2 _ (hl u)).imp id fun e => ⟨rfl, by
      have e : r' (numT k) = 0x30 := by simpa [VS.mem] using e
      rw [e]; rfl⟩

/-! ## Its own turn -/

/-- **Slot `k`'s own turn.** -/
theorem own_run {o : Goon} (ok : ∀ q : Goon, ∃ h qs, ownOk h k o qs = true ∧ q ∈ qs) (H : Here 0xAF05 0xF9 (.set [k.x]) c) (tl : Has (turnC k) c.p.ram)
    (S : Slot k (Burnt z t w) c.p.ram) (O : Has (otherC k o) c.p.ram) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧ Slot k (Turned z t w) c'.p.ram ∧ (∀ a ∈ slotL (other k) ++ calm, c'.p.ram a = c.p.ram a) ∧
      (c'.p.ram (other k).speed = c.p.ram (other k).speed ∨ bend.mem (c'.p.ram (other k).speed) = true) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  obtain ⟨q, hq, n⟩ := S
  obtain ⟨_, qs, ok, mq⟩ := ok q
  refine (ways ok (List.mem_map.2 ⟨q, mq, rfl⟩) (fun a ha => List.mem_append_left _ ha) H ((hq.app O).app tl).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, hl'⟩, s, sv⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hl
  refine ⟨h', hl'.right, ?_, fun a ha => s.1 a (List.mem_append_right _ (List.mem_append_right _ ha)), s.2 _ (List.mem_append_right _ (List.mem_singleton.2 rfl)), sv⟩
  have hl' : Has (q'.cells k) c'.p.ram := hl'.left
  refine ⟨q', hl', ?_⟩
  have nx := next_ok hq'
  -- the worth, with the flat goomba's rise
  have le (a : Nat) (h : Fits z q ∨ q = .limp ∨ q = .off) (b : q.worth + a ≤ w) : q'.worth + a ≤ w + lift z q' := by
    rcases nx with rfl | h' | h' | ⟨l, f⟩
    · omega
    · omega
    · omega
    · have := low_worth q l
      have := foot_worth q' f
      have e : lift z q' = 1 := by
        rcases h with h | rfl | rfl
        · unfold lift; rw [h.2 l, f]; rfl
        · cases l
        · cases l
      omega
  -- the time stays
  have keep (e : (c'.p.ram (numT k)).toNat = (c.p.ram (numT k)).toNat) : Turned z t w q' (c'.p.ram (numT k)).toNat := by
    rw [e]
    rcases n with ⟨n1, n2, n3⟩ | ⟨n1, n2, n3⟩
    · exact .inl ⟨n1, le _ (.inl n2) n3⟩
    · exact .inr ⟨n1, by have := le (1 + bit t) (.inr n2) (by omega); omega⟩
  rcases time_over (q := q) (k := k) (fun u => List.mem_append_right _ (List.mem_append_left _ (by simp [Goon.held, u]))) (fun u => List.mem_append_left _ (by simp [Goon.loose, u])) s with e | ⟨u, e⟩
  · exact keep (by rw [e])
  · by_cases new : (c.p.ram (numT k)).toNat = 0x30
    · exact keep (e.trans new.symm)
    · rcases n with ⟨n1, _, n2⟩ | ⟨n1, _⟩
      · rw [n1] at n2
        rcases nx with rfl | h | ⟨h, _⟩ | ⟨l, f⟩
        · by_cases st : q' = .woke ∨ q' = .stuck ∨ q' = .limp
          · exact absurd (Goon.fresh hq st) new
          · have : q' = .walk ∨ q' = .flat ∨ q' = .dead := by cases q' <;> simp_all [Goon.up]
            have := Goon.soon hl' this
            omega
        · exact .inr ⟨e, by omega⟩
        · rw [u] at h; cases h
        · rcases woke_time hq' l f with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · have := Goon.soon hl' (.inl rfl)
            omega
          · exact absurd (Goon.fresh hq (.inr (.inl rfl))) new
      · exact absurd n1 new

/-! ## The fireballs -/

theorem hot_mem (q : Goon) : q.hot ∈ hots := by cases q <;> decide
theorem hot_cells (h : Has (q.cells k) r) : Has (q.hot.hotC k) r := by
  cases q with
  | dead => exact Has.app h.left (late_iff.2 (Goon.late_ h))
  | limp => exact Has.app h.left (late_iff.2 (Goon.late_ h))
  | _ => exact h

/-- **One slot behind the fireballs.** -/
theorem burnt_of {p : Goon} {m : Follow} (hh : ∀ a ∈ q.hot.hotH k, a ∈ m.held) (hl : ∀ d ∈ q.hot.hotL k, d ∈ m.loose) (s : m.Still r r') (h : Has (q.cells k) r)
    (n : Fresh z t w q (r (numT k)).toNat) (hp : p ∈ q.hot.burns) (h' : Has (p.hotC k) r') : Slot k (Burnt z t w) r' := by
  obtain ⟨n1, n0, n2⟩ := n
  -- out of its reach
  have calm_ (f : q.hot.fair = false) : r' (numT k) = r (numT k) := s.1 _ (hh _ (by simp [Goon.hotH, f]))
  have ti (f : q.hot.fair = true) : r' (numT k) = r (numT k) ∨ (r' (numT k)).toNat = 0x30 := (s.2 (numT k, .set [0x30]) (hl _ (by simp [Goon.hotL, f]))).imp id fun e => by
    have e : r' (numT k) = 0x30 := by simpa [VS.mem] using e
    rw [e]; rfl
  -- defeated, from a goomba that was up
  have slain (f : q.hot.fair = true) (two : 2 ≤ q.worth) (h' : Has (deadC k ++ some_ k) r') : Slot k (Burnt z t w) r' := by
    have le := late_iff.1 h'.right
    rcases ti f with e | e
    · by_cases l : (r' (numT k)).toNat < 0x30
      · exact ⟨.dead, h'.left.app (soon_iff.2 l), .inl (by rw [e]; exact ⟨n1, ⟨(fun h => by cases h), (fun h => by cases h)⟩, by show 1 + _ ≤ _; omega⟩)⟩
      · exact ⟨.limp, h'.left.app (new_iff.2 (by omega)), .inl (by rw [e]; exact ⟨n1, ⟨(fun h => by cases h), (fun h => by cases h)⟩, by show 1 + _ ≤ _; omega⟩)⟩
    · exact ⟨.limp, h'.left.app (new_iff.2 e), .inr ⟨e, .inl rfl, by show 1 + 1 + _ ≤ _; rw [n1] at n2; omega⟩⟩
  have gone_ (f : q.hot.fair = true) (two : 2 ≤ q.worth) (h' : Has (offC k ++ some_ k) r') : Slot k (Burnt z t w) r' := by
    rcases ti f with e | e
    · exact ⟨.off, h', .inl (by rw [e]; exact ⟨n1, ⟨(fun h => by cases h), (fun h => by cases h)⟩, by show 0 + _ ≤ _; omega⟩)⟩
    · exact ⟨.off, h', .inr ⟨e, .inr rfl, by show 0 + 1 + _ ≤ _; rw [n1] at n2; omega⟩⟩
  have same (e : (r' (numT k)).toNat = (r (numT k)).toNat) : Fresh z t w q (r' (numT k)).toNat := by rw [e]; exact ⟨n1, n0, n2⟩
  cases q with
  | walk =>
    simp only [Goon.hot, Goon.burns, Goon.fair, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have h' : Has (Goon.walk.cells k) r' := h'
      have tm := Goon.soon h' (.inl rfl)
      exact ⟨.walk, h', .inl (same (by rw [(ti rfl).resolve_right fun e => by omega]))⟩
    · exact slain rfl (by decide) h'
    · exact gone_ rfl (by decide) h'
  | flat =>
    simp only [Goon.hot, Goon.burns, Goon.fair, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have h' : Has (Goon.flat.cells k) r' := h'
      have tm := Goon.soon h' (.inr (.inl rfl))
      exact ⟨.flat, h', .inl (same (by rw [(ti rfl).resolve_right fun e => by omega]))⟩
    · exact slain rfl (by decide) h'
    · exact gone_ rfl (by decide) h'
  | woke =>
    simp only [Goon.hot, Goon.burns, Goon.fair, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have h' : Has (Goon.woke.cells k) r' := h'
      exact ⟨.woke, h', .inl (same ((Goon.fresh h' (.inl rfl)).trans (Goon.fresh h (.inl rfl)).symm))⟩
    · exact slain rfl (by decide) h'
    · exact gone_ rfl (by decide) h'
  | stuck =>
    simp only [Goon.hot, Goon.burns, Goon.fair, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have h' : Has (Goon.stuck.cells k) r' := h'
      exact ⟨.stuck, h', .inl (same ((Goon.fresh h' (.inr (.inl rfl))).trans (Goon.fresh h (.inr (.inl rfl))).symm))⟩
    · exact slain rfl (by decide) h'
    · exact gone_ rfl (by decide) h'
  | dead =>
    obtain rfl := List.mem_singleton.1 hp
    have e := calm_ rfl
    exact ⟨.dead, Has.app (Has.left h') (soon_iff.2 (by rw [e]; exact Goon.soon h (.inr (.inr rfl)))), .inl (same (by rw [e]))⟩
  | limp =>
    obtain rfl := List.mem_singleton.1 hp
    have e := calm_ rfl
    exact ⟨.limp, Has.app (Has.left h') (new_iff.2 (by rw [e]; exact Goon.fresh h (.inr (.inr rfl)))), .inl (same (by rw [e]))⟩
  | off => obtain rfl := List.mem_singleton.1 hp; exact ⟨.off, h', .inl (same (by rw [calm_ rfl]))⟩
  | flag => obtain rfl := List.mem_singleton.1 hp; exact ⟨.flag, h', .inl (same (by rw [calm_ rfl]))⟩

/-- What is known between the stretches; `r` is the RAM at `$AEF6`. -/
structure Goes (pc : UInt16) (k : Foe) (C D : Goon → Nat → Prop) (r : Ram) (c : Plan.Core) : Prop where
  here : Here pc 0xF9 (.set [k.x]) c
  tl : Has (turnC k) c.p.ram
  zero : Slot 0 C c.p.ram
  one : Slot 1 D c.p.ram
  others : Others c.p.ram
  same : ∀ a ∈ saved, c.p.ram a = r a

theorem Others.stars (h : Others r) : ∃ f ∈ rests, Has (restC f) r := by
  have one (k : Foe) (hk : k ∈ ([2, 3, 4] : List Foe)) : ∃ b : Bool, Has (if b then flagC k else offC k) r := (h.rest k hk).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨a, ha⟩ := one 2 (by decide)
  obtain ⟨b, hb⟩ := one 3 (by decide)
  obtain ⟨c, hc⟩ := one 4 (by decide)
  have m : ∀ x : Bool, x ∈ [false, true] := by decide
  refine ⟨_, List.mem_flatMap.2 ⟨a, m a, List.mem_flatMap.2 ⟨b, m b, List.mem_map.2 ⟨c, m c, rfl⟩⟩⟩, fun d hd => ?_⟩
  obtain ⟨k, hk, hd⟩ := List.mem_flatMap.1 hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact ha d hd
  · exact hb d hd
  · exact hc d hd

theorem fire_run (ok : ∀ p ∈ hots, ∃ h ps, fireOk h ps = true ∧ p ∈ ps) {z0 t0 w0 z1 t1 w1 : Nat} (H : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (Z : Slot 0 (Fresh z0 t0 w0) c.p.ram) (O : Slot 1 (Fresh z1 t1 w1) c.p.ram) (R : Others c.p.ram) : Thru late.spec V c (Goes 0xAF05 0 (Burnt z0 t0 w0) (Burnt z1 t1 w1) c.p.ram) := by
  obtain ⟨p, hp, np⟩ := Z
  obtain ⟨q, hq, nq⟩ := O
  obtain ⟨_, ps, ok, mp⟩ := ok _ (hot_mem p)
  obtain ⟨f, hf, F⟩ := R.stars
  refine (ways ok (List.mem_flatMap.2 ⟨_, mp, List.mem_flatMap.2 ⟨_, hot_mem q, List.mem_map.2 ⟨f, hf, rfl⟩⟩⟩) (fun a ha => List.mem_append_left _ ha) H (((hot_cells hp).app (hot_cells hq)).app (F.app b)).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, hl'⟩, s, sv⟩
  obtain ⟨p', hp', hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hl
  exact ⟨h', hl'.right, burnt_of (fun a ha => List.mem_append_right _ (List.mem_append_left _ ha)) (fun a ha => List.mem_append_left _ ha) s hp np hp' hl'.left.left,
    burnt_of (fun a ha => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ha))) (fun a ha => List.mem_append_right _ ha) s hq nq hq' hl'.left.right,
    R.same fun a ha => s.1 a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ha))), sv⟩

/-! ## Its number -/

/-- What the turn of a number makes of the time. -/
def Dec (n n' : Nat) : Prop := n < 0x2B ∧ n' < 0x2B ∨ n = 0x2B ∧ (n' = 0x2A ∨ n' = 0x2B) ∨ 0x2C ≤ n ∧ n ≤ 0x2F ∧ 0x2B ≤ n' ∧ n' ≤ 0x2F ∨ n = 0x30 ∧ (n' = 0x2F ∨ n' = 0x30)

theorem paid_of {n n' : Nat} (h : Turned z t w q n) (d : Dec n n') (e : q'.worth = q.worth) (f : q'.foot = q.foot) : Paid z t w q' n' := by
  have l : lift z q' = lift z q := by unfold lift; rw [f]
  unfold Paid Turned Dec bit rung at *
  rw [e, l]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split at h2 <;> split <;> split <;> omega

/-- The goomba behind the turn of its number. -/
theorem dec_cells (h : Has (q.cells k) r) (e : ∀ a ∈ [k.on, k.kind, k.state, k.speed], r' a = r a) (d : Dec (r (numT k)).toNat (r' (numT k)).toNat) :
    ∃ q' : Goon, Has (q'.cells k) r' ∧ q'.worth = q.worth ∧ q'.foot = q.foot := by
  have old {l : Cells} (hl : ∀ d ∈ l, d.1 ∈ [k.on, k.kind, k.state, k.speed]) (h : Has l r) : Has l r' := h.same fun d hd => e _ (hl d hd)
  have ea (h : (r' (numT k)).toNat < 0x30) : Has (early k) r' := soon_iff.2 h
  have so (h : (r' (numT k)).toNat ≤ 0x30) : Has (some_ k) r' := late_iff.2 h
  have le := Goon.late_ h
  have le' : (r' (numT k)).toNat ≤ 0x30 := by unfold Dec at d; omega
  have foot (l : List UInt8) (h : Has (footC k l) r) : Has (footC k l) r' := old (by simp [footC, paceC]) h
  have dead_ (h : Has (deadC k) r) : Has (deadC k) r' := old (by simp [deadC]) h
  have ne (u : ¬ (r' (numT k)).toNat < 0x30) : Has (newC k) r' := new_iff.2 (by omega)
  cases q with
  | walk =>
    have := Goon.soon h (.inl rfl)
    exact ⟨.walk, (foot _ h.left).app (ea (by unfold Dec at d; omega)), rfl, rfl⟩
  | flat =>
    have := Goon.soon h (.inr (.inl rfl))
    exact ⟨.flat, (foot _ h.left).app (ea (by unfold Dec at d; omega)), rfl, rfl⟩
  | woke =>
    by_cases u : (r' (numT k)).toNat < 0x30
    · exact ⟨.walk, (foot _ h.left).app (ea u), rfl, rfl⟩
    · exact ⟨.woke, (foot _ h.left).app (ne u), rfl, rfl⟩
  | stuck =>
    by_cases u : (r' (numT k)).toNat < 0x30
    · exact ⟨.flat, (foot _ h.left).app (ea u), rfl, rfl⟩
    · exact ⟨.stuck, (foot _ h.left).app (ne u), rfl, rfl⟩
  | dead =>
    have := Goon.soon h (.inr (.inr rfl))
    exact ⟨.dead, (dead_ h.left).app (ea (by unfold Dec at d; omega)), rfl, rfl⟩
  | limp =>
    by_cases u : (r' (numT k)).toNat < 0x30
    · exact ⟨.dead, (dead_ h.left).app (ea u), rfl, rfl⟩
    · exact ⟨.limp, (dead_ h.left).app (ne u), rfl, rfl⟩
  | off => exact ⟨.off, (old (by simp [offC]) h.left).app (so le'), rfl, rfl⟩
  | flag => exact ⟨.flag, (old (by simp [flagC]) h.left).app (so le'), rfl, rfl⟩

theorem times_all {n : UInt8} (h : n.toNat ≤ 0x30) : ∃ t ∈ times, t.1.mem n = true ∧ ∀ n' : UInt8, t.2.mem n' = true → Dec n.toNat n'.toNat := by
  have k : ∀ n : Fin 0x31, times.any (fun t => t.1.mem n.val.toUInt8 && allBytes.all fun n' => !t.2.mem n' ||
      decide (n.val < 0x2B ∧ n'.toNat < 0x2B ∨ n.val = 0x2B ∧ (n'.toNat = 0x2A ∨ n'.toNat = 0x2B) ∨ 0x2C ≤ n.val ∧ n.val ≤ 0x2F ∧ 0x2B ≤ n'.toNat ∧ n'.toNat ≤ 0x2F ∨
        n.val = 0x30 ∧ (n'.toNat = 0x2F ∨ n'.toNat = 0x30))) = true := by native_decide
  have k := k ⟨n.toNat, by omega⟩
  simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at k
  obtain ⟨t, ht, a, b⟩ := k
  rw [show n.toNat.toUInt8 = n from UInt8.ofNat_toNat] at a
  exact ⟨t, ht, a, fun n' h' => (b n' (Smb.Level.Play.mem_allBytes _)).resolve_left (by rw [h']; decide)⟩

theorem num_run (ok : ([0, 1] : List Foe).all numOk = true) (hk : k ∈ ([0, 1] : List Foe)) (H : Here 0xAF08 0xF9 (.set [k.x]) c) (tl : Has (turnC k) c.p.ram) (S : Slot k (Turned z t w) c.p.ram) :
    Thru late.spec V c fun c' => Here 0xAF05 0xF9 (.set [(k + 1).x]) c' ∧ Has (turnC (k + 1)) c'.p.ram ∧ Slot k (Paid z t w) c'.p.ram ∧ ∀ a ∈ numKept k, c'.p.ram a = c.p.ram a := by
  obtain ⟨q, hq, n⟩ := S
  obtain ⟨u, hu, hn, hd⟩ := times_all (Goon.late_ hq)
  have pre : Has (sorted ((numT k, u.1) :: turnC k)) c.p.ram := Has.sort fun d h => (List.mem_cons.1 h).elim (fun e => by rw [e]; exact hn) (tl d)
  refine (ways (List.all_eq_true.1 ok k hk) (List.mem_map.2 ⟨u, hu, rfl⟩) (fun a ha => List.mem_append_left _ ha) H pre).mono ?_
  rintro c' ⟨a, ⟨l, hl, post⟩, st, _⟩
  obtain rfl := List.mem_singleton.1 hl
  have same : ∀ i ∈ numKept k, c'.p.ram i = c.p.ram i := st.1
  have d := hd _ (post (numT k, u.2) List.mem_cons_self)
  have own : ∀ a ∈ [k.on, k.kind, k.state, k.speed], a ∈ numKept k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> decide
  obtain ⟨q', hq', e, f⟩ := dec_cells hq (fun a ha => same a (own a ha)) d
  exact ⟨a, fun d hd => post d (List.mem_cons_of_mem _ hd), ⟨q', hq', paid_of n d e f⟩, same⟩

/-! ## From turn to turn -/

variable {C D : Goon → Nat → Prop} {s : Ram}

theorem Slot.kept (h : Slot k C r) (e : ∀ a ∈ slotL k ++ [k.speed], r' a = r a) : Slot k C r' :=
  h.near (fun a ha => e a (List.mem_append_left _ ha)) (.inl (e _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))

theorem own0_run (ok : ∀ q : Goon, ∃ h qs, ownOk h 0 .off qs = true ∧ q ∈ qs) (g : Goes 0xAF05 0 (Burnt z t w) D s c) : Thru late.spec V c (Goes 0xAF08 0 (Turned z t w) D s) :=
  (own_run ok g.here g.tl g.zero (fun _ h => nomatch h)).mono fun _ ⟨a, b, z, e, sp, sv⟩ =>
    ⟨a, b, z, g.one.near (fun i hi => e i (List.mem_append_left _ hi)) sp, g.others.same fun i hi => e i (List.mem_append_right _ hi), fun i hi => (sv i hi).trans (g.same i hi)⟩
/-- What is said of slot 0 in slot 1's turn. -/
theorem beside {q : Goon} (h : Has (q.cells 0) r) : ∃ o ∈ others, Has (otherC 1 o) r := by
  have foot (l : List UInt8) (sub : (VS.set l).sub (.set [0, 1, 2, 3, 4]) = true) (h : Has (footC 0 l) r) : Has (footC 0 [0, 1, 2, 3, 4]) r := fun d hd => by
    simp only [footC, paceC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact h _ (by simp [footC, paceC])
    · exact h _ (by simp [footC, paceC])
    · exact VS.sub_sound sub (h (Foe.state 0, .set l) (by simp [footC, paceC]))
    · exact h _ (by simp [footC, paceC])
  cases q with
  | walk => exact ⟨.walk, by decide, foot [0, 1, 2, 3] (by native_decide) h.left⟩
  | flat => exact ⟨.walk, by decide, foot [4] (by native_decide) h.left⟩
  | woke => exact ⟨.walk, by decide, foot [0, 1, 2, 3] (by native_decide) h.left⟩
  | stuck => exact ⟨.walk, by decide, foot [4] (by native_decide) h.left⟩
  | dead => exact ⟨.dead, by decide, h.left⟩
  | limp => exact ⟨.dead, by decide, h.left⟩
  | off => exact ⟨.off, by decide, h.left⟩
  | flag => exact ⟨.flag, by decide, h.left⟩
theorem own1_run (ok : ∀ q : Goon, ∀ o ∈ others, ∃ h qs, ownOk h 1 o qs = true ∧ q ∈ qs) (g : Goes 0xAF05 1 C (Burnt z t w) s c) : Thru late.spec V c (Goes 0xAF08 1 C (Turned z t w) s) :=
  let ⟨_, h0, _⟩ := g.zero; let ⟨o, ho, O⟩ := beside h0
  (own_run (fun q => ok q o ho) g.here g.tl g.one O).mono fun _ ⟨a, b, z, e, sp, sv⟩ =>
    ⟨a, b, g.zero.near (fun i hi => e i (List.mem_append_left _ hi)) sp, z, g.others.same fun i hi => e i (List.mem_append_right _ hi), fun i hi => (sv i hi).trans (g.same i hi)⟩

theorem num0_run (ok : ([0, 1] : List Foe).all numOk = true) (g : Goes 0xAF08 0 (Turned z t w) D s c) : Thru late.spec V c (Goes 0xAF05 1 (Paid z t w) D s) :=
  (num_run ok (by decide) g.here g.tl g.zero).mono fun _ ⟨a, b, z, e⟩ =>
    ⟨a, b, z, g.one.kept fun i hi => e i ((by decide : ∀ i ∈ slotL 1 ++ [Foe.speed 1], i ∈ numKept 0) i hi), g.others.same fun i hi => e i ((by decide : ∀ i ∈ calm, i ∈ numKept 0) i hi),
      fun i hi => (e i (List.mem_append_left _ (saved_stack hi))).trans (g.same i hi)⟩
theorem num1_run (ok : ([0, 1] : List Foe).all numOk = true) (g : Goes 0xAF08 1 C (Turned z t w) s c) : Thru late.spec V c (Goes 0xAF05 2 C (Paid z t w) s) :=
  (num_run ok (by decide) g.here g.tl g.one).mono fun _ ⟨a, b, z, e⟩ =>
    ⟨a, b, g.zero.kept fun i hi => e i ((by decide : ∀ i ∈ slotL 0 ++ [Foe.speed 0], i ∈ numKept 1) i hi), z, g.others.same fun i hi => e i ((by decide : ∀ i ∈ calm, i ∈ numKept 1) i hi),
      fun i hi => (e i (List.mem_append_left _ (saved_stack hi))).trans (g.same i hi)⟩

theorem both_zero : ∀ a ∈ slotL 0 ++ [Foe.speed 0], a ∈ bothL := by decide
theorem both_one : ∀ a ∈ slotL 1 ++ [Foe.speed 1], a ∈ bothL := by decide

/-- The number of a slot that never scored. -/
theorem pass_run (ok : ([2, 3, 4] : List Foe).all passOk = true) (hk : k ∈ ([2, 3, 4] : List Foe)) (g : Goes 0xAF08 k C D s c) : Thru late.spec V c (Goes 0xAF05 (k + 1) C D s) := by
  have ok_ : late.looseOk (pinned (turnR [])) (.set [k.x]) (.set [(k + 1).x]) 0xAF08 0xAF05 0xF9 [passCase k] = true := List.all_eq_true.1 ok k hk
  have z : Has (zeroC k) c.p.ram := fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, g.others.none k hk]
  refine (ways ok_ (List.mem_singleton.2 rfl) (fun a ha => List.mem_append_left _ ha) g.here (z.app g.tl).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, t'⟩, st, sv⟩
  obtain rfl := List.mem_singleton.1 hl
  have e : ∀ i ∈ bothL ++ calm, c'.p.ram i = c.p.ram i := fun i hi => st.1 i (List.mem_append_right _ hi)
  exact ⟨h', t', g.zero.kept fun i hi => e i (List.mem_append_left _ (both_zero i hi)), g.one.kept fun i hi => e i (List.mem_append_left _ (both_one i hi)),
    g.others.same fun i hi => e i (List.mem_append_right _ hi), fun i hi => (sv i hi).trans (g.same i hi)⟩

theorem rest_six : ∀ k ∈ ([2, 3, 4] : List Foe), k ∈ ([2, 3, 4, 5] : List Foe) := by decide

/-- What a stretch between two enemies' turns leaves alone. -/
theorem still_step {pre : Cells} {posts : List Cells} {cs : List Case} {hk5 : k ∈ ([2, 3, 4, 5] : List Foe)}
    (hp : late.familiesOk (turnR [k.val]) (.set [k.x]) 0xAF05 0xAF08 0xF9 (famOf (stillKept k) cs) = true) (hc : tailCase (turnC k) pre posts ∈ cs) (g : Goes 0xAF05 k C D s c)
    (hv : Has pre c.p.ram) (o : ∀ r', (∃ l ∈ posts, Has l r') → (∀ a ∈ looksBut k ++ [numT 2, numT 3, numT 4], r' a = c.p.ram a) → Others r') : Thru late.spec V c (Goes 0xAF08 k C D s) := by
  refine (across hp (List.all_eq_true.1 (by native_decide : ([2, 3, 4, 5] : List Foe).all (fun k => (stillKept k).all (· < 0x800)) = true) k hk5) hc g.here (hv.app g.tl).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, e⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  have b : ∀ i ∈ bothL, c'.p.ram i = c.p.ram i := fun i hi => e i (List.mem_append_right _ (List.mem_append_left _ hi))
  exact ⟨h', post.right, g.zero.kept fun i hi => b i (both_zero i hi), g.one.kept fun i hi => b i (both_one i hi),
    o _ ⟨l', hl', post.left⟩ fun i hi => e i (List.mem_append_right _ (List.mem_append_right _ hi)), fun i hi => (e i (List.mem_append_left _ (saved_stack hi))).trans (g.same i hi)⟩

theorem still_run (ok : ([2, 3, 4] : List Foe).all stillOk = true) (hk : k ∈ ([2, 3, 4] : List Foe)) (g : Goes 0xAF05 k C D s c) : Thru late.spec V c (Goes 0xAF08 k C D s) := by
  have h5 : k ∈ ([2, 3, 4, 5] : List Foe) := rest_six k hk
  have o {r r' : Ram} (R : Others r) (v : Has (offC k) r' ∨ Has (flagC k) r') (e : ∀ a ∈ looksBut k ++ [numT 2, numT 3, numT 4], r' a = r a) : Others r' := by
    have look (j : Foe) (hj : j ∈ ([2, 3, 4, 5] : List Foe)) (ne : j ≠ k) : ∀ a ∈ lookOf j, r' a = r a := fun a ha =>
      e a (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_filter.2 ⟨hj, by simpa using ne⟩, ha⟩))
    refine ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩
    · by_cases ne : j = k
      · subst ne; exact v
      · have m := look j (rest_six j hj) ne
        exact (R.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
          (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
    · have m := look 5 (by decide) (by intro e; subst e; revert hk; decide)
      exact R.six.imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; decide)) (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; decide))
    · have : r' (numT j) = r (numT j) := e _ (List.mem_append_right _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; rcases hj with rfl | rfl | rfl <;> simp))
      rw [this]; exact R.none j hj
  rcases g.others.rest k hk with v | v
  · exact still_step (hk5 := h5) (List.all_eq_true.1 ok k hk) List.mem_cons_self g v fun r' ⟨l, hl, h⟩ e => o g.others (.inl (List.mem_singleton.1 hl ▸ h)) e
  · exact still_step (hk5 := h5) (List.all_eq_true.1 ok k hk) (List.mem_cons_of_mem _ List.mem_cons_self) g v fun r' ⟨l, hl, h⟩ e => o g.others (.inr (List.mem_singleton.1 hl ▸ h)) e

theorem six_run (ok : sixOk = true) (g : Goes 0xAF05 5 C D s c) : Thru late.spec V c (Goes 0xAF08 5 C D s) := by
  have o {r r' : Ram} (R : Others r) (v : Has (offC 5) r' ∨ Has itemK r') (e : ∀ a ∈ looksBut 5 ++ [numT 2, numT 3, numT 4], r' a = r a) : Others r' := by
    refine ⟨fun j hj => ?_, v, fun j hj => ?_⟩
    · have m : ∀ a ∈ lookOf j, r' a = r a := fun a ha => e a (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_filter.2
        ⟨rest_six j hj, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl <;> decide⟩, ha⟩))
      exact (R.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
        (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
    · have : r' (numT j) = r (numT j) := e _ (List.mem_append_right _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; rcases hj with rfl | rfl | rfl <;> simp))
      rw [this]; exact R.none j hj
  by_cases v : Has (offC 5) c.p.ram
  · exact still_step (k := 5) (hk5 := by decide) ok List.mem_cons_self g v fun r' ⟨l, hl, h⟩ e => o g.others (.inl (List.mem_singleton.1 hl ▸ h)) e
  · have on := six_on g.here.mem v
    have k := (g.others.six.resolve_left v) (0x1B, .set [0x2E, 0x30, 0x31]) (List.mem_singleton.2 rfl)
    have k : c.p.ram 0x1B ∈ ([0x2E, 0x30, 0x31] : List UInt8) := by simpa [VS.mem] using k
    refine still_step (k := 5) (hk5 := by decide) (pre := itemC (c.p.ram 0x1B)) ok (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, k, rfl⟩)) g (fun d hd => ?_) fun r' ⟨l, hl, h⟩ e => o g.others ?_ e
    · simp only [itemC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact on
      · simp [VS.mem]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact .inl h
      · refine .inr fun d hd => ?_
        have : r' 0x1B = c.p.ram 0x1B := by simpa [VS.mem] using h (0x1B, .set [c.p.ram 0x1B]) (by simp [itemC])
        rw [List.mem_singleton.1 hd]
        show (VS.set [0x2E, 0x30, 0x31]).mem (r' 0x1B) = true
        rw [this]; simpa [VS.mem] using k

/-- **The fireballs and the six turns**, up to the last number. -/
theorem slots_run (K : Checks) {z0 t0 w0 z1 t1 w1 : Nat} (H : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (Z : Slot 0 (Fresh z0 t0 w0) c.p.ram) (O : Slot 1 (Fresh z1 t1 w1) c.p.ram)
    (R : Others c.p.ram) : Thru late.spec V c (Goes 0xAF08 5 (Paid z0 t0 w0) (Paid z1 t1 w1) c.p.ram) := by
  refine (fire_run K.fire H b Z O R).bind fun _ g => (own0_run K.own0 g).bind fun _ g => (num0_run K.num g).bind fun _ g => (own1_run K.own1 g).bind fun _ g => (num1_run K.num g).bind fun _ g => ?_
  refine (still_run (k := 2) K.still (by decide) g).bind fun _ g => (pass_run (k := 2) K.pass (by decide) g).bind fun _ g => ?_
  refine (still_run (k := 3) K.still (by decide) g).bind fun _ g => (pass_run (k := 3) K.pass (by decide) g).bind fun _ g => ?_
  exact (still_run (k := 4) K.still (by decide) g).bind fun _ g => (pass_run (k := 4) K.pass (by decide) g).bind fun _ g => six_run K.six g

#print axioms slots_run
end Smb.Level.Surface.Score
