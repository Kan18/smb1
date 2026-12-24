import Smb.Level.Surface.NapKit
import Smb.Level.Surface.ScoreTurn

/-!
# A flat goomba in the enemies' turns

`Slot k C r`: slot `k` holds a `Nap` `q`, and `C q i` for its interval timer `i`. In a frame `$77F` has `p` frames to go (`phaseOf`) from `$AEF6` on. `Lies f D p`: if it was flat at the start of the frame (`f`), it is not on its feet, unless it falls
(`.fell`); and if it is flat, `D` is at most `21 * i + p`, the frames until it could get up. Every theorem takes its check as a premise.
-/
namespace Smb.Level.Surface.Naps
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Score (paceC other bend ways)

variable {k : Foe} {r r' s : Ram} {c : Plan.Core} {D : Nat} {p : Nat} {q q' : Nap} {f : Prop}

def Nap.low : Nap → Bool | .flat | .fresh => true | _ => false
def Slot (k : Foe) (C : Nap → Nat → Prop) (r : Ram) : Prop := ∃ q : Nap, Has (q.cells k) r ∧ C q (r (napT k)).toNat
def Lies (f : Prop) (D p : Nat) (q : Nap) (i : Nat) : Prop := (f → q ≠ .walk) ∧ (q.low = true → D ≤ 21 * i + p)
def Early (f : Prop) (D p : Nat) (q : Nap) (i : Nat) : Prop := q ∈ starts ∧ Lies f D p q i

/-! ## Cells -/

theorem foot_cells {l : List UInt8} (h : Has (footC k l) r) (e1 : r' k.on = r k.on) (e2 : r' k.kind = r k.kind) (e3 : r' k.state = r k.state) (s : r' k.speed = r k.speed ∨ bend.mem (r' k.speed) = true) :
    Has (footC k l) r' := by
  intro d hd
  have o := h d hd
  simp only [footC, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · rw [e1]; exact o
  · rw [e2]; exact o
  · rw [e3]; exact o
  · exact s.elim (fun s => by rw [s]; exact o) id

/-- Its cells as they are, its speed perhaps turned round. -/
theorem Nap.near (h : Has (q.cells k) r) (e : ∀ a ∈ slotL k, r' a = r a) (s : r' k.speed = r k.speed ∨ bend.mem (r' k.speed) = true) : Has (q.cells k) r' := by
  have e1 : r' k.on = r k.on := e _ (by simp [slotL])
  have e2 : r' k.kind = r k.kind := e _ (by simp [slotL])
  have e3 : r' k.state = r k.state := e _ (by simp [slotL])
  have e4 : r' (napT k) = r (napT k) := e _ (by simp [slotL])
  cases q with
  | walk => exact foot_cells h e1 e2 e3 s
  | fell => exact foot_cells h e1 e2 e3 s
  | flat => exact (foot_cells h.left e1 e2 e3 s).app (h.right.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e4)
  | fresh => exact (foot_cells h.left e1 e2 e3 s).app (h.right.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e4)
  | dead =>
    exact Has.same (l := deadC k) h fun d hd => by
      simp only [deadC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact e3
  | off => exact Has.same (l := offC k) h fun d hd => by rw [List.mem_singleton.1 hd]; exact e1
  | flag =>
    exact Has.same (l := flagC k) h fun d hd => by
      simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact e1
      · exact e2

theorem Slot.near {C : Nap → Nat → Prop} (h : Slot k C r) (e : ∀ a ∈ slotL k, r' a = r a) (s : r' k.speed = r k.speed ∨ bend.mem (r' k.speed) = true) : Slot k C r' := by
  obtain ⟨q, a, b⟩ := h
  exact ⟨q, Nap.near a e s, by rw [e (napT k) (by simp [slotL])]; exact b⟩
theorem Slot.kept {C : Nap → Nat → Prop} (h : Slot k C r) (e : ∀ a ∈ slotL k ++ [k.speed], r' a = r a) : Slot k C r' :=
  h.near (fun a ha => e a (List.mem_append_left _ ha)) (.inl (e _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))

theorem new_time (h : Has (Nap.fresh.cells k) r) : (r (napT k)).toNat = 0x10 := by
  have h : Has [(napT k, .set [0x10])] r := Has.right h
  have e : r (napT k) = 0x10 := by simpa [VS.mem] using h _ (List.mem_singleton.2 rfl)
  rw [e]; rfl
theorem flat_time (h : Has (Nap.flat.cells k) r) : 0 < (r (napT k)).toNat ∧ (r (napT k)).toNat ≤ 0x10 := by
  have h : Has [(napT k, bytes fun u => 0 < u && u ≤ 0x10)] r := Has.right h
  have e := mem_bytes.1 (h _ (List.mem_singleton.2 rfl))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  exact ⟨UInt8.lt_iff_toNat_lt.1 e.1, UInt8.le_iff_toNat_le.1 e.2⟩

theorem phase_same (e : r' 0x77F = r 0x77F) : phaseOf r' = phaseOf r := by unfold phaseOf; rw [e]
/-- The slots 2 to 5, as `Herd` has them; and `$77F` stands for `p` frames (`phaseOf`). -/
structure Others (p : Nat) (r : Ram) : Prop where
  rest : ∀ k ∈ ([2, 3, 4] : List Foe), Has (offC k) r ∨ Has (flagC k) r
  six : Has (offC 5) r ∨ Has itemK r
  phase : phaseOf r = p
theorem Others.same (h : Others p r) (e : ∀ a ∈ calm, r' a = r a) : Others p r' := by
  refine ⟨fun k hk => ?_, ?_, (phase_same (e _ (by decide))).trans h.phase⟩
  · have e' : r' k.on = r k.on ∧ r' k.kind = r k.kind := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> exact ⟨e _ (by decide), e _ (by decide)⟩
    exact (h.rest k hk).imp (fun h => h.same (by simp [offC, e'.1])) (fun h => h.same (by simp [flagC, e'.1, e'.2]))
  · exact h.six.imp (fun h => h.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e _ (by decide)) (fun h => h.same fun d hd => by rw [List.mem_singleton.1 hd]; exact e _ (by decide))

/-! ## Its own turn -/

/-- **Slot `k`'s own turn.** -/
theorem own_run {h : String} {o : Nap} (ok : ownOk h k o = true) (hD : D ≤ 336) (H : Here 0xAF05 0xF9 (.set [k.x]) c) (tl : Has (turnC k) c.p.ram)
    (S : Slot k (Early f D p) c.p.ram) (O : Has (otherC k o) c.p.ram) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧ Slot k (Lies f D p) c'.p.ram ∧ (∀ a ∈ slotL (other k) ++ calm, c'.p.ram a = c.p.ram a) ∧
      (c'.p.ram (other k).speed = c.p.ram (other k).speed ∨ bend.mem (c'.p.ram (other k).speed) = true) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  obtain ⟨q, hq, mq, n1, n2⟩ := S
  refine (ways ok (List.mem_map.2 ⟨q, mq, rfl⟩) (fun a ha => List.mem_append_left _ ha) H ((hq.app O).app tl).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, hl'⟩, s, sv⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hl
  refine ⟨h', hl'.right, ⟨q', hl'.left, fun x e => ?_, fun low => ?_⟩, fun a ha => s.1 a (List.mem_append_right _ ha), s.2 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)), sv⟩
  · subst e
    have := n1 x
    cases q <;> first | exact this rfl | (revert hq'; decide)
  · have hl' : Has (q'.cells k) c'.p.ram := hl'.left
    cases q' with
    | fresh => have := new_time hl'; omega
    | flat =>
      have e : q = .flat := by cases q <;> first | rfl | (revert hq'; decide)
      subst e
      have t := flat_time hl'
      rcases s.2 (napT k, .set [0, 0x10]) List.mem_cons_self with e | e
      · have e : c'.p.ram (napT k) = c.p.ram (napT k) := e
        rw [e]; exact n2 rfl
      · have e : c'.p.ram (napT k) = 0 ∨ c'.p.ram (napT k) = 0x10 := by simpa [VS.mem] using e
        rcases e with e | e
        · rw [e] at t; exact absurd t.1 (by decide)
        · rw [e]; show D ≤ 21 * 16 + p; omega
    | _ => cases low

/-! ## The fireballs -/

/-- What is known between the stretches; `r` is the RAM at `$AEF6`. -/
structure Goes (pc : UInt16) (k : Foe) (C D : Nap → Nat → Prop) (p : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here pc 0xF9 (.set [k.x]) c
  tl : Has (turnC k) c.p.ram
  zero : Slot 0 C c.p.ram
  one : Slot 1 D c.p.ram
  others : Others p c.p.ram
  same : ∀ a ∈ saved, c.p.ram a = r a

theorem burnt_of (n : Early f D p q (r (napT k)).toNat) (hp : q' ∈ q.burns) (h' : Has (q'.cells k) r') (e : r' (napT k) = r (napT k)) : Slot k (Early f D p) r' := by
  obtain ⟨m, n1, n2⟩ := n
  have b : q' = q ∨ q' = .dead ∨ q' = .off := by cases q <;> cases q' <;> revert hp <;> decide
  rcases b with rfl | rfl | rfl
  · exact ⟨_, h', m, n1, by rw [e]; exact n2⟩
  · exact ⟨_, h', by decide, fun _ e => (by cases e), fun e => (by cases e)⟩
  · exact ⟨_, h', by decide, fun _ e => (by cases e), fun e => (by cases e)⟩

variable {f0 f1 : Prop} {D0 D1 : Nat}
theorem fire_run (ok : ∀ q ∈ starts, ∃ ps, fireOk ps = true ∧ q ∈ ps) (H : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (Z : Slot 0 (Early f0 D0 p) c.p.ram) (O : Slot 1 (Early f1 D1 p) c.p.ram) (R : Others p c.p.ram) : Thru late.spec V c (Goes 0xAF05 0 (Early f0 D0 p) (Early f1 D1 p) p c.p.ram) := by
  obtain ⟨x, hx, nx⟩ := Z
  obtain ⟨y, hy, ny⟩ := O
  obtain ⟨ps, ok, mp⟩ := ok _ nx.1
  refine (ways ok (List.mem_flatMap.2 ⟨_, mp, List.mem_map.2 ⟨_, ny.1, rfl⟩⟩) (fun a ha => List.mem_append_left _ ha) H ((hx.app hy).app b).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, hl'⟩, s, sv⟩
  obtain ⟨x', hx', hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hl
  exact ⟨h', hl'.right, burnt_of nx hx' hl'.left.left (s.1 _ (List.mem_append_right _ (List.mem_append_left _ (by simp)))),
    burnt_of ny hy' hl'.left.right (s.1 _ (List.mem_append_right _ (List.mem_append_left _ (by simp)))), R.same fun a ha => s.1 a (List.mem_append_right _ (List.mem_append_right _ ha)), sv⟩

/-! ## From turn to turn -/

variable {C D : Nap → Nat → Prop}

/-- What is said of slot 0 in slot 1's turn. -/
theorem beside {q : Nap} (h : Has (q.cells 0) r) : ∃ o ∈ others, Has (otherC 1 o) r := by
  have foot (l : List UInt8) (sub : (VS.set l).sub (.set [0, 1, 2, 3, 4]) = true) (h : Has (footC 0 l) r) : Has (footC 0 [0, 1, 2, 3, 4]) r := fun d hd => by
    simp only [footC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact h _ (by simp [footC])
    · exact h _ (by simp [footC])
    · exact VS.sub_sound sub (h (Foe.state 0, .set l) (by simp [footC]))
    · exact h _ (by simp [footC])
  cases q with
  | walk => exact ⟨.walk, by decide, foot [0, 1, 2, 3] (by native_decide) h⟩
  | flat => exact ⟨.walk, by decide, foot [4] (by native_decide) h.left⟩
  | fresh => exact ⟨.walk, by decide, foot [4] (by native_decide) h.left⟩
  | fell => exact ⟨.walk, by decide, foot [2] (by native_decide) h⟩
  | dead => exact ⟨.dead, by decide, h⟩
  | off => exact ⟨.off, by decide, h⟩
  | flag => exact ⟨.flag, by decide, h⟩

theorem own0_run {h : String} {E : Nat} (ok : ownOk h 0 .off = true) (hE : E ≤ 336) (g : Goes 0xAF05 0 (Early f E p) D p s c) : Thru late.spec V c (Goes 0xAF08 0 (Lies f E p) D p s) :=
  (own_run ok hE g.here g.tl g.zero (fun _ h => nomatch h)).mono fun _ ⟨a, b, z, e, sp, sv⟩ =>
    ⟨a, b, z, g.one.near (fun i hi => e i (List.mem_append_left _ hi)) sp, g.others.same fun i hi => e i (List.mem_append_right _ hi), fun i hi => (sv i hi).trans (g.same i hi)⟩
theorem own1_run {E : Nat} (ok : ∀ o ∈ others, ∃ h, ownOk h 1 o = true) (hE : E ≤ 336) (g : Goes 0xAF05 1 C (Early f E p) p s c) : Thru late.spec V c (Goes 0xAF08 1 C (Lies f E p) p s) :=
  let ⟨_, h0, _⟩ := g.zero; let ⟨o, ho, O⟩ := beside h0; let ⟨_, ok⟩ := ok o ho
  (own_run ok hE g.here g.tl g.one O).mono fun _ ⟨a, b, z, e, sp, sv⟩ =>
    ⟨a, b, g.zero.near (fun i hi => e i (List.mem_append_left _ hi)) sp, z, g.others.same fun i hi => e i (List.mem_append_right _ hi), fun i hi => (sv i hi).trans (g.same i hi)⟩

theorem both_zero : ∀ a ∈ slotL 0 ++ [Foe.speed 0], a ∈ bothL := by decide
theorem both_one : ∀ a ∈ slotL 1 ++ [Foe.speed 1], a ∈ bothL := by decide

/-- A number's turn. -/
theorem pass_run (ok : ([0, 1, 2, 3, 4] : List Foe).all passOk = true) (hk : k ∈ ([0, 1, 2, 3, 4] : List Foe)) (g : Goes 0xAF08 k C D p s c) : Thru late.spec V c (Goes 0xAF05 (k + 1) C D p s) := by
  refine (way (l := [] ++ turnC k) (l' := [] ++ turnC (k + 1)) (List.all_eq_true.1 ok k hk) g.here g.tl).mono ?_
  rintro c' ⟨h', t', e, sv⟩
  exact ⟨h', Has.unsort (l := turnC (k + 1)) t' (List.all_eq_true.1 turns_plain (k + 1) ((by decide : ∀ k : Foe, k + 1 ∈ ([0, 1, 2, 3, 4, 5] : List Foe)) k)),
    g.zero.kept fun i hi => e i (List.mem_append_left _ (both_zero i hi)), g.one.kept fun i hi => e i (List.mem_append_left _ (both_one i hi)),
    g.others.same fun i hi => e i (List.mem_append_right _ hi), fun i hi => (sv i hi).trans (g.same i hi)⟩

/-- What a stretch between two enemies' turns leaves alone. -/
theorem still_step {pre : Cells} {posts : List Cells} {cs : List Case} {hk5 : k ∈ ([2, 3, 4, 5] : List Foe)}
    (hp : late.familiesOk (turnR [k.val]) (.set [k.x]) 0xAF05 0xAF08 0xF9 (famOf (stillKept k) cs) = true) (hc : tailCase (turnC k) pre posts ∈ cs) (g : Goes 0xAF05 k C D p s c)
    (hv : Has pre c.p.ram) (o : ∀ r', (∃ l ∈ posts, Has l r') → (∀ a ∈ looksBut k ++ [0x77F], r' a = c.p.ram a) → Others p r') : Thru late.spec V c (Goes 0xAF08 k C D p s) := by
  refine (across hp (List.all_eq_true.1 (by native_decide : ([2, 3, 4, 5] : List Foe).all (fun k => (stillKept k).all (· < 0x800)) = true) k hk5) hc g.here (hv.app g.tl).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, e⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  have b : ∀ i ∈ bothL, c'.p.ram i = c.p.ram i := fun i hi => e i (List.mem_append_right _ (List.mem_append_left _ hi))
  exact ⟨h', post.right, g.zero.kept fun i hi => b i (both_zero i hi), g.one.kept fun i hi => b i (both_one i hi),
    o _ ⟨l', hl', post.left⟩ fun i hi => e i (List.mem_append_right _ (List.mem_append_right _ hi)), fun i hi => (e i (List.mem_append_left _ (saved_stack hi))).trans (g.same i hi)⟩

theorem still_run (ok : ([2, 3, 4] : List Foe).all stillOk = true) (hk : k ∈ ([2, 3, 4] : List Foe)) (g : Goes 0xAF05 k C D p s c) : Thru late.spec V c (Goes 0xAF08 k C D p s) := by
  have h5 : k ∈ ([2, 3, 4, 5] : List Foe) := Score.rest_six k hk
  have o {r r' : Ram} (R : Others p r) (v : Has (offC k) r' ∨ Has (flagC k) r') (e : ∀ a ∈ looksBut k ++ [0x77F], r' a = r a) : Others p r' := by
    have look (j : Foe) (hj : j ∈ ([2, 3, 4, 5] : List Foe)) (ne : j ≠ k) : ∀ a ∈ lookOf j, r' a = r a := fun a ha =>
      e a (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_filter.2 ⟨hj, by simpa using ne⟩, ha⟩))
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · by_cases ne : j = k
      · subst ne; exact v
      · have m := look j (Score.rest_six j hj) ne
        exact (R.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
          (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
    · have m := look 5 (by decide) (by intro e; subst e; revert hk; decide)
      exact R.six.imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; decide)) (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; decide))
    · exact (phase_same (e 0x77F (List.mem_append_right _ (List.mem_singleton.2 rfl)))).trans R.phase
  rcases g.others.rest k hk with v | v
  · exact still_step (hk5 := h5) (List.all_eq_true.1 ok k hk) List.mem_cons_self g v fun r' ⟨l, hl, h⟩ e => o g.others (.inl (List.mem_singleton.1 hl ▸ h)) e
  · exact still_step (hk5 := h5) (List.all_eq_true.1 ok k hk) (List.mem_cons_of_mem _ List.mem_cons_self) g v fun r' ⟨l, hl, h⟩ e => o g.others (.inr (List.mem_singleton.1 hl ▸ h)) e

theorem six_run (ok : sixOk = true) (g : Goes 0xAF05 5 C D p s c) : Thru late.spec V c (Goes 0xAF08 5 C D p s) := by
  have o {r r' : Ram} (R : Others p r) (v : Has (offC 5) r' ∨ Has itemK r') (e : ∀ a ∈ looksBut 5 ++ [0x77F], r' a = r a) : Others p r' := by
    refine ⟨fun j hj => ?_, v, ?_⟩
    · have m : ∀ a ∈ lookOf j, r' a = r a := fun a ha => e a (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_filter.2
        ⟨Score.rest_six j hj, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl <;> decide⟩, ha⟩))
      exact (R.rest j hj).imp (fun h => h.same fun d hd => m _ (by rw [List.mem_singleton.1 hd]; simp [lookOf]))
        (fun h => h.same fun d hd => m _ (by simp only [flagC, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [lookOf]))
    · exact (phase_same (e 0x77F (List.mem_append_right _ (List.mem_singleton.2 rfl)))).trans R.phase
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

/-- **The fireballs and the six turns.** -/
theorem slots_run (K : Checks) (h0 : D0 ≤ 336) (h1 : D1 ≤ 336) (H : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (Z : Slot 0 (Early f0 D0 p) c.p.ram) (O : Slot 1 (Early f1 D1 p) c.p.ram)
    (R : Others p c.p.ram) : Thru late.spec V c (Goes 0xAF08 5 (Lies f0 D0 p) (Lies f1 D1 p) p c.p.ram) := by
  obtain ⟨_, k0⟩ := K.own0
  refine (fire_run K.fire H b Z O R).bind fun _ g => (own0_run k0 h0 g).bind fun _ g => (pass_run (k := 0) K.pass (by decide) g).bind fun _ g => (own1_run K.own1 h1 g).bind fun _ g =>
    (pass_run (k := 1) K.pass (by decide) g).bind fun _ g => ?_
  refine (still_run (k := 2) K.still (by decide) g).bind fun _ g => (pass_run (k := 2) K.pass (by decide) g).bind fun _ g => ?_
  refine (still_run (k := 3) K.still (by decide) g).bind fun _ g => (pass_run (k := 3) K.pass (by decide) g).bind fun _ g => ?_
  exact (still_run (k := 4) K.still (by decide) g).bind fun _ g => (pass_run (k := 4) K.pass (by decide) g).bind fun _ g => six_run K.six g

#print axioms slots_run
end Smb.Level.Surface.Naps
