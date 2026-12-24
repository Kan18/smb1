import Smb.Bound.BonusRoom
import Smb.Bound.BonusRangeDP

/-!
# Facts for the bonus room's range search: the map, the inputs, and what fires the side pipe
-/

namespace Smb.Goal.BonusDP
open Smb Smb.Movement Smb.Goal.BonusRoom

/-! ## The map -/

theorem mapBytes_size : mapBytes.toArray.size = 416 := by native_decide

theorem bonus_get (n : Nat) : bonusMap.data.get! n = if h : n < 416 then mapBytes.toArray[n]'(by rw [mapBytes_size]; exact h) else 0 := by
  show mapBytes.toArray[n]! = _
  split
  · rename_i h; exact getElem!_pos _ _ _
  · rename_i h; rw [getElem!_neg _ _ (by rw [mapBytes_size]; exact h)]; rfl

theorem mapBytes_no11 : ∀ n : Fin 416, mapBytes.toArray[n.val]'(by rw [mapBytes_size]; exact n.isLt) ≠ 0x11 := by native_decide
theorem mapBytes_1F : ∀ n : Fin 416, mapBytes.toArray[n.val]'(by rw [mapBytes_size]; exact n.isLt) = 0x1F → n.val = 179 := by native_decide
theorem mapBytes_6C : ∀ n : Fin 416, mapBytes.toArray[n.val]'(by rw [mapBytes_size]; exact n.isLt) ≠ 0x6C := by native_decide

theorem tile_no11 (c r : Nat) : bonusMap.tile c r ≠ 0x11 := by
  unfold Map.tile
  simp only [show bonusMap.base = 0 from rfl, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, bonus_get]
  split
  · rename_i h; exact mapBytes_no11 ⟨_, h⟩
  · decide

theorem tile_no6C (c r : Nat) : bonusMap.tile c r ≠ 0x6C := by
  unfold Map.tile
  simp only [show bonusMap.base = 0 from rfl, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, bonus_get]
  split
  · rename_i h; exact mapBytes_6C ⟨_, h⟩
  · decide

theorem tile_1F (c r : Nat) (hr : r < 13) (h : bonusMap.tile c r = 0x1F) : c = 13 ∧ r = 10 := by
  unfold Map.tile at h
  simp only [show bonusMap.base = 0 from rfl, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, bonus_get] at h
  split at h
  · rename_i hn
    have := mapBytes_1F ⟨_, hn⟩ h
    simp only at this
    omega
  · exact absurd h (by decide)

theorem tileAt_no11 (t : T) (x y : Nat) : tileAt bonusMap t x y ≠ 0x11 := by
  unfold tileAt; dsimp only; split
  · decide
  · exact tile_no11 _ _

theorem tileAt_no6C (t : T) (x y : Nat) : tileAt bonusMap t x y ≠ 0x6C := by
  unfold tileAt; dsimp only; split
  · decide
  · exact tile_no6C _ _

/-- The side pipe's mouth is the one `$1F` tile: column 13, row 10. -/
theorem tileAt_1F (t : T) (x y : Nat) (h : tileAt bonusMap t x y = 0x1F) :
    (t.pixel + x) / 16 = 13 ∧ ((((t.s.y.toNat + y) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF) / 16 = 10 := by
  unfold tileAt at h; dsimp only at h
  split at h
  · exact absurd h (by decide)
  · rename_i hr
    exact tile_1F _ _ (by omega) h

/-! ## The inputs -/

theorem routine_sig (rawlr lr a : UInt8) (i j : In) (s : S) (hb : i.b = j.b) (hod : (i.other || i.down) = (j.other || j.down)) :
    routine rawlr lr a i s = routine rawlr lr a j s := by
  unfold routine; rw [hb, hod]

/-- Inputs that agree on what `tStep` reads give the same frame. -/
theorem tStep_sig (m : Map) (t : T) (i j : In) (hr : i.r = j.r) (hl : i.l = j.l) (hb : i.b = j.b) (ha : i.a = j.a)
    (hd : i.down = j.down) (hod : (i.other || i.down) = (j.other || j.down)) : tStep m i t = tStep m j t := by
  have hpre : pre i t = pre j t := by
    have hro : ∀ rawlr lr a s, routine rawlr lr a i s = routine rawlr lr a j s := fun _ _ _ _ => routine_sig _ _ _ i j _ hb hod
    unfold pre lrOf rawlrOf s1Of aOf
    simp only [hr, hl, hb, ha, hd, hro]
  rw [tStep_eq, tStep_eq]
  unfold tail midOf setPrevA
  rw [hpre, ha, hd]

theorem collide_down (d : Bool) (t : T) : collide bonusMap d t = collide bonusMap false t := by
  rw [collide_eq, collide_eq]
  have : ∀ t3, cFeet bonusMap d t3 = cFeet bonusMap false t3 := by
    intro t3
    unfold cFeet
    have h : (tileAt bonusMap t3 0x0C 0x20 == 0x11) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact tileAt_no11 _ _ _
    simp only [h, Bool.and_false, Bool.false_and]
  unfold cAfter
  simp only [this]

/-- In the air only these buttons do anything. -/
def airIn (i : In) : In := ⟨i.r, i.l, false, i.a, false, false, false⟩

theorem jumpStart_air (a : UInt8) (s : S) (h : s.st ≠ 0) : jumpStart a s = s := by
  unfold jumpStart
  split
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact absurd hc.2 h
  · rfl

theorem s1Of_st (i : In) (s : S) (h : s.st ≠ 0) : (s1Of i s).st = s.st := by
  unfold s1Of
  rw [jumpStart_air (aOf i) { s with t783 := if s.t783 != 0 then s.t783 - 1 else 0 } h]

theorem tStep_air (t : T) (i : In) (h : t.s.st ≠ 0) : tStep bonusMap i t = tStep bonusMap (airIn i) t := by
  have h0 : (t.s.st == 0) = false := by simpa using h
  have h1 := s1Of_st i t.s h
  have h1' : ((s1Of i t.s).st == 0) = false := by rw [h1]; exact h0
  have hlr : lrOf (airIn i) t.s = lrOf i t.s := by
    unfold lrOf; rw [h0]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, airIn]; rfl
  have hsc : ∀ lr b, speedClass lr b (s1Of i t.s) = speedClass lr false (s1Of i t.s) := by
    intro lr b; unfold speedClass running; simp only [h1', Bool.false_eq_true, ↓reduceIte]
  have hfc : ∀ lr b, frictionClass lr b (s1Of i t.s) = frictionClass lr false (s1Of i t.s) := by
    intro lr b; unfold frictionClass running; simp only [h1', Bool.false_eq_true, ↓reduceIte]
  have hts : ∀ lr b, timerSet lr b (s1Of i t.s) = s1Of i t.s := by
    intro lr b; unfold timerSet; simp only [h1', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hro : ∀ rawlr lr a, routine rawlr lr a (airIn i) (s1Of i t.s) = routine rawlr lr a i (s1Of i t.s) := by
    intro rawlr lr a; unfold routine; simp only [h1', Bool.false_eq_true, ↓reduceIte]
  have hpre : pre i t = pre (airIn i) t := by
    unfold pre
    simp only [hlr, show s1Of (airIn i) t.s = s1Of i t.s from rfl, hsc, hfc, hts, hro,
      show rawlrOf (airIn i) = rawlrOf i from rfl, show aOf (airIn i) = aOf i from rfl]
  rw [tStep_eq, tStep_eq]
  unfold tail midOf setPrevA
  rw [hpre, collide_down i.down, collide_down (airIn i).down]
  rfl

theorem aIn_all : ∀ r l a : Bool, (⟨r, l, false, a, false, false, false⟩ : In) ∈ aIn := by native_decide
theorem gIn_all : ∀ r l b a o d : Bool, (⟨r, l, b, a, (if d then false else o), d, false⟩ : In) ∈ gIn := by native_decide

theorem airIn_mem (i : In) : airIn i ∈ aIn := aIn_all _ _ _

/-- Every input acts as one of `gIn`. -/
theorem gIn_cover (i : In) : ∃ j ∈ gIn, ∀ m t, tStep m i t = tStep m j t := by
  rcases i with ⟨r, l, b, a, o, d, tm⟩
  refine ⟨⟨r, l, b, a, (if d then false else o), d, false⟩, gIn_all _ _ _ _ _ _, ?_⟩
  intro m t
  apply tStep_sig <;> try rfl
  cases d <;> cases o <;> rfl

/-! ## What fires the side pipe -/

theorem impede_evt (t : T) (d : UInt8) : (impede t d).evt = t.evt := by
  unfold impede; split <;> (try split) <;> rfl
theorem headCheck_evt (m : Map) (t : T) : (headCheck m t).evt = t.evt ∧ (headCheck m t).pos = t.pos ∧
    (headCheck m t).s.y = t.s.y ∧ (headCheck m t).s.st = t.s.st := by
  have : headCheck m t = t ∨ headCheck m t = { t with s := { t.s with vy := 1 } } ∨
      headCheck m t = { t with t784 := 0x10, s := { t.s with vy := 0 } } := by
    unfold headCheck; dsimp only
    repeat' split
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  rcases this with h | h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem sideTile_some (m : Map) (t : T) (x : Nat) (c : UInt8) (h : sideTile m t x = some c) :
    c = 0xFF ∨ c = tileAt m t x 0x18 := by
  unfold sideTile at h
  dsimp only at h
  repeat' split at h
  all_goals first | (injection h with h; subst h; first | exact Or.inl rfl | exact Or.inr rfl) | cases h

theorem sideHit_evt (t : T) (c d : UInt8) (h : (sideHit t c d).evt = 1) :
    t.evt = 1 ∨ (t.s.st = 0 ∧ (c = 0x6C ∨ c = 0x1F)) := by
  unfold sideHit at h
  dsimp only at h
  split at h
  · exact Or.inl h
  · split at h
    · split at h
      · cases h
      · exact Or.inl h
    · split at h
      · exact Or.inl h
      · rw [impede_evt] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hc
          exact Or.inr ⟨hc.1.1, hc.2⟩
        · exact Or.inl h

theorem cSides_evt (t : T) (h : (cSides bonusMap t).evt = 1) :
    t.evt = 1 ∨ (t.s.st = 0 ∧ (tileAt bonusMap t 2 0x18 = 0x1F ∨ tileAt bonusMap t 0x0D 0x18 = 0x1F)) := by
  unfold cSides at h
  split at h
  · rename_i c hc
    rcases sideHit_evt t c 2 h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · rcases sideTile_some _ _ _ _ hc with rfl | rfl
      · simp at h2
      · rcases h2 with h2 | h2
        · exact absurd h2 (tileAt_no6C _ _ _)
        · exact Or.inr ⟨h1, Or.inl h2⟩
  · split at h
    · rename_i c hc
      rcases sideHit_evt t c 1 h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · rcases sideTile_some _ _ _ _ hc with rfl | rfl
        · simp at h2
        · rcases h2 with h2 | h2
          · exact absurd h2 (tileAt_no6C _ _ _)
          · exact Or.inr ⟨h1, Or.inr h2⟩
    · exact Or.inl h

theorem cFeet_cases (m : Map) (d : Bool) (t : T) :
    cFeet m d t = none ∨ cFeet m d t = some t ∨ cFeet m d t = some { t with evt := 4 } ∨
      ∃ e : UInt8, (e = 3 ∨ e = t.evt) ∧
        cFeet m d t = some { t with evt := e, s := { t.s with y := (t.s.y &&& 0xF0), vy := 0, vf := 0, st := 0 } } := by
  unfold cFeet
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr ⟨_, Or.inl rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨_, Or.inr rfl, rfl⟩))

theorem cFeet_some (d : Bool) (t t4 : T) (ht : t.s.st ≠ 0) (he : t.evt = 0) (h : cFeet bonusMap d t = some t4) :
    t4.pos = t.pos ∧ t4.evt ≠ 1 ∧ (t4.s.st = 0 → t4.s.y = t.s.y &&& 0xF0) := by
  rcases cFeet_cases bonusMap d t with h' | h' | h' | ⟨e, he', h'⟩ <;> rw [h'] at h <;> cases h
  · exact ⟨rfl, by rw [he]; decide, fun h => absurd h ht⟩
  · exact ⟨rfl, by show (4 : UInt8) ≠ 1; decide, fun h => absurd h ht⟩
  · refine ⟨rfl, ?_, fun _ => rfl⟩
    rcases he' with rfl | rfl
    · show (3 : UInt8) ≠ 1; decide
    · show t.evt ≠ 1; rw [he]; decide

theorem tFall_pos (t : T) : (tFall t).pos = t.pos := by unfold tFall; dsimp only; split <;> rfl
theorem tFall_evt (t : T) : (tFall t).evt = t.evt := by unfold tFall; dsimp only; split <;> rfl
theorem setPrevA_pos (i : In) (t : T) : (setPrevA i t).pos = t.pos := rfl
theorem setPrevA_evt (i : In) (t : T) : (setPrevA i t).evt = t.evt := rfl
theorem setPrevA_yh (i : In) (t : T) : (setPrevA i t).yh = t.yh := rfl
theorem setPrevA_y (i : In) (t : T) : (setPrevA i t).s.y = t.s.y := rfl
theorem midOf_evt (i : In) (t : T) : (midOf i t).evt = t.evt := by rw [midOf_mk]

theorem row10n : ∀ n : Fin 256, (((((n.val &&& 0xF0) + 0x18) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF) / 16 = 10 → 176 ≤ n.val := by
  native_decide

theorem row10 (y : UInt8) (h : (((((y &&& 0xF0).toNat + 0x18) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF) / 16 = 10) : 176 ≤ y := by
  rw [UInt8.toNat_and] at h
  rw [UInt8.le_iff_toNat_le]
  exact row10n ⟨y.toNat, y.toNat_lt⟩ h

/-- **The side pipe fires only from the floor by its mouth**: after the move Mario is at `X` 195 or more, and after
the fall at `Y` 176 or more on the screen's page. -/
theorem event_pos (i : In) (t : T) (he : t.evt = 0) (h : (tStep bonusMap i t).evt = 1) :
    195 ≤ (midOf i t).pixel ∧ (midOf i t).pixel ≤ 221 ∧ (tFall (midOf i t)).yh = 1 ∧ 176 ≤ (tFall (midOf i t)).s.y := by
  rw [tStep_eq] at h
  unfold tail at h
  -- the state collide sees
  generalize hZ : setPrevA i (tFall (midOf i t)) = Z at h
  have hZpos : Z.pos = (midOf i t).pos := by rw [← hZ, setPrevA_pos, tFall_pos]
  have hZyh : Z.yh = (tFall (midOf i t)).yh := by rw [← hZ, setPrevA_yh]
  have hZy : Z.s.y = (tFall (midOf i t)).s.y := by rw [← hZ, setPrevA_y]
  have hZe : Z.evt = 0 := by rw [← hZ, setPrevA_evt, tFall_evt, midOf_evt]; exact he
  rw [collide_eq] at h
  have hc1 : (c1 Z).evt = Z.evt ∧ (c1 Z).pos = Z.pos ∧ (c1 Z).yh = Z.yh ∧ (c1 Z).s.y = Z.s.y ∧ (c1 Z).s.st ≠ 0 := by
    unfold c1; split
    · exact ⟨rfl, rfl, rfl, rfl, by show (2 : UInt8) ≠ 0; decide⟩
    · rename_i hs
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hs
      exact ⟨rfl, rfl, rfl, rfl, hs.1⟩
  split at h
  · rw [hc1.1, hZe] at h; cases h
  rename_i hyh
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hyh
  split at h
  · exact absurd (hc1.1.trans hZe ▸ h) (by simp)
  -- past the head check
  generalize hW : headCheck bonusMap (cColl (c1 Z)) = W at h
  have hW' := headCheck_evt bonusMap (cColl (c1 Z))
  rw [hW] at hW'
  obtain ⟨hWe, hWpos, hWy, hWst⟩ := hW'
  have hWe0 : W.evt = 0 := by rw [hWe]; exact hc1.1.trans hZe
  have hWst0 : W.s.st ≠ 0 := by rw [hWst]; exact hc1.2.2.2.2
  unfold cAfter at h
  split at h
  · rw [impede_evt, hWe0] at h; cases h
  rename_i t4 h4
  obtain ⟨h4pos, h4e, h4st⟩ := cFeet_some _ W t4 hWst0 hWe0 h4
  split at h
  · rename_i h44; simp only [beq_iff_eq] at h44; rw [h44] at h; cases h
  rcases cSides_evt t4 h with h | ⟨hst, htile⟩
  · exact absurd h h4e
  have hy4 := h4st hst
  -- the tile's row and column
  have hp : t4.pos = (midOf i t).pos := by
    rw [h4pos, hWpos, show (cColl (c1 Z)).pos = (c1 Z).pos from rfl, hc1.2.1, hZpos]
  have hpix : t4.pixel = (midOf i t).pixel := by simp only [T.pixel, hp]
  have hyZ : t4.s.y = Z.s.y &&& 0xF0 := by
    rw [hy4, hWy, show (cColl (c1 Z)).s.y = (c1 Z).s.y from rfl, hc1.2.2.2.1]
  rcases htile with ht | ht <;> obtain ⟨hcol, hrow⟩ := tileAt_1F _ _ _ ht <;> rw [hyZ, hZy] at hrow <;>
    rw [hpix] at hcol
  all_goals exact ⟨by omega, by omega, by rw [← hZyh, ← hc1.2.2.1]; exact hyh, row10 _ hrow⟩

end Smb.Goal.BonusDP
