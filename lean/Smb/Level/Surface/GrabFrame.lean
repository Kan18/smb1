import Smb.Level.Surface.GrabFore
import Smb.Level.Surface.HaltFrame
import Smb.Level.Surface.LastFrame

/-!
# What the two halves say of a frame at whose end he is on the pole

`grabbed`: from `Forks` for the cuts of `GrabKit`.
-/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- The slide ended at once: in front of `FlagpoleRoutine`, in the RAM `t`, he was at `$A2` or below, or the flag (`$D4`, in the sixth slot) was at `$AA` or below. -/
def Foot (r' : Ram) : Prop := 0xA2 ≤ r' 0xCE ∨ ∃ t : Ram, t 0x0E = 4 ∧ 0xAA ≤ t 0xD4 ∧ ∀ a ∈ gripped, a ≠ 0x0E → r' a = t a

/-- **Behind the frame in which he takes the pole.** `r` is the RAM in front of it, `r'` behind it. -/
structure Grabbed (hi col : UInt8) (r r' : Ram) : Prop where
  on : r' 0x0E = 4 ∨ r' 0x0E = 5 ∧ Foot r'
  climbs : r' 0x1D = 3
  speed : r' 0x57 = 0
  force : r' 0x705 = 0
  score : r' 0x713 = 0x40
  side : r' 0x33 = 1 ∧ r' 0x86 = pixelAt col false ∨ r' 0x33 = 2 ∧ r' 0x86 = pixelAt col true
  lock : r' 0x723 = r 0x723 + 1
  height : r' 0x70F = r' 0xCE ∧ r' 0x10F = scoreRow (r' 0xCE)
  screen : r' 0xB5 = 1
  /-- `a` is the RAM in which `FlagpoleCollision` begins: the last lookup found a tile of the pole in that column, and his page, height and size are those of then. -/
  touch : ∃ a : Ram, (a 6 = col ∧ a 7 = hi) ∧ (a 3 = 0x24 ∨ a 3 = 0x25) ∧ ∀ i ∈ ([0x6D, 0xB5, 0xCE, 0x714, 0x754] : List UInt16), r' i = a i

theorem Did.free {r : Ram} {v : UInt8} (h : freeV.mem (r 0x0E) = true) (e : r 0x0E = v) (n : freeV.mem v = false) : False := by rw [e, n] at h; cases h

/-- Before the grab. -/
def Fore (r0 r : Ram) : Prop := freeV.mem (r 0x0E) = true ∧ r 0x723 = r0 0x723

theorem Fore.still {r0 x y : Ram} (h : ground.Still x y) (f : Fore r0 x) : Fore r0 y := by
  refine ⟨?_, (h.1 _ (List.mem_singleton.2 rfl)).trans f.2⟩
  rcases h.2 _ (List.mem_singleton.2 rfl) with k | k
  · have k : y 0x0E = x 0x0E := k
    rw [k]; exact f.1
  · exact k

theorem Fore.head {r0 r s : Ram} {g e : Bool} (t : Trip g e ground (effs2 (headJ.take 5)) r s) (f : Fore r0 r) : Fore r0 s := by
  refine Trip.inv (Fore r0) (fun m' hm x y st q => ?_) (fun j hj x y ef q => ?_) t f
  · have hm : m' = ground := by simpa [headJ, effs2] using hm
    subst hm; exact q.still st
  · have same {a b : Ram} (e : b = a) (q : Fore r0 a) : Fore r0 b := e ▸ q
    simp only [headJ, effs2, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact same ef q
    · exact same ef q
    · obtain ⟨_, _, _, _, o⟩ : Scroll.Scrolled x y := ef
      exact ⟨by rw [o _ (by decide)]; exact q.1, (o _ (by decide)).trans q.2⟩
    · exact same ef q
    · obtain ⟨e3, _, o⟩ : Sunk x y := ef
      exact ⟨by rw [e3]; decide, (o _ (by decide) (by decide)).trans q.2⟩

theorem hole_eff {x y : Ram} (h : holeJ.eff x y) : y = x ∧ x 0xB5 ≠ 1 := by
  obtain ⟨e, l, hl, k⟩ := h
  refine ⟨e, fun h1 => ?_⟩
  have := List.all_eq_true.1 (by native_decide : (goneC.all fun l => l.any fun d => d.1 == 0xB5 && !d.2.mem 1) = true) l hl
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
  obtain ⟨d, hd, e, n⟩ := this
  have := k d hd
  rw [e, h1, n] at this; cases this
theorem loose_still {x y : Ram} (st : loose.Still x y) (q : freeV.mem (x 0x0E) = true) : freeV.mem (y 0x0E) = true := by
  rcases st.2 (0x0E, freeV) (List.mem_singleton.2 rfl) with k | k
  · have k : y 0x0E = x 0x0E := k
    rw [k]; exact q
  · exact k

/-- The first half, if he is on the pole behind it: the grab, and nothing else of what follows it. -/
theorem fore_grab {r0 r s : Ram} (t : Trip false true ground (effs2 headJ) r s) (f : Fore r0 r) (e4 : s 0x0E = 4) :
    ∃ a b, Fore r0 a ∧ Took 5 6 a b ∧ on.Still b s := by
  have no {x : Ram} (h : freeV.mem (x 0x0E) = true) (e : x 0x0E = 4) : False := by rw [e] at h; cases h
  have five {g e : Bool} {x : Ram} (t : Trip g e ground (effs2 (headJ.take 5) ++ []) r x) : Fore r0 x := f.head (by simpa using t)
  rcases Halt.trip_mid (es := effs2 (headJ.take 6)) (fs := []) (show Trip false true ground (effs2 (headJ.take 6) ++ [(.opt, holeJ.eff, loose)]) r s from t) with t | ⟨a, b, t, k, st⟩
  · rcases Halt.trip_mid (es := effs2 (headJ.take 5)) (fs := []) (show Trip false true ground (effs2 (headJ.take 5) ++ [(.opt, grabJ.eff, on)]) r s from (by rw [List.append_nil] at t; exact t)) with t | ⟨a, b, t, k, st⟩
    · exact (no (five t).1 e4).elim
    · exact ⟨a, b, f.head t, k, st.2⟩
  · obtain ⟨e, n⟩ := hole_eff k
    subst e
    rcases Halt.trip_mid (es := effs2 (headJ.take 5)) (fs := []) (show Trip false true ground (effs2 (headJ.take 5) ++ [(.opt, grabJ.eff, on)]) r b from t) with t | ⟨a, c, t, k, st'⟩
    · exact (no (loose_still st.2 (five t).1) e4).elim
    · have k : Took 5 6 a c := k
      refine (n ?_).elim
      rw [st'.2.1 0xB5 (by decide), k.same 0xB5 (by decide) (by decide)]; exact k.screen

/-! ## The second half -/

def Gone (r : Ram) : Prop := r 0x0E = 0xA ∨ r 0x0E = 0xB
theorem Gone.not {r : Ram} (g : Gone r) (h : r 0x0E = 4 ∨ r 0x0E = 5) : False := by
  rcases g with e | e <;> rw [e] at h <;> revert h <;> decide

theorem loadG_eff {x y : Ram} (h : loadG.eff x y) : ∀ a ∈ (0x57 :: gripped), y a = x a := h.2
theorem hit_gone {x y : Ram} (h : hitG.eff x y) : Gone y := by
  have h : Struck [0xA, 0xB] x y := h
  simpa [Gone] using h.1
theorem from_big {a : UInt8} {n : Nat} {u : UInt8} (hn : a.toNat = n) (h : (fromTo n 0xFF).mem u = true) : a ≤ u := by
  simp only [fromTo, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  rw [UInt8.le_iff_toNat_le]
  show a.toNat ≤ (UInt8.ofNat (n + i)).toNat
  rw [UInt8.toNat_ofNat', hn, Nat.mod_eq_of_lt (by omega)]; omega

theorem flag_eff {x y : Ram} (h : flagJ.eff x y) : (∀ a, a < 0x800 → inRanges Home.flagRanges a = false → y a = x a) ∧
    (Gone x ∧ Gone y ∨ x 0x0E = 4 ∧ (y 0x0E = 4 ∨ y 0x0E = 5 ∧ (0xA2 ≤ x 0xCE ∨ 0xAA ≤ x 0xD4))) := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := h
  obtain rfl := List.mem_singleton.1 hF
  refine ⟨same, ?_⟩
  have v {r : Ram} {u : UInt8} {l : Cells} (h : ∀ d ∈ l, d.2.mem (r d.1) = true) (hu : (0x0E, VS.set [u]) ∈ l) : r 0x0E = u := by simpa [VS.mem] using h _ hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · refine .inr ⟨v pre (by simp [onP]), ?_⟩
    obtain rfl := List.mem_singleton.1 hl
    exact (two (post (0x0E, .set [4, 5]) (List.mem_singleton.2 rfl))).imp id fun e => ⟨e, .inl (from_big (n := 0xA2) rfl (pre (0xCE, fromTo 0xA2 0xFF) (by simp [onP])))⟩
  · refine .inr ⟨v pre (by simp [onP]), ?_⟩
    obtain rfl := List.mem_singleton.1 hl
    exact (two (post (0x0E, .set [4, 5]) (List.mem_singleton.2 rfl))).imp id fun e => ⟨e, .inr (from_big (n := 0xAA) rfl (pre (0xD4, fromTo 0xAA 0xFF) (by simp [onP])))⟩
  · obtain rfl := List.mem_singleton.1 hl
    exact .inr ⟨v pre (by simp [onP]), .inl (v post (by simp))⟩
  · obtain rfl := List.mem_singleton.1 hl
    exact .inr ⟨v pre (by simp), .inl (v post (by simp))⟩
  · obtain rfl := List.mem_singleton.1 hl
    exact .inl ⟨by simpa [Gone, goneV, VS.mem] using pre (0x0E, goneV) (by simp), by simpa [Gone, goneV, VS.mem] using post (0x0E, goneV) (by simp)⟩
theorem flag_spares : (∀ a ∈ (0x57 :: gripped), a ≠ 0x0E → a < 0x800 ∧ inRanges Home.flagRanges a = false) := by decide

theorem Gone.tail {x y : Ram} {js : List (Station last)} (hj : js ⊆ gripT.js) (t : Trip true true hurt (effs2 js) x y) (g : Gone x) : Gone y := by
  have h1 {x y : Ram} (s : hurt.Still x y) (g : Gone x) : Gone y := by
    rcases s.2 _ (List.mem_singleton.2 rfl) with k | k
    · have k : y 0x0E = x 0x0E := k
      unfold Gone; rw [k]; exact g
    · simpa [Gone, VS.mem] using k
  have h2 {x y : Ram} (s : y 0x0E = x 0x0E) (g : Gone x) : Gone y := by unfold Gone; rw [s]; exact g
  refine Trip.inv Gone (fun m' hm a b st q => ?_) (fun j hm a b ef q => ?_) t g
  · rcases List.mem_cons.1 hm with rfl | hm
    · exact h1 st q
    · simp only [effs2, List.map_map, List.mem_map, Function.comp_apply] at hm
      obtain ⟨j, h, rfl⟩ := hm
      have h := hj h
      simp only [gripT, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact h1 st q
      · exact h2 (st.1 _ List.mem_cons_self) q
      · exact h1 st q
      · exact h2 (st.1 _ List.mem_cons_self) q
  · simp only [effs2, List.mem_map] at hm
    obtain ⟨j', h, rfl⟩ := hm
    have h := hj h
    simp only [gripT, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hit_gone ef
    · exact (flag_eff ef).2.elim (·.2) fun h => (q.not (.inl h.1)).elim
    · exact hit_gone ef
    · exact h2 (loadG_eff ef _ (by decide)) q

/-- What the second half does to someone on the pole. -/
theorem grip_tail {s r' : Ram} (t : Trip true true grip (effs2 gripT.js) s r') (e4 : s 0x0E = 4) (z : s 0x57 = 0) (on : r' 0x0E = 4 ∨ r' 0x0E = 5) :
    r' 0x57 = 0 ∧ (∀ a ∈ gripped, a ≠ 0x0E → r' a = s a) ∧ (r' 0x0E = 4 ∨ r' 0x0E = 5 ∧ Foot r') := by
  -- `u` is where the part behind the foot of the pole begins
  let K (u x : Ram) : Prop := x 0x57 = 0 ∧ ∀ a ∈ gripped, x a = u a
  have still {u x y : Ram} (h : grip.Still x y) (k : K u x) : K u y := by
    refine ⟨?_, fun a ha => (h.1 a ha).trans (k.2 a ha)⟩
    rcases h.2 _ (List.mem_singleton.2 rfl) with q | q
    · exact q.trans k.1
    · simpa [VS.mem] using q
  have load {u x y : Ram} (h : loadG.eff x y) (k : K u x) : K u y :=
    ⟨(loadG_eff h _ List.mem_cons_self).trans k.1, fun a ha => (loadG_eff h a (List.mem_cons_of_mem _ ha)).trans (k.2 a ha)⟩
  -- behind the place of the foot: hurt when the time is up, or the loader
  have last2 {u x : Ram} (k : K u x) (t : Trip true true grip (effs2 (gripT.js.drop 2)) x r') : K u r' := by
    rcases Trip.opt t with t | ⟨a, b, _, h, t⟩
    · obtain ⟨a, b, h1, h2, _, t⟩ := Trip.must t
      exact still t (load h2 (still h1 k))
    · exact ((Gone.tail (js := gripT.js.drop 3) (List.drop_subset _ _) t (hit_gone h)).not on).elim
  have k0 : K s s := ⟨z, fun _ _ => rfl⟩
  rcases Trip.opt t with t | ⟨a, b, _, h, t⟩
  · obtain ⟨a, b, h1, h, t⟩ := Trip.must (show Trip true true grip ((.must, flagJ.eff, grip) :: effs2 (gripT.js.drop 2)) s r' from t)
    have ka := still h1 k0
    obtain ⟨f4, f⟩ := flag_eff h
    have f4 {i : UInt16} (hi : i ∈ (0x57 :: gripped)) (n : i ≠ 0x0E) : b i = a i := by
      obtain ⟨h1, h2⟩ := flag_spares i hi n
      exact f4 i h1 h2
    have k := last2 (u := b) ⟨(f4 List.mem_cons_self (by decide)).trans ka.1, fun _ _ => rfl⟩ t
    have same : ∀ i ∈ gripped, i ≠ 0x0E → r' i = a i := fun i hi n => (k.2 i hi).trans (f4 (List.mem_cons_of_mem _ hi) n)
    have eE := k.2 0x0E List.mem_cons_self
    refine ⟨k.1, fun i hi n => (same i hi n).trans (ka.2 i hi), ?_⟩
    rcases f with ⟨_, g⟩ | ⟨f1, e | ⟨e, f3⟩⟩
    · exact (Gone.not (r := r') (by unfold Gone; rw [eE]; exact g) on).elim
    · exact .inl (eE.trans e)
    · refine .inr ⟨eE.trans e, f3.imp (fun h => ?_) fun h => ⟨a, f1, h, same⟩⟩
      rw [same 0xCE (by decide) (by decide)]; exact h
  · exact ((Gone.tail (js := gripT.js.drop 1) (List.drop_subset _ _) t (hit_gone h)).not on).elim

/-! ## The frame -/

theorem grabbed {r r' : Ram} (h : Forked grabEnd ground (effs2 headJ) [freeT, gripT] r r') (m : freeV.mem (r 0x0E) = true) (on : r' 0x0E = 4 ∨ r' 0x0E = 5) :
    Grabbed 5 6 r r' := by
  have no {x : Ram} (h : freeV.mem (x 0x0E) = true) (e : x 0x0E = 4 ∨ x 0x0E = 5) : False := by rcases e with e | e <;> rw [e] at h <;> cases h
  have f0 : Fore r r := ⟨m, rfl⟩
  rcases h with t | ⟨s, k, hk, _, hold, t, t'⟩
  · exact (no (f0.still (Surface.halted (es := effs2 (headJ.drop 2)) t (by decide))).1 on).elim
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · have q : freeV.mem (s 0x0E) = true := hold (0x0E, freeV) (by simp [freeT, freeC, midBox])
    refine (no (Trip.inv (fun x => freeV.mem (x 0x0E) = true) (fun m' hm x y st q => ?_) (fun j hj x y ef q => ?_) t' q) on).elim
    · have hm : m' = freeT.m := by simpa [freeT, effs2] using hm
      subst hm
      exact loose_still st q
    · simp only [freeT, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
      have hit (h : Struck [9, 0xA, 0xB, 0xC] x y) : freeV.mem (y 0x0E) = true := by
        have := h.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with e | e | e | e <;> rw [e] <;> rfl
      rcases hj with rfl | rfl | rfl
      · exact hit ef
      · exact hit ef
      · rw [loadG_eff ef 0x0E (by decide)]; exact q
  · have e4 : s 0x0E = 4 := by simpa [VS.mem] using hold (0x0E, .set [4]) (by simp [gripT, gripC, midBox])
    have z : s 0x57 = 0 := by simpa [VS.mem] using hold (0x57, .set [0]) (by simp [gripT, gripC, midBox])
    obtain ⟨a, b, fa, k, st⟩ := fore_grab t f0 e4
    have sb {i : UInt16} (hi : i ∈ (0x57 :: 0x756 :: gripped)) : s i = b i := st.1 i hi
    obtain ⟨g1, g2, g3⟩ := grip_tail t' e4 z on
    have q {i : UInt16} (hi : i ∈ gripped) (n : i ≠ 0x0E) : r' i = b i := (g2 i hi n).trans (sb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
    have w {i : UInt16} (hi : i ∈ gripped) (n : i ≠ 0x0E) (h : i < 0x800 ∧ inRanges grabW i = false) : r' i = a i := (q hi n).trans (k.same i h.1 h.2)
    have eC := w (i := 0xCE) (by decide) (by decide) (by decide)
    refine ⟨g3, (q (by decide) (by decide)).trans k.climbs, g1, (q (by decide) (by decide)).trans k.force, (q (by decide) (by decide)).trans k.score, ?_,
      ((q (by decide) (by decide)).trans k.lock).trans (by rw [fa.2]), ⟨?_, ?_⟩, (w (by decide) (by decide) (by decide)).trans k.screen,
      a, k.column, k.tile, ?_⟩
    · rw [q (i := 0x33) (by decide) (by decide), q (i := 0x86) (by decide) (by decide)]; exact k.side
    · rw [eC, q (i := 0x70F) (by decide) (by decide)]; exact k.height.1
    · rw [eC, q (i := 0x10F) (by decide) (by decide)]; exact k.height.2
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact w (by decide) (by decide) (by decide)

#print axioms grabbed
end Smb.Level.Surface.Grab
