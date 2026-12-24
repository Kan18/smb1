import Smb.Level.Surface.HaltGate
import Smb.Level.Surface.HaltRoute
import Smb.Level.Play.SmallFrame

/-!
# A frame of a small Mario in normal control, up to the pole, whatever the enemies do
-/
namespace Smb.Level.Surface.Halt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride Fall
open Smb.Bound.Opening33 (X readX)

/-- At most 640 a frame. -/
def Paced640 (n : Nat) (_ : X) (p : Nat) : Prop := p ≤ 40 * 256 + 640 * n
theorem paced640 : Runner 3196 1262 Paced640 where
  move _ h f := by obtain ⟨d, _, hp, hd⟩ := f.succ; unfold Paced640 at *; omega
  short hn h := by unfold Paced640 at h; omega
  slow h := h

/-- **Between two frames**: small, in normal control, at most `640 * n` from pixel 40. -/
structure Free (n l : Nat) (r : Ram) : Prop where
  hale : Hale r
  engine : r 0x0E = 8
  timer : r 0x747 = 0
  size : r 0x70B = 0
  small : r 0x756 = 0
  place : pace r ≤ 40 * 256 + 640 * n
  low : 2683 ≤ Scroll.screen r
  high : Scroll.screen r ≤ l

/-- **He is stopped**: he grows, or he dies. -/
structure Halted (n l : Nat) (r : Ram) : Prop where
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  low : 2683 ≤ Scroll.screen r
  high : Scroll.screen r ≤ l
  how : r 0x0E = 9 ∧ Hale r ∧ r 0x747 = 0xFF ∧ r 0x70B = 0 ∧ pace r ≤ 40 * 256 + 640 * n ∨ r 0x0E = 0xB ∧ r 0x756 = 0

/-- How such a frame ends. -/
inductive Ends (n l : Nat) (r : Ram) : Prop
  | free (h : Free n l r)
  /-- He holds the pole, or has slid down it. -/
  | pole (h : r 0x0E = 4 ∨ r 0x0E = 5)
  /-- Into a pipe or a hole. -/
  | down (h : Down r)
  | halted (h : Halted n l r)

/-! ## Trips -/

section
variable {g : Bool} {m m' : Follow} {R : Ram → Ram → Prop} {r r' : Ram}

/-- A cut in the middle that may be missed. -/
theorem trip_mid {fs : List (Play.Kind × (Ram → Ram → Prop) × Follow)} : ∀ {m : Follow} {es : List (Play.Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram},
    Trip false true m (es ++ (.opt, R, m') :: fs) r r' → Trip false true m (es ++ fs) r r' ∨ ∃ a b, Trip false true m es r a ∧ R a b ∧ Trip false true m' fs b r'
  | _, [], _, _, t => by
    rcases Trip.opt t with t | ⟨a, b, s, k, t⟩
    · exact .inl t
    · exact .inr ⟨a, b, ⟨rfl, s⟩, k, t⟩
  | _, s :: es, _, _, t => by
    rcases t with ⟨o, t⟩ | ⟨_, g, _⟩ | ⟨a, b, s1, k, t⟩
    · rcases trip_mid t with t | ⟨a, b, t, k, s⟩
      · exact .inl (.inl ⟨o, t⟩)
      · exact .inr ⟨a, b, .inl ⟨o, t⟩, k, s⟩
    · cases g
    · rcases trip_mid t with t | ⟨a', b', t, k', s⟩
      · exact .inl (.inr (.inr ⟨a, b, s1, k, t⟩))
      · exact .inr ⟨a', b', .inr (.inr ⟨a, b, s1, k, t⟩), k', s⟩

/-- A cut at the end that was missed. -/
theorem trip_miss : ∀ {m : Follow} {es : List (Play.Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram}, Trip g true m es r r' → Trip g true m (es ++ [(.opt, R, m')]) r r'
  | _, [], _, _, t => .inl ⟨rfl, t⟩
  | _, _ :: _, _, _, t => by
    rcases t with ⟨o, t⟩ | t | ⟨a, b, s1, k, t⟩
    · exact .inl ⟨o, trip_miss t⟩
    · exact .inr (.inl t)
    · exact .inr (.inr ⟨a, b, s1, k, trip_miss t⟩)

/-- Cuts at the end that need nothing. -/
theorem needs_end {fs gs : List (Station last)} (hj : ∀ j ∈ gs, ∀ x, j.2.1.need x) : ∀ {m : Follow} {js : List (Station last)} {r : Ram}, Needs2 m (js ++ fs) r → Needs2 m (js ++ gs) r
  | _, [], r, _ => Needs2.trivial hj r
  | _, _ :: _, _, ⟨h, k⟩ => ⟨fun e => needs_end hj (h e), fun a ha => ⟨(k a ha).1, fun b hb => needs_end hj ((k a ha).2 b hb)⟩⟩

/-- `P` up to the first cut, `W` behind it. -/
theorem trip_first {e : Bool} {P W : Ram → Prop} (pw : ∀ x, P x → W x) : ∀ {m : Follow} {es : List (Play.Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram},
    (∀ x y, m.Still x y → P x → P y) → (∀ s ∈ es, ∀ x y, s.2.1 x y → P x → W y) →
    (∀ m' ∈ es.map (·.2.2), ∀ x y, m'.Still x y → W x → W y) → (∀ s ∈ es, ∀ x y, s.2.1 x y → W x → W y) → Trip g e m es r r' → P r → W r'
  | _, [], _, _, h, _, _, _, t, p => pw _ (h _ _ t.2 p)
  | _, s :: es, _, _, h, h1, h2, h3, t, p => by
    rcases t with ⟨_, t⟩ | ⟨_, _, st⟩ | ⟨a, b, s1, k, t⟩
    · exact trip_first pw h (fun s hs => h1 s (List.mem_cons_of_mem _ hs)) (fun m' hm => h2 m' (List.mem_cons_of_mem _ hm)) (fun s hs => h3 s (List.mem_cons_of_mem _ hs)) t p
    · exact pw _ (h _ _ st p)
    · exact Trip.inv W h2 (fun s hs => h3 s (List.mem_cons_of_mem _ hs)) t (h1 _ List.mem_cons_self _ _ k (h _ _ s1 p))
end

/-! ## The second half -/

variable {n l : Nat} {r r' : Ram}

/-- At the enemies, before anything has hit him. -/
structure Fore (n l : Nat) (r : Ram) : Prop where
  engine : r 0x0E = 3 ∨ r 0x0E = 6 ∨ r 0x0E = 8 ∨ r 0x0E = 4
  timer : r 0x747 = 0
  size : r 0x70B = 0
  state : True
  run : r 0x0E = 8 → Hale r ∧ pace r ≤ 40 * 256 + 640 * n
  low : 2683 ≤ Scroll.screen r
  high : Scroll.screen r ≤ l

def Aft (n l : Nat) (r : Ram) : Prop := Fore n l r ∨ Halted n l r ∨ r 0x0E = 5

theorem Fore.quiet (h : Fore n l r) (d : Drift r r') (ld : ∀ a ∈ loading.held, r' a = r a) (e : ∀ a ∈ ([0x0E, 0x747, 0x70B] : List UInt16), r' a = r a) : Fore n l r' := by
  have e1 := e 0x0E (by decide)
  have sc := screen_congr ld
  exact ⟨by rw [e1]; exact h.engine, (e _ (by decide)).trans h.timer, (e _ (by decide)).trans h.size, trivial,
    fun k => by obtain ⟨g, p⟩ := h.run (e1.symm.trans k); exact ⟨d.hale g, by rw [d.pace]; exact p⟩, by rw [sc]; exact h.low, by rw [sc]; exact h.high⟩

theorem Halted.quiet (h : Halted n l r) (d : Drift r r') (ld : Scroll.screen r' = Scroll.screen r) (e : ∀ a ∈ ([0x0E, 0x747, 0x70B] : List UInt16), r' a = r a)
    (z : r' 0x756 = r 0x756 ∨ r' 0x756 = 0) : Halted n l r' := by
  have e1 := e 0x0E (by decide)
  refine ⟨?_, by rw [ld]; exact h.low, by rw [ld]; exact h.high, h.how.imp (fun ⟨a, g, u, s, p⟩ => ⟨e1.trans a, d.hale g, (e _ (by decide)).trans u, (e _ (by decide)).trans s, by rw [d.pace]; exact p⟩)
    fun ⟨a, b⟩ => ⟨e1.trans a, z.elim (·.trans b) id⟩⟩
  rcases d.air (0x1D, .set [0, 1, 2]) (by simp [airs]) with k | k
  · rw [k]; exact h.state
  · simpa [VS.mem] using k

theorem foes_cells {ex : List UInt16} (hx : 0x70B ∈ ex) {lo : Cells} (h : (foes ex lo).Still r r') : ∀ a ∈ ([0x0E, 0x747, 0x70B] : List UInt16), r' a = r a := by
  have q := foes_quiet h
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact q.keep _ (by simp)
  · exact q.keep _ (by simp)
  · exact q.keep _ (List.mem_append_right _ hx)

theorem Fore.foes {ex : List UInt16} (hx : 0x70B ∈ ex) {lo : Cells} (h : (Play.foes ex lo).Still r r') (f : Fore n l r) : Fore n l r' :=
  f.quiet (foes_drift h) (foes_load h) (foes_cells hx h)

theorem Aft.foes {ex : List UInt16} (hx : 0x70B ∈ ex) {lo : Cells} (hz : 0x756 ∈ ex ∨ (0x756, VS.set [0]) ∈ lo) (h : (Play.foes ex lo).Still r r') (f : Aft n l r) :
    Aft n l r' := by
  rcases f with f | f | f
  · exact .inl (f.foes hx h)
  · refine .inr (.inl (f.quiet (foes_drift h) (screen_congr (foes_load h)) (foes_cells hx h) ?_))
    rcases hz with hz | hz
    · exact .inl (h.1 _ (by simp only [Play.foes, List.mem_append]; exact .inr hz))
    · exact shrunk (List.mem_append_right _ hz) h
  · exact .inr (.inr ((foes_cells hx h _ (by decide)).trans f))

theorem struck_dies (h : Play.Struck [0xB] r r') (lo : 2683 ≤ Scroll.screen r) (hi : Scroll.screen r ≤ l) : Halted n l r' := by
  have e : r' 0x0E = 0xB := List.mem_singleton.1 h.1
  have sc := screen_congr (struck h).2.1
  exact ⟨h.2.2.1.imp id .inl, by rw [sc]; exact lo, by rw [sc]; exact hi, .inr ⟨e, h.2.2.2.2.2 e⟩⟩

theorem struck_only (h : Play.Struck [9, 0xB] r r' ∧ (r' 0x0E = 0xB ∨ r 0x0E = 8)) (f : Fore n l r) : Halted n l r' := by
  obtain ⟨h, k⟩ := h
  obtain ⟨d, ld, e, u, z⟩ := struck h
  have sc := screen_congr ld
  refine ⟨h.2.2.1.imp id .inl, by rw [sc]; exact f.low, by rw [sc]; exact f.high, ?_⟩
  by_cases b : r' 0x0E = 0xB
  · exact .inr ⟨b, h.2.2.2.2.2 b⟩
  · have e9 : r' 0x0E = 9 := by simpa [b] using e
    obtain ⟨g, p⟩ := f.run (k.resolve_left b)
    exact .inl ⟨e9, d.hale g, u, (z _ (by decide)).trans f.size, by rw [d.pace]; exact p⟩

theorem wrote {v : UInt8} (h : Did [⟨[(0x0E, 0x0E)], [⟨[], [[(0x0E, .set [v])]]⟩]⟩] r r') : r' 0x0E = v ∧ ∀ a, a < 0x800 → a ≠ 0x0E → r' a = r a := by
  obtain ⟨F, hF, q, hq, _, ⟨p, hp, post⟩, same⟩ := h
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hp
  refine ⟨by simpa [VS.mem] using post _ (List.mem_singleton.2 rfl), fun a h n => same a h ?_⟩
  simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases k : (0x0E : UInt16) ≤ a
  · right; intro k'; exact n (UInt16.le_antisymm k' k)
  · exact .inl k

theorem LoadEff.drift {A : Area} (h : LoadEff A r r') : Drift r r' := .of_same fun a ha => h.2 a (by revert a; decide)

theorem Aft.load (h : LoadEff last r r') (f : Aft n l r) : Aft n l r' := by
  have e {a : UInt16} (ha : a ∈ loadAll) : r' a = r a := h.2 a ha
  have sc : Scroll.screen r' = Scroll.screen r := by
    rcases h.1 with t | ⟨e1, e2, _⟩
    · exact screen_congr t
    · simp only [Scroll.screen, e1, e2]
  have c : ∀ a ∈ ([0x0E, 0x747, 0x70B] : List UInt16), r' a = r a := fun a ha => e (by revert a; decide)
  have d := LoadEff.drift h
  rcases f with f | f | f
  · have e1 := c 0x0E (by decide)
    exact .inl ⟨by rw [e1]; exact f.engine, (c _ (by decide)).trans f.timer, (c _ (by decide)).trans f.size, trivial,
      fun k => by obtain ⟨g, p⟩ := f.run (e1.symm.trans k); exact ⟨d.hale g, by rw [d.pace]; exact p⟩, by rw [sc]; exact f.low, by rw [sc]; exact f.high⟩
  · exact .inr (.inl (f.quiet d sc c (.inl (e (by decide)))))
  · exact .inr (.inr ((c _ (by decide)).trans f))

theorem Aft.dies (h : Play.Struck [0xB] r r') (f : Aft n l r) (lo : 2683 ≤ Scroll.screen r) (hi : Scroll.screen r ≤ l) : Aft n l r' := .inr (.inl (struck_dies h lo hi))

theorem tail_ends (t : Trip true true openMode (effs2 tailS) r r') (f : Fore n l r) : Ends n l r' := by
  let P : Ram → Prop := fun r => Fore n l r
  let W : Ram → Prop := fun r => Aft n l r ∧ 2683 ≤ Scroll.screen r ∧ Scroll.screen r ≤ l
  have scr {x y : Ram} (e : Scroll.screen y = Scroll.screen x) (h : 2683 ≤ Scroll.screen x ∧ Scroll.screen x ≤ l) : 2683 ≤ Scroll.screen y ∧ Scroll.screen y ≤ l := by rw [e]; exact h
  have slide {x y : Ram} (k : slideJ.eff x y) (h : 2683 ≤ Scroll.screen x ∧ Scroll.screen x ≤ l) : W y := by
    obtain ⟨e, o⟩ := wrote k
    exact ⟨.inr (.inr e), scr (screen_congr fun a ha => o a (by revert a; decide) (by revert a; decide)) h⟩
  have load {x y : Ram} (k : LoadEff last x y) (h : W x) : W y := ⟨h.1.load k, by
    have sc : Scroll.screen y = Scroll.screen x := by
      rcases k.1 with t | ⟨e1, e2, _⟩
      · exact screen_congr t
      · simp only [Scroll.screen, e1, e2]
    exact scr sc h.2⟩
  have dies {x y : Ram} (k : Play.Struck [0xB] x y) (h : 2683 ≤ Scroll.screen x ∧ Scroll.screen x ≤ l) : W y :=
    ⟨.inr (.inl (struck_dies k h.1 h.2)), scr (screen_congr (struck k).2.1) h⟩
  have w : W r' := by
    refine trip_first (P := P) (W := W) (fun x h => ⟨.inl h, h.low, h.high⟩) (fun x y s h => Fore.foes (List.mem_singleton.2 rfl) s h) (fun s hs x y k h => ?_) (fun m' hm x y s h => ?_)
      (fun s hs x y k h => ?_) t f
    · simp only [effs2, tailS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.inr (.inl (struck_only k h)), scr (screen_congr (struck k.1).2.1) ⟨h.low, h.high⟩⟩
      · exact dies k ⟨h.low, h.high⟩
      · exact slide k ⟨h.low, h.high⟩
      · have k : y = x := k.1
        subst k; exact ⟨.inl h, h.low, h.high⟩
      · exact load k ⟨.inl h, h.low, h.high⟩
    · simp only [effs2, tailS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact ⟨h.1.foes (List.mem_singleton.2 rfl) (.inr mem_small) s, scr (screen_congr (foes_load s)) h.2⟩
      · exact ⟨h.1.foes (List.mem_singleton.2 rfl) (.inr mem_small) s, scr (screen_congr (foes_load s)) h.2⟩
      all_goals exact ⟨h.1.foes (by decide) (.inl (by decide)) s, scr (screen_congr (foes_load s)) h.2⟩
    · simp only [effs2, tailS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨k, k'⟩ := k
        rcases h.1 with f | f | f
        · exact ⟨.inr (.inl (struck_only ⟨k, k'⟩ f)), scr (screen_congr (struck k).2.1) h.2⟩
        · have b : y 0x0E = 0xB := k'.resolve_right fun e => by rcases f.how with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [e] at a <;> cases a
          exact dies ⟨List.mem_singleton.2 b, k.2⟩ h.2
        · have b : y 0x0E = 0xB := k'.resolve_right fun e => by rw [e] at f; cases f
          exact dies ⟨List.mem_singleton.2 b, k.2⟩ h.2
      · exact dies k h.2
      · exact slide k h.2
      · have k : y = x := k.1
        subst k; exact h
      · exact load k h
  have fact : ∃ y : Ram, (∃ l ∈ altsS, ∀ c ∈ l, c.2.mem (y c.1) = true) ∧ r' 0x756 = y 0x756 ∧ r' 0x0E = y 0x0E := by
    rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> exact alts_tail t
  rcases w.1 with f | f | f
  · rcases f.engine with e | e | e | e
    · exact .down (.inr e)
    · exact .down (.inl e)
    · obtain ⟨g, p⟩ := f.run e
      refine .free ⟨g, e, f.timer, f.size, ?_, p, f.low, f.high⟩
      obtain ⟨y, ⟨l, hl, k⟩, e6, eE⟩ := fact
      simp only [altsS, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact e6.trans (by simpa [VS.mem] using k _ (List.mem_singleton.2 rfl))
      · have k := k _ (List.mem_singleton.2 rfl)
        rw [← eE, e] at k; exact absurd k (by decide)
    · exact .pole (.inl e)
  · exact .halted f
  · exact .pole (.inr f)

/-! ## The frame -/

theorem halt_kinds (h1 : ∃ h, last.tripOk h (some (0xAEF6, lastS)) none waiting (cuts2 headS) [gateBox stS] [] = true)
    (h2 : ∀ e ∈ ([3, 6, 8, 4] : List UInt8), tailOk e) : Parts last cellsS stS (0xAEF6, lastS) waiting headS openMode tailS where
  start := halt_start
  gate := ⟨_, halt_gate⟩
  head := h1
  tails := fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact h2 e he
  within := by native_decide
  ext := Area.routine last_loader
  low := last_low

theorem end_need : ∀ j ∈ ([(.opt, poleJ, gripped), pushS] : List (Station last)), ∀ x, j.2.1.need x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl) x <;> exact True.intro
theorem tail_need : ∀ j ∈ tailS, ∀ r, j.2.1.need r := by
  simp only [tailS, List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl | rfl) r <;> exact True.intro
theorem lane_is : lastKit.lane = 3196 := rfl
theorem fore_is : foreS ++ [pushS] = lastKit.runs lastKit.incJ moveS [0x756] := rfl
theorem fore_effs : effs2 foreS ++ [(.opt, Push.Pushed, pushed [0x756])] = effs2 (lastKit.runs lastKit.incJ lastKit.moveJ [0x756]) := rfl
theorem head_effs : effs2 headS = effs2 foreS ++ (.opt, poleJ.eff, gripped) :: [(.opt, Push.Pushed, pushed [0x756])] := rfl

/-- `Kit.loose_needs` for `moveS`: `Hale` says that he does not climb. -/
theorem moveS_needs {F : Nat → X → Nat → Prop} {N : Nat} (R : Runner lastKit.lane N F) (hn : n < N) {b : Nat} (T : Truck lastKit.watch last.listEnd b 2683 l r) (hl : l + 3 < 0xFF00)
    (h : Unjolted F n r) (dk : r 0x74E ≠ 0) : Needs2 waiting (lastKit.runs lastKit.incJ moveS []) r := by
  have W : ∀ a b' c, waiting.Still r a → lastKit.incJ.eff a b' → waiting.Still b' c → ∀ d y, lastKit.moveJ.eff c d → Near [] d y →
      Hale y ∧ pace y < lastKit.lane * 256 ∧ Truck lastKit.watch last.listEnd (b + 3) 2683 (l + 3) d := by
    intro a b' c h1 h2 h3 d y h4 h5
    obtain ⟨rd, _⟩ := ready_inc h1 h2 h3
    have gc := rd.drift.hale h.hale
    have zc : c 0x70B = 0 := (rd.keep _ (by decide)).trans h.size
    have c8 : c 0x0E = 8 := (rd.keep _ (by decide)).trans h.engine
    have Tc := T.congr rd.load
    obtain ⟨g', _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 (.inl rfl)
    refine ⟨g', ?_, T'⟩
    have S : Steer c := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
    have P := paced_moved c8 (by rw [rd.keep _ (by decide)]; exact dk) S (Tc.world (by omega)) h4 h5.col (h5.same _ (by simp)) (.inl rfl) (v := y 0x57) (.inl rfl)
    have ex : readX c = { readX r with v := r 0x57 } := by rw [rd.drift.speeds, rd.keep _ (by decide)]
    rw [ex, rd.drift.pace] at P
    exact R.short hn (R.move hn (h.run _ (.inl rfl)) P)
  refine runs_needs (fun _ => trivial) (by simp) fun a b' c h1 h2 h3 => ?_
  obtain ⟨n1, n2⟩ := Kit.needs_of (k := lastKit) (j := moveJointAt last lastKit.lim [8, 0xA] lastKit.move) (ex := []) (b := b + 3) (fun _ => trivial) (W a b' c h1 h2 h3) hl
  refine ⟨⟨n1, fun d _ e => ⟨_, List.mem_singleton.2 rfl, fun x hx => ?_⟩⟩, n2⟩
  obtain rfl := List.mem_singleton.1 hx
  have g := (W a b' c h1 h2 h3 d d e (moving_near (.refl _ _))).1.firm.falls.state
  simpa [VS.mem] using g

theorem pole_eff {a b : Ram} (h : poleJ.eff a b) : b 0x0E = 4 ∧ ∀ i, i < 0x800 → inRanges poleW i = false → b i = a i := by
  obtain ⟨F, hF, q, hq, _, ⟨p, hp, post⟩, same⟩ := h
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hp
  exact ⟨by simpa [VS.mem] using post _ (List.mem_singleton.2 rfl), same⟩

/-- From the pole on: he holds it, or he falls into a hole. -/
theorem pole_end {b s : Ram} (t : Trip false true gripped [(.opt, Push.Pushed, pushed [0x756])] b s) (e : b 0x0E = 4) : (s 0x0E = 4 ∨ s 0x0E = 6) ∧ Scroll.screen s = Scroll.screen b := by
  have H {x : Ram} (st : gripped.Still b x) : (x 0x0E = 4 ∨ x 0x0E = 6) ∧ Scroll.screen x = Scroll.screen b := by
    refine ⟨?_, screen_congr fun i hi => st.1 i (by revert i; decide)⟩
    rcases st.2 (0x0E, .set [4, 6]) (List.mem_singleton.2 rfl) with k | k
    · exact .inl (k.trans e)
    · simpa [VS.mem] using k
  rcases Trip.opt t with t | ⟨x, y, h1, p, t⟩
  · exact H t.2
  · obtain ⟨x4, xs⟩ := H h1
    have h2 := t.2
    have ys : Scroll.screen y = Scroll.screen x := screen_congr fun i hi => p.1 i (by revert i; decide)
    have ss : Scroll.screen s = Scroll.screen y := screen_congr fun i hi => h2.1 i (by revert i; decide)
    refine ⟨?_, ss.trans (ys.trans xs)⟩
    have ey : y 0x0E = x 0x0E := p.1 _ (by decide)
    rcases h2.2 (0x0E, .set [6]) (by simp [pushed, moving]) with k | k
    · rw [k, ey]; exact x4
    · exact .inr (by simpa [VS.mem] using k)

attribute [local irreducible] last in
theorem free_frame_of (h1 : ∃ h, last.tripOk h (some (0xAEF6, lastS)) none waiting (cuts2 headS) [gateBox stS] [] = true)
    (h2 : ∀ e ∈ ([3, 6, 8, 4] : List UInt8), tailOk e) {c : Plan.Core} (he : Entry last.Between c) (task : c.p.ram 0x746 = 0)
    (h : Free n l c.p.ram) (hn : n < 1262) (hl : l + 3 < 0xFF00) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => last.Between r ∧ Ends (n + 1) (l + 3) r) c' := by
  have dk := lastKit.dry _ he.ram.mem
  have R : Runner lastKit.lane 1262 Paced640 := by rw [lane_is]; exact paced640
  have U : Unjolted Paced640 n c.p.ram := ⟨h.hale, h.engine, h.timer, h.size, fun _ _ => h.place⟩
  have T : Truck lastKit.watch last.listEnd 0 2683 l c.p.ram := ⟨fun i => i.elim, fun i => i.elim, h.low, h.high⟩
  have x := (halt_kinds h1 h2).route he (by
      simp only [stS, stOpen, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl | rfl | rfl | rfl) <;> simp [VS.mem, h.engine, h.timer, h.size, h.small, task])
    (needs_end (fs := [pushS]) end_need (by rw [fore_is]; exact needs_held (moveS_needs R hn T hl U dk)))
    fun s _ _ _ => Needs2.trivial tail_need s
  rw [last_spec] at x
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := x.2 m c' t
  refine ⟨m1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s, kn, t1, t2⟩
  · -- a pause
    have q := waiting_quiet (gate_end t (by simp [headS, foreS, pushS, effs2]))
    have k {a : UInt16} (ha : a ∈ allCells) := waiting_same (gate_end t (by simp [headS, foreS, pushS, effs2])) a ha
    have sc := screen_congr q.load
    exact .free ⟨q.drift.hale h.hale, (k (by decide)).trans h.engine, (k (by decide)).trans h.timer, (k (by decide)).trans h.size, (k (by decide)).trans h.small,
      by rw [q.drift.pace]; have := h.place; omega, by rw [sc]; exact h.low, by rw [sc]; have := h.high; omega⟩
  · obtain ⟨hE, hc⟩ := knows_tail kn
    have z7 : s 0x747 = 0 := by simpa [VS.mem] using hc (0x747, .set [0]) (by simp)
    have zB : s 0x70B = 0 := by simpa [VS.mem] using hc (0x70B, .set [0]) (by simp)
    have en : s 0x0E = 3 ∨ s 0x0E = 6 ∨ s 0x0E = 8 ∨ s 0x0E = 4 := by simpa using hE
    refine tail_ends t2 ?_
    rw [head_effs] at t1
    rcases trip_mid t1 with t1 | ⟨a, b, t1, k, st⟩
    · rw [fore_effs] at t1
      obtain ⟨T', g, _, _, ru⟩ := Kit.loose_head R hn (runs_less t1) T hl U dk
      exact ⟨en, z7, zB, trivial, fun _ => ⟨g, ru _ (.inl rfl)⟩, T'.low, T'.high⟩
    · have t1 := trip_miss (R := Push.Pushed) (m' := pushed [0x756]) t1
      rw [fore_effs] at t1
      obtain ⟨T', _⟩ := Kit.loose_head R hn (runs_less t1) T hl U dk
      obtain ⟨e4, o⟩ := pole_eff k
      obtain ⟨e4, sc⟩ := pole_end st e4
      have sc : Scroll.screen s = Scroll.screen a := sc.trans (screen_congr fun i hi => o i (by revert i; decide) (by revert i; decide))
      exact ⟨e4.elim (.inr ∘ .inr ∘ .inr) (.inr ∘ .inl), z7, zB, trivial, (fun e8 => by rcases e4 with e4 | e4 <;> rw [e4] at e8 <;> cases e8), by rw [sc]; exact T'.low, by rw [sc]; exact T'.high⟩

end Smb.Level.Surface.Halt
