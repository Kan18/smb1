import Smb.Level.Play.Normal
import Smb.Level.Play.Progress
import Smb.Level.Envelope
import Smb.Level.Play.Handler

/-!
# Mario's way in consecutive whole frames

`Steer` is what a frame in normal control needs of Mario's own cells and leaves in place: the screen's edges belong
together, he is on it, his speeds are in range, his size is not changing. With it goes the envelope `Stride.Env` of his position and speed, and
the bound `Behind` of the level loader. `walk_frame` carries all three over one frame of the real game: his routine, the
collision with the level, everything that the enemies and blocks do to him, and the level loader.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (readX)

structure Steer (r : Ram) : Prop where
  size : r 0x70B = 0
  edge : edge (hc r) = true
  shown : shown (hc r) = true
  speed : speedOk (r 0x57) = true
  falls : Falls r

/-- Mario's cells. -/
def marioCells : List UInt16 := body ++ habit ++ [0x71A, 0x71C]

/-- He is left alone, but for a full stop, and for his vertical speed, which may be set to a few values. -/
structure Coast (r r' : Ram) : Prop where
  own : ∀ a ∈ marioCells, r' a = r a
  speed : r' 0x57 = r 0x57 ∨ r' 0x57 = 0
  air : Loose colliding.loose r r'

theorem Coast.refl (r : Ram) : Coast r r := ⟨fun _ _ => rfl, .inl rfl, Loose.refl _ _⟩

theorem Coast.trans {a b c : Ram} (h : Coast a b) (h' : Coast b c) : Coast a c :=
  ⟨fun i hi => (h'.own i hi).trans (h.own i hi), by
    rcases h'.speed with e | e
    · rw [e]; exact h.speed
    · exact .inr e, h.air.trans h'.air⟩

theorem Coast.of_colliding {r r' : Ram} (h : colliding.Still r r') : Coast r r' ∧ r' 0x57 = r 0x57 :=
  ⟨⟨fun i hi => h.1 i (by revert i; decide), .inl (h.1 _ (by decide)), h.2⟩, h.1 _ (by decide)⟩

theorem Coast.of_after {r r' : Ram} (h : afterMove.Still r r') : Coast r r' :=
  ⟨fun i hi => h.1 i (by revert i; decide), (h.2 (0x57, .set [0]) List.mem_cons_self).imp id fun k => by simpa [VS.mem] using k,
    fun c hc => h.2 c (List.mem_cons_of_mem _ hc)⟩

theorem falls_loose {r r' : Ram} (f : Falls r) (h : Loose colliding.loose r r') (g : r' 0x70A = r 0x70A) : Falls r' := by
  have l9 := h (0x9F, .set [0, 1, 0xFC, 0xFE]) (by simp [colliding])
  have l4 := h (0x433, .set [0]) (by simp [colliding])
  have l1 := h (0x1D, .set [0, 1, 2]) (by simp [colliding])
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at l9 l4 l1
  have sp := f.speed
  refine ⟨?_, ?_⟩
  · rw [g]
    generalize r 0x9F = v at *
    generalize r 0x433 = w at *
    generalize r 0x70A = d at *
    generalize r' 0x9F = v' at *
    generalize r' 0x433 = w' at *
    simp only [vOk] at *
    bv_decide
  · rcases l1 with e | e
    · rw [e]; exact f.state
    · exact e

theorem q32_fields {a b : HC} (h1 : a.pg = b.pg) (h2 : a.px = b.px) (h3 : a.sub = b.sub) (h4 : a.lp = b.lp) (h5 : a.lx = b.lx) : q32 a = q32 b := by
  cases a; cases b; simp only at *; subst h1 h2 h3 h4 h5; rfl

theorem shown_fields {a b : HC} (h1 : a.pg = b.pg) (h2 : a.px = b.px) (h4 : a.lp = b.lp) (h5 : a.lx = b.lx) : shown a = shown b := by
  cases a; cases b; simp only at *; subst h1 h2 h4 h5; rfl

/-- The cells of the screen and of his position, and so `pace` and `edge`, are kept. -/
theorem Coast.screen {r r' : Ram} (h : Coast r r') :
    q32 (hc r') = q32 (hc r) ∧ Stride.edge (hc r') = Stride.edge (hc r) ∧ Stride.shown (hc r') = Stride.shown (hc r) := by
  have e {i} (hi : i ∈ marioCells) := h.own i hi
  refine ⟨?_, ?_, ?_⟩
  · exact q32_fields (e (i := 0x6D) (by decide)) (e (i := 0x86) (by decide)) (e (i := 0x400) (by decide)) (e (i := 0x71A) (by decide))
      (e (i := 0x71C) (by decide))
  · simp only [Stride.edge, HC.R, HC.L, Smb.Bound.SpeedLink.hc, e (i := 0x71A) (by decide), e (i := 0x71C) (by decide), e (i := 0x71B) (by decide),
      e (i := 0x71D) (by decide), e (i := 0x3A1) (by decide)]
  · exact shown_fields (e (i := 0x6D) (by decide)) (e (i := 0x86) (by decide)) (e (i := 0x71A) (by decide)) (e (i := 0x71C) (by decide))

theorem Coast.speeds {r r' : Ram} (h : Coast r r') : readX r' = { readX r with v := r' 0x57 } := by
  have e {i} (hi : i ∈ marioCells) := h.own i hi
  simp only [Smb.Bound.Opening33.readX, e (i := 0x705) (by decide), e (i := 0x33) (by decide), e (i := 0x45) (by decide),
    e (i := 0x700) (by decide), e (i := 0x703) (by decide)]

theorem Coast.steer {r r' : Ram} (h : Coast r r') (s : Steer r) : Steer r' := by
  refine ⟨(h.own _ (by decide)).trans s.size, h.screen.2.1.trans s.edge, h.screen.2.2.trans s.shown, ?_, falls_loose s.falls h.air (h.own _ (by decide))⟩
  rcases h.speed with e | e <;> rw [e]
  · exact s.speed
  · decide

/-- Where he is and how fast, after `i` frames. -/
def Way (base offset i m : Nat) (r : Ram) : Prop := Stride.Env base offset i m (pace r) (readX r)

theorem Coast.way {r r' : Ram} {base offset i m : Nat} (h : Coast r r') (w : Way base offset i m r) : Way base offset i m r' := by
  unfold Way pace
  rw [h.screen.1, h.speeds]
  exact w.stop _ h.speed

theorem steady {r : Ram} (d : Dry r) (s : Steer r) : Steady r := ⟨s.falls.state, walks d s.falls s.size⟩

/-- **His routine, and a push out of a wall**, if there is one. `b` is the state behind the routine, `d` the one behind the
push. -/
theorem moved {a b c d : Ram} {base offset i m : Nat} (h8 : a 0x0E = 8) (s : Steer a) (w : Way base offset i m a) (world : (hc a).L < 0xFF00)
    (st : Stepped a b) (bc : colliding.Still b c) (cd : c = d ∨ Push.Pushed c d) :
    Steer d ∧ ∃ l, (12 ≤ i → l = m) ∧ Way base offset (i + 1) l d := by
  have ag := st.agree (steady st.dry s)
  have g {i : UInt16} (hi : Mcell i = true) : b i = moveRam a i := ag i hi
  -- the state behind the routine
  have hb : hc b = hc (moveRam a) := by
    simp only [hc, g (i := 0x6D) (by decide), g (i := 0x86) (by decide), g (i := 0x400) (by decide), g (i := 0x71A) (by decide),
      g (i := 0x71C) (by decide), g (i := 0x71B) (by decide), g (i := 0x71D) (by decide), g (i := 0x3A1) (by decide), g (i := 0x57) (by decide),
      g (i := 0x6FF) (by decide), g (i := 0x755) (by decide), g (i := 0x785) (by decide), g (i := 0x09) (by decide)]
  have xb : readX b = readX (moveRam a) := by
    simp only [readX, g (i := 0x57) (by decide), g (i := 0x705) (by decide), g (i := 0x33) (by decide), g (i := 0x45) (by decide),
      g (i := 0x700) (by decide), g (i := 0x703) (by decide)]
  have fb : Falls b := (move_falls st.dry s.falls h8).congr fun i hi => by
    rw [← moveRam_eq]
    exact g (by revert i; decide)
  obtain ⟨lock, lr, hm⟩ := hc_move (r := a) st.dry.spring
  have hb := hb.trans hm
  have ok := speed_ok s.speed
  -- what the collision leaves
  have bc' := Coast.of_colliding bc
  have cd' : (∀ i, i ∉ Push.pushed → d i = c i) ∧ ((hc d).P = (hc c).P ∨ (hc d).P = (hc c).P - 1 ∨ (hc d).P = (hc c).P + 1 ∧ ((hc c).spd - 1) &&& 0x80 ≠ 0) ∧
      (d 0x57 = c 0x57 ∨ d 0x57 = 0) := by
    rcases cd with rfl | p
    · exact ⟨fun _ _ => rfl, .inl rfl, .inl rfl⟩
    · exact ⟨p.1, push_ways p⟩
  obtain ⟨same, ways, spd⟩ := cd'
  have eP : (hc c).P = (hc b).P := by
    simp only [hc, HC.P, bc'.1.own 0x6D (by decide), bc'.1.own 0x86 (by decide)]
  have eS : (hc c).spd = (hc b).spd := bc'.2
  rw [eP, eS] at ways
  have keep {i : UInt16} (hi : i ∈ marioCells) (h1 : i ≠ 0x6D) (h2 : i ≠ 0x86) : d i = b i :=
    (same i (by revert i; decide)).trans (bc'.1.own i hi)
  obtain ⟨n1, n2, n3⟩ := nudged (r := b) (r' := d) rfl fun i hi h1 h2 => keep (by revert i; decide) h1 h2
  have str := stride_c (hc a) (speed a) lock lr (hc d).P ok s.edge world
  simp only at str
  rw [← hb] at str
  obtain ⟨s1, s2, _, s4, s5⟩ := str
  have q := s4 ways
  have sh := shown_c (hc a) (speed a) lock lr (hc d).P ok s.edge s.shown world
  simp only at sh
  rw [← hb] at sh
  have b57 : b 0x57 = speed a ∨ b 0x57 = 0 := s1
  have d57 : d 0x57 = speed a ∨ d 0x57 = 0 := by
    rcases spd with e | e
    · rw [e, bc'.2]; exact b57
    · exact .inr e
  refine ⟨⟨?_, n2.trans s2, n3.trans (sh (ways.imp id fun h => h.imp id (·.1))), ?_, ?_⟩, ?_⟩
  · rw [keep (by decide) (by decide) (by decide), st.same _ (by decide) (by decide)]; exact s.size
  · rcases d57 with e | e <;> rw [e]
    · exact ok
    · decide
  · refine falls_loose fb (fun e he => ?_) (keep (by decide) (by decide) (by decide))
    have : d e.1 = c e.1 := same _ (by revert e; decide)
    rw [this]; exact bc'.1.air e he
  -- the envelope
  have step := Smb.Bound.Opening33.read_raw (Smb.Bound.Opening33.source a)
  rw [Stride.source_x] at step
  have xd : readX d = Smb.Bound.Opening33.stopped (readX (Smb.Bound.Opening33.raw (Smb.Bound.Opening33.source a))) (d 0x57) := by
    have e1 : readX d = { readX b with v := d 0x57 } := by
      simp only [readX, keep (i := 0x705) (by decide) (by decide) (by decide), keep (i := 0x33) (by decide) (by decide) (by decide),
        keep (i := 0x45) (by decide) (by decide) (by decide), keep (i := 0x700) (by decide) (by decide) (by decide),
        keep (i := 0x703) (by decide) (by decide) (by decide)]
    rw [e1, xb, x_move]; rfl
  unfold Way
  rw [xd]
  refine w.move s.speed step ok d57 ?_
  unfold pace
  rw [n1]
  have q := UInt32.le_iff_toNat_le.1 q
  have s5 := UInt32.le_iff_toNat_le.1 s5
  show _ ≤ _ + if 0 < Smb.Bound.Opening33.forward (speed a) then (Smb.Bound.Opening33.forward (speed a)).toNat * 16 else 256
  unfold allow at q
  have f40 : (Smb.Bound.Opening33.forward (speed a)).toNat ≤ 40 := (rate (readX (Smb.Bound.Opening33.raw (Smb.Bound.Opening33.source a))) ok).1
  split at q <;> rename_i f
  · rw [ite_eq_left f]
    rw [UInt32.toNat_add, UInt32.toNat_mul] at q
    simp at q s5
    omega
  · rw [ite_eq_right f]
    rw [UInt32.toNat_add] at q
    simp at q s5
    omega

/-! ## The trail of a whole frame -/

/-- What the level loader is checked to leave alone. -/
def loadMore : List UInt16 := body ++ habit ++ [0x57, 0x9F, 0x433, 0x1D, 0x0E]

/-- What the four cuts of such a frame do. -/
def walkEffs (fin : UInt8) (col : Nat) : List ((Ram → Ram → Prop) × Follow) :=
  [(Stepped, colliding), (Push.Pushed, colliding), (fun r r' => r' = r, afterMove),
    (fun r r' => Loaded fin col r r' ∧ ∀ a ∈ loadMore, r' a = r a, afterMove)]

/-- A mode behind his routine. -/
def Behind.Mode (m : Follow) : Prop := m = colliding ∨ m = afterMove

theorem mode_coast {m : Follow} (hm : Behind.Mode m) {r r' : Ram} (h : m.Still r r') : Coast r r' ∧ ∀ i ∈ loading.held, r' i = r i := by
  rcases hm with rfl | rfl
  · exact ⟨(Coast.of_colliding h).1, fun i hi => h.1 i (by revert i; decide)⟩
  · exact ⟨Coast.of_after h, fun i hi => h.1 i (by revert i; decide)⟩

theorem Coast.of_same {r r' : Ram} (h : ∀ a ∈ loadMore ++ [0x71A, 0x71C], r' a = r a) : Coast r r' := by
  refine ⟨fun i hi => h i (by revert i; decide), .inl (h _ (by decide)), fun c hc => .inl (h _ ?_)⟩
  have : ∀ c ∈ colliding.loose.map (·.1), c ∈ loadMore ++ [0x71A, 0x71C] := by decide
  exact this _ (List.mem_map.2 ⟨c, hc, rfl⟩)

section
variable {fin : UInt8} {col : Nat}

/-- Behind the collision nothing moves him any more, and the level loader works if it is due. -/
theorem tail_load {m : Follow} (hm : Behind.Mode m) {r r' : Ram} (t : Trail m ((walkEffs fin col).drop 3) r r') :
    Coast r r' ∧ ∀ b, b < 16 * col → Behind fin b r → Behind fin b r' := by
  have ns : m.solo = false := by rcases hm with rfl | rfl <;> rfl
  rcases t with t | ⟨x, y, h1, ⟨h2, k⟩, h3⟩
  · rw [ns] at t
    have := mode_coast hm t
    exact ⟨this.1, fun _ _ p => p.congr this.2⟩
  · have c1 := mode_coast hm h1
    have c3 := mode_coast (.inr rfl) h3
    refine ⟨c1.1.trans (Coast.trans (Coast.of_same fun a ha => ?_) c3.1), fun b hb p => ((p.congr c1.2).loaded hb h2).congr c3.2⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact k a ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases h2 with h | ⟨e1, e2, _⟩
      · rcases ha with rfl | rfl <;> exact h _ (by decide)
      · rcases ha with rfl | rfl
        · exact e1
        · exact e2

theorem tail_mark {m : Follow} (hm : Behind.Mode m) {r r' : Ram} (t : Trail m ((walkEffs fin col).drop 2) r r') :
    Coast r r' ∧ ∀ b, b < 16 * col → Behind fin b r → Behind fin b r' := by
  have ns : m.solo = false := by rcases hm with rfl | rfl <;> rfl
  rcases t with t | ⟨x, y, h1, h2, h3⟩
  · rw [ns] at t
    exact tail_load hm t
  · have c1 := mode_coast hm h1
    have h2 : y = x := h2
    subst h2
    have c3 := tail_load (.inr rfl) h3
    exact ⟨c1.1.trans c3.1, fun b hb p => c3.2 b hb (p.congr c1.2)⟩

/-- His routine moves the loader's count on by at most 3. -/
theorem Behind.stepped {b : Nat} {r r' : Ram} (p : Behind fin b r) (s : Steer r) (st : Stepped r r') : Behind fin (b + 3) r' := by
  obtain ⟨p1, p2⟩ := p
  have o {i : UInt16} (l : i < 0x800) (hi : inRanges moveRanges i = false) := st.same i l hi
  obtain ⟨u, hu, hd⟩ := count_move st.dry.spring s.speed s.edge
  have hd : r' 0x73D = r 0x73D + u := (st.agree (steady st.dry s) 0x73D (by decide)).trans hd
  refine ⟨by rw [o (by decide) (by decide)]; exact p1, ?_⟩
  unfold ahead rest column at p2 ⊢
  rw [o (i := 0x71F) (by decide) (by decide), o (i := 0x725) (by decide) (by decide), o (i := 0x726) (by decide) (by decide), hd, UInt8.toNat_add]
  have hu : u.toNat ≤ 3 := UInt8.le_iff_toNat_le.1 hu
  have := Nat.mod_le ((r 0x73D).toNat + u.toNat) (2 ^ 8)
  omega

theorem Behind.pushed {b : Nat} {r r' : Ram} (p : Behind fin b r) (h : Push.Pushed r r') : Behind fin b r' :=
  p.congr fun i hi => h.1 i (by revert i; decide)

/-- **One whole frame in normal control**, with everything the game does in it: Mario stays steerable, his position and
speed stay in the envelope, and the level loader gets at most 3 pixels on. -/
theorem walk_frame {base offset i m b : Nat} {r r' : Ram} (h8 : r 0x0E = 8) (s : Steer r) (w : Way base offset i m r)
    (world : (hc r).L < 0xFF00) (p : Behind fin b r) (hb : b + 3 < 16 * col) (t : Trail beforeMove (walkEffs fin col) r r') :
    Steer r' ∧ (∃ l, (12 ≤ i → l = m) ∧ Way base offset (i + 1) l r') ∧ Behind fin (b + 3) r' := by
  have before {x : Ram} (h : beforeMove.Still r x) : Coast r x ∧ x 0x57 = r 0x57 ∧ x 0x0E = r 0x0E ∧ ∀ i ∈ loading.held, x i = r i :=
    ⟨⟨fun i hi => h.1 i (by revert i; decide), .inl (h.1 _ (by decide)), fun c hc => .inl (h.1 _ (by
      have : ∀ c ∈ colliding.loose.map (·.1), c ∈ beforeMove.held := by decide
      exact this _ (List.mem_map.2 ⟨c, hc, rfl⟩)))⟩, h.1 _ (by decide), h.1 _ (by decide), fun i hi => h.1 i (by revert i; decide)⟩
  rcases t with t | ⟨a, b1, h1, h2, h3⟩
  · -- his routine did not run
    obtain ⟨c, e57, _, l⟩ := before (x := r') t
    refine ⟨c.steer s, ⟨m, fun _ => rfl, ?_⟩, (p.congr l).mono (by omega)⟩
    unfold Way pace
    rw [c.screen.1, c.speeds]
    exact w.halt (Nat.le_add_right _ _) _ (.inl e57)
  · obtain ⟨c, _, e8, l⟩ := before h1
    have sa := c.steer s
    have wa : (hc a).L < 0xFF00 := by
      have : (hc a).L = (hc r).L := by simp only [hc, HC.L, c.own 0x71A (by decide), c.own 0x71C (by decide)]
      rw [this]; exact world
    have pb := (p.congr l).stepped sa h2
    have fin_ {d : Ram} (z : Coast d r' ∧ ∀ b, b < 16 * col → Behind fin b d → Behind fin b r')
        (g : Steer d ∧ ∃ l, (12 ≤ i → l = m) ∧ Way base offset (i + 1) l d) (q : Behind fin (b + 3) d) :
        Steer r' ∧ (∃ l, (12 ≤ i → l = m) ∧ Way base offset (i + 1) l r') ∧ Behind fin (b + 3) r' := by
      obtain ⟨g1, n, g2, g3⟩ := g
      exact ⟨z.1.steer g1, ⟨n, g2, z.1.way g3⟩, z.2 _ hb q⟩
    rcases h3 with t | ⟨x, y, k1, k2, k3⟩
    · exact fin_ (tail_mark (.inl rfl) t) (moved (e8.trans h8) sa (c.way w) wa h2 (Follow.Still.refl _ _) (.inl rfl)) pb
    · exact fin_ (tail_mark (.inl rfl) k3) (moved (e8.trans h8) sa (c.way w) wa h2 k1 (.inr k2))
        ((pb.congr (mode_coast (.inl rfl) k1).2).pushed k2)

#print axioms walk_frame
end

/-! ## Many frames -/

/-- The way made in `i` frames is at most 2.5 pixels a frame. -/
theorem gain_le (i m : Nat) (h : m ≤ min i 12) : Smb.Bound.Opening33.gain i m ≤ 640 * i := by
  have d (m k : Nat) : Smb.Bound.Opening33.dist m k ≤ 640 := by unfold Smb.Bound.Opening33.dist; omega
  have f : ∀ m, Smb.Bound.Opening33.front m ≤ 640 * m := by
    intro m
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih => have := d (m + 1) 0; unfold Smb.Bound.Opening33.front; omega
  have b : ∀ k, Smb.Bound.Opening33.back m k ≤ 640 * k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => have := d m (k + 1); unfold Smb.Bound.Opening33.back; omega
  unfold Smb.Bound.Opening33.gain
  have := f m
  have := b (i - 12)
  omega

theorem Way.world {base offset i m : Nat} {r : Ram} (w : Way base offset i m r) (h : base + 640 * i < 256 * 0xFF00) : (hc r).L < 0xFF00 := by
  have p := w.position
  have g := gain_le i m w.count
  have l := left_le (hc r)
  unfold pace at p
  rw [UInt16.lt_iff_toNat_lt]
  simp only [UInt16.reduceToNat]
  omega

/-- The cuts of a frame in normal control, with their proofs. -/
def walkJoints (A : Area) {hints : String} (hm : A.moveOk hints = true) (hl : A.limitsOk = true) (hp : A.pushOk = true) {lim : UInt8}
    (hf : A.loadFits lim = true) (E : A.Loads) (hk : A.loadKeeps loadMore = true) : List (Joint A × Follow) :=
  [(moveJoint A hl hm, colliding), (pushJoint A hl hp, colliding), (markJoint A hl, afterMove), (loadJointKeep A hl hf E loadMore hk, afterMove)]

section
variable {A : Area} {hints : String} {hm : A.moveOk hints = true} {hl : A.limitsOk = true} {hp : A.pushOk = true} {lim : UInt8}
  {hf : A.loadFits lim = true} {E : A.Loads} {hk : A.loadKeeps loadMore = true}

theorem walk_needs {fin : UInt8} {b : Nat} {r : Ram} (s : Steer r) (p : Behind fin b r) (hb : b + 3 < 256 * (lim.toNat + 1)) :
    Needs beforeMove (walkJoints A hm hl hp hf E hk) r := by
  have load {m : Follow} (hm' : Behind.Mode m) {x : Ram} (p : Behind fin (b + 3) x) : Needs m ((walkJoints A hm hl hp hf E hk).drop 3) x :=
    ⟨fun _ => trivial, fun a ha => ⟨UInt8.le_iff_toNat_le.2 ((p.congr (mode_coast hm' ha).2).page hb), fun _ _ => trivial⟩⟩
  have mark {m : Follow} (hm' : Behind.Mode m) {x : Ram} (p : Behind fin (b + 3) x) : Needs m ((walkJoints A hm hl hp hf E hk).drop 2) x :=
    ⟨fun _ => load hm' p, fun a ha => ⟨trivial, fun y e => by
      have e : y = a := e
      subst e
      exact load (.inr rfl) (p.congr (mode_coast hm' ha).2)⟩⟩
  refine ⟨fun (h : true = false) => Bool.noConfusion h, fun a ha => ⟨trivial, fun x st => ?_⟩⟩
  have sa : Steer a := Coast.steer (r := r) ⟨fun i hi => ha.1 i (by revert i; decide), .inl (ha.1 _ (by decide)), fun c hc => .inl (ha.1 _ (by
      have : ∀ c ∈ colliding.loose.map (·.1), c ∈ beforeMove.held := by decide
      exact this _ (List.mem_map.2 ⟨c, hc, rfl⟩)))⟩ s
  have px := (p.congr fun i hi => ha.1 i (by revert i; decide)).stepped sa st
  exact ⟨fun _ => mark (.inl rfl) px, fun y hy => ⟨trivial, fun z hz => mark (.inl rfl) ((px.congr (mode_coast (.inl rfl) hy).2).pushed hz)⟩⟩

/-- A state in which Mario is in normal control, `i` frames into the envelope. `age` is the envelope's clock at the leg's
start: 0 from rest. -/
structure Walking (A : Area) (base offset age b i : Nat) (c : Plan.Core) : Prop where
  entry : Entry A.Between c
  engine : c.p.ram 0x0E = 8
  steer : Steer c.p.ram
  way : ∃ m, Way base offset (age + i) m c.p.ram
  load : Behind A.listEnd (b + 3 * i) c.p.ram

/-- He leaves normal control: a pipe, an injury, a change of size, a fall out of the screen. Until then, and at this moment
too, the envelope holds. -/
structure Interrupted (A : Area) (base offset age b i : Nat) (c : Plan.Core) : Prop where
  entry : Entry A.Between c
  engine : c.p.ram 0x0E ≠ 8
  steer : Steer c.p.ram
  way : ∃ m, Way base offset (age + i) m c.p.ram
  load : Behind A.listEnd (b + 3 * i) c.p.ram

/-- **Mario's way in an area, frame by frame.** Every handler run is fault-free and the level is not left, and as long as he
is in normal control his position is inside the envelope, whatever is pressed and whatever he touches. -/
theorem walk_leg {fh : String} (hs : A.startOk (watched normalStart beforeMove) = true)
    (hfr : A.frameOk fh normalStart beforeMove (cutsOf (walkJoints A hm hl hp hf E hk)) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (none : A.leaves = [])
    {T base offset age b : Nat} (h1 : b + 3 * T < 256 * (lim.toNat + 1)) (h2 : b + 3 * T < 16 * A.lastCol)
    (h3 : base + 640 * (age + T) < 256 * 0xFF00) :
    Leg A.spec T (fun q c => Walking A base offset age b q c) fun q c => Interrupted A base offset age b q c ∨ Entry A.Off c := by
  refine Area.leg_to (js := walkJoints A hm hl hp hf E hk) hs hfr ext
    (fun q c => Walking A base offset age b q c) (fun q c => Interrupted A base offset age b q c) (fun _ _ h => h.entry) (fun _ c _ _ => Area.no_exit none c)
    (fun q c _ h d hd => ?_) (fun q c hq h => walk_needs h.steer h.load (by omega)) fun q c c' hq h _ e t => ?_
  · simp only [normalStart, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h.engine]
    · simp [VS.mem, h.steer.size]
  · obtain ⟨m, w⟩ := h.way
    obtain ⟨s, ⟨l, hl', w'⟩, p⟩ := walk_frame (col := A.lastCol) h.engine h.steer w (w.world (by omega)) h.load (by omega) t
    have p : Behind A.listEnd (b + 3 * (q + 1)) c'.p.ram := p.mono (by omega)
    by_cases h8 : c'.p.ram 0x0E = 8
    · exact .inl ⟨e, h8, s, ⟨l, w'⟩, p⟩
    · exact .inr ⟨e, h8, s, ⟨l, w'⟩, p⟩

#print axioms walk_leg
end

end Smb.Level.Play
