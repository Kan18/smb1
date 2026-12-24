import Smb.Level.Play.Dead
import Smb.Level.Play.Lead
import Smb.Level.Play.Switch

/-!
# Normal control with the screen past a point

The screen never goes left in normal control (`Lead.walk`), so once it is `s0` pixels in it stays so. `floor_leg` is
`walk_leg` with that floor in its classes and with dead cuts: instructions that no frame may get to while Mario is on
the screen and in the envelope with the screen that far in. `moved_mid` is what a dead cut behind his routine can use.
Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Sim Smb.Abs Smb.Sum Stride
open Smb.Bound.SpeedLink (hc speedOk)

/-- Behind his routine and before any push, in the state a dead cut sees: he is steerable and in the envelope one frame
on, and the screen has not gone left. -/
theorem moved_mid {c a x y : Ram} {base offset i m : Nat} (h8 : c 0x0E = 8) (s : Steer c) (w : Way base offset i m c)
    (world : (hc c).L < 0xFF00) (ha : beforeMove.Still c a) (st : Stepped a x) (hy : colliding.Still x y) :
    Steer y ∧ (∃ l, Way base offset (i + 1) l y) ∧ Scroll.screen c ≤ Scroll.screen y := by
  have co : Coast c a := ⟨fun i hi => ha.1 i (by revert i; decide), .inl (ha.1 _ (by decide)), fun e he => .inl (ha.1 _ (by
      have : ∀ e ∈ colliding.loose.map (·.1), e ∈ beforeMove.held := by decide
      exact this _ (List.mem_map.2 ⟨e, he, rfl⟩)))⟩
  have la := held_of_mode (.inl rfl) ha
  have sa := co.steer s
  have wa : (hc a).L < 0xFF00 := by
    have : (hc a).L = (hc c).L := by simp only [hc, Smb.Bound.SpeedLink.HC.L, co.own 0x71A (by decide), co.own 0x71C (by decide)]
    rw [this]; exact world
  have h8a : a 0x0E = 8 := (ha.1 _ (by decide)).trans h8
  obtain ⟨sy, l, _, wy⟩ := moved h8a sa (co.way w) wa st hy (.inl rfl)
  refine ⟨sy, ⟨l, wy⟩, ?_⟩
  have room : Scroll.screen a + 3 < 65536 := screen_room wa
  rw [← screen_congr la, screen_congr (held_of_mode (.inr (.inl rfl)) hy)]
  exact screen_stepped sa st room

section
variable {A : Area} {hints : String} {hm : A.moveOk hints = true} {hl : A.limitsOk = true} {hp : A.pushOk = true} {lim : UInt8}
  {hf : A.loadFits lim = true} {E : A.Loads} {hk : A.loadKeeps loadMore = true}

/-- **Mario's way in an area with the screen at least `s0` in**, frame by frame, with dead cuts that such a state rules
out. -/
theorem floor_leg {fh : String} (ds : List Dead) (hs : A.startOk (watched normalStart beforeMove) = true)
    (hfr : A.frameOk fh normalStart beforeMove (cutsOf (walkJointsDead A hm hl hp hf E hk ds)) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (none : A.leaves = [])
    {T base offset age b s0 : Nat} (h1 : b + 3 * T < 256 * (lim.toNat + 1)) (h2 : b + 3 * T < 16 * A.lastCol)
    (h3 : base + 640 * (age + T) < 256 * 0xFF00)
    (dead : ∀ i y l, i < age + T → Steer y → Way base offset (i + 1) l y → s0 ≤ Scroll.screen y → A.Mem y →
      ∀ d ∈ ds, ¬ d.Holds y) :
    Leg A.spec T (fun q c => Walking A base offset age b q c ∧ s0 ≤ Scroll.screen c.p.ram)
      fun q c => (Interrupted A base offset age b q c ∧ s0 ≤ Scroll.screen c.p.ram) ∨ Entry A.Off c := by
  refine Area.walkDeadLeg ds hs hfr ext none _ (fun q c => Interrupted A base offset age b q c ∧ s0 ≤ Scroll.screen c.p.ram)
    (fun _ _ h => h.1.entry) (fun _ _ h => h.1.engine) (fun _ _ h => h.1.steer)
    (fun q c hq h => ⟨b + 3 * q, h.1.load, by omega⟩) (fun q c hq h a x y ha st hy hmem => ?_) fun q c c' hq h _ e t => ?_
  · obtain ⟨m, w⟩ := h.1.way
    obtain ⟨sy, ⟨l, wy⟩, sc⟩ := moved_mid h.1.engine h.1.steer w (w.world (by omega)) ha st hy
    exact dead (age + q) y l (by omega) sy wy (Nat.le_trans h.2 sc) hmem
  · obtain ⟨m, w⟩ := h.1.way
    have world := w.world (by omega)
    obtain ⟨s, ⟨l, _, w'⟩, p⟩ := walk_frame (col := A.lastCol) h.1.engine h.1.steer w world h.1.load (by omega) t
    have sc := (Lead.walk (k := 0) h.1.steer world h.1.load (by omega) t).1
    have p : Behind A.listEnd (b + 3 * (q + 1)) c'.p.ram := p.mono (by omega)
    have fl := Nat.le_trans h.2 sc
    by_cases h8 : c'.p.ram 0x0E = 8
    · exact .inl ⟨⟨e, h8, s, ⟨l, w'⟩, p⟩, fl⟩
    · exact .inr ⟨⟨e, h8, s, ⟨l, w'⟩, p⟩, fl⟩

/-- In normal control with the loader at most `bmax` in and at most `k` ahead of the screen. -/
structure Toward (A : Area) (base offset age k bmax i : Nat) (c : Plan.Core) : Prop where
  entry : Entry A.Between c
  engine : c.p.ram 0x0E = 8
  steer : Steer c.p.ram
  way : ∃ m, Way base offset (age + i) m c.p.ram
  load : Behind A.listEnd bmax c.p.ram
  lead : Lead k c.p.ram

/-- He has left normal control, or the loader has got past `bmax`; at most 3 pixels past, and still within `k` of the
screen, so the screen is past `bmax - k` (`Past.screen`). -/
structure Past (A : Area) (base offset age k bmax i : Nat) (c : Plan.Core) : Prop where
  entry : Entry A.Between c
  steer : Steer c.p.ram
  way : ∃ m, Way base offset (age + i) m c.p.ram
  load : Behind A.listEnd (bmax + 3) c.p.ram
  lead : Lead k c.p.ram
  out : c.p.ram 0x0E ≠ 8 ∨ bmax < ahead c.p.ram

theorem Past.screen {base offset age k bmax i : Nat} {c : Plan.Core} (h : Past A base offset age k bmax i c)
    (h8 : c.p.ram 0x0E = 8) : bmax < Scroll.screen c.p.ram + k := by
  have l := h.lead
  unfold Lead at l
  rcases h.out with e | e
  · exact absurd h8 e
  · omega

/-- **Mario's way in an area while the loader is short of a point**: the leg lasts as long as the loader is at most
`bmax` in, which a class of states says, not a count of frames. -/
theorem lead_leg {fh : String} (ds : List Dead) (hs : A.startOk (watched normalStart beforeMove) = true)
    (hfr : A.frameOk fh normalStart beforeMove (cutsOf (walkJointsDead A hm hl hp hf E hk ds)) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (none : A.leaves = [])
    {T base offset age k bmax : Nat} (h1 : bmax + 3 < 256 * (lim.toNat + 1)) (h2 : bmax + 3 < 16 * A.lastCol)
    (h3 : base + 640 * (age + T) < 256 * 0xFF00)
    (dead : ∀ i y l, i < age + T → Steer y → Way base offset (i + 1) l y → A.Mem y → ∀ d ∈ ds, ¬ d.Holds y) :
    Leg A.spec T (fun q c => Toward A base offset age k bmax q c)
      fun q c => Past A base offset age k bmax q c ∨ Entry A.Off c := by
  refine Area.walkDeadLeg ds hs hfr ext none _ (fun q c => Past A base offset age k bmax q c)
    (fun _ _ h => h.entry) (fun _ _ h => h.engine) (fun _ _ h => h.steer)
    (fun q c hq h => ⟨bmax, h.load, h1⟩) (fun q c hq h a x y ha st hy hmem => ?_) fun q c c' hq h _ e t => ?_
  · obtain ⟨m, w⟩ := h.way
    obtain ⟨sy, ⟨l, wy⟩, _⟩ := moved_mid h.engine h.steer w (w.world (by omega)) ha st hy
    exact dead (age + q) y l (by omega) sy wy hmem
  · obtain ⟨m, w⟩ := h.way
    have world := w.world (by omega)
    obtain ⟨s, ⟨l, _, w'⟩, p⟩ := walk_frame (col := A.lastCol) h.engine h.steer w world h.load h2 t
    have ld := (Lead.walk (k := k) h.steer world h.load h2 t).2 h.lead
    by_cases h8 : c'.p.ram 0x0E = 8
    · by_cases hb : ahead c'.p.ram ≤ bmax
      · exact .inl ⟨e, h8, s, ⟨l, w'⟩, ⟨p.1, hb⟩, ld⟩
      · exact .inr ⟨e, s, ⟨l, w'⟩, p, ld, .inr (by omega)⟩
    · exact .inr ⟨e, s, ⟨l, w'⟩, p, ld, .inl h8⟩

end

/-- The loader short of one list's end is short of another's, when the first area's condition rules that end out for
`$72C`. -/
theorem Behind.widen {A B : Area} {b : Nat} {r : Ram} (p : Behind A.listEnd b r) (m : A.Mem r)
    (h : (gAt A.G 0x72C).mem B.listEnd = false) : Behind B.listEnd b r := by
  refine ⟨fun e => ?_, p.2⟩
  have g := m.glob 0x72C
  rw [e, h] at g; cases g

/-- **From one area's leg to the next**: in normal control past `bmax`, play meets the second area's condition, the
loader is short of its list's end, and the screen is past `bmax - k`. The envelope's clock goes on. -/
theorem Past.switch {A B : Area} {base offset age k bmax b' q : Nat} {c : Plan.Core} (h : Past A base offset age k bmax q c)
    (h8 : c.p.ram 0x0E = 8) (hw : A.widensTo B = true) (hb : (gAt A.G 0x72C).mem B.listEnd = false)
    (hb' : bmax + 3 ≤ b' + 3 * q) :
    Walking B base offset age b' q c ∧ bmax < Scroll.screen c.p.ram + k :=
  ⟨⟨h.entry.widen hw, h8, h.steer, h.way, (h.load.widen h.entry.ram.mem hb).mono hb'⟩, h.screen h8⟩

/-- Where the two legs of `lead_floor` end: out of normal control in either area, or out of play. -/
def LeadFloorOut (A B : Area) (base offset age k bmax : Nat) : Cls := fun q c =>
  (Past A base offset age k bmax q c ∧ c.p.ram 0x0E ≠ 8) ∨ Entry A.Off c ∨
    (Interrupted B base offset age (bmax + 3) q c ∧ bmax + 1 ≤ Scroll.screen c.p.ram + k) ∨ Entry B.Off c

/-- **Two areas one after the other**: `A` while the loader is short of `bmax`, then `B` with the screen past
`bmax - k`, where the dead cuts `ds` find nothing. -/
theorem lead_floor {A B : Area} {fa fb : String}
    {ha : A.moveOk fa = true} {la : A.limitsOk = true} {pa : A.pushOk = true} {lima : UInt8} {fia : A.loadFits lima = true}
    {Ea : A.Loads} {ka : A.loadKeeps loadMore = true}
    {hb : B.moveOk fb = true} {lb : B.limitsOk = true} {pb : B.pushOk = true} {limb : UInt8} {fib : B.loadFits limb = true}
    {Eb : B.Loads} {kb : B.loadKeeps loadMore = true} {fha fhb : String} (ds : List Dead)
    (sa : A.startOk (watched normalStart beforeMove) = true)
    (fra : A.frameOk fha normalStart beforeMove (cutsOf (walkJointsDead A ha la pa fia Ea ka [])) = true)
    (exa : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (na : A.leaves = [])
    (sb : B.startOk (watched normalStart beforeMove) = true)
    (frb : B.frameOk fhb normalStart beforeMove (cutsOf (walkJointsDead B hb lb pb fib Eb kb ds)) = true)
    (exb : ∀ i, i < B.ext.size → ProcSpec B.spec V B.rels B.G B.Base B.ext[i]!) (nb : B.leaves = [])
    (sp : A.spec = B.spec) (hw : A.widensTo B = true) (hfin : (gAt A.G 0x72C).mem B.listEnd = false)
    {T base offset age k bmax : Nat} (h1 : bmax + 3 < 256 * (lima.toNat + 1)) (h2 : bmax + 3 < 16 * A.lastCol)
    (h1' : bmax + 3 + 3 * T < 256 * (limb.toNat + 1)) (h2' : bmax + 3 + 3 * T < 16 * B.lastCol)
    (h3 : base + 640 * (age + T) < 256 * 0xFF00)
    (dead : ∀ i y l, i < age + T → Steer y → Way base offset (i + 1) l y → bmax + 1 ≤ Scroll.screen y + k →
      B.Mem y → ∀ d ∈ ds, ¬ d.Holds y) :
    Leg A.spec T (fun q c => Toward A base offset age k bmax q c) (LeadFloorOut A B base offset age k bmax) := by
  have l1 := lead_leg (fh := fha) (k := k) [] sa fra exa na (T := T) (base := base) (offset := offset) (age := age) h1 h2 h3
    (fun _ _ _ _ _ _ _ _ h => nomatch h)
  have l2 := floor_leg (fh := fhb) ds sb frb exb nb (T := T) (base := base) (offset := offset) (age := age) (b := bmax + 3)
    (s0 := bmax + 1 - k) h1' h2' h3 fun i y l hi s w f m => dead i y l hi s w (by omega) m
  rw [← sp] at l2
  refine Leg.comp (B := fun q c => Walking B base offset age (bmax + 3) q c ∧ bmax + 1 - k ≤ Scroll.screen c.p.ram)
    (l1.mono (fun _ _ h => h) fun q c _ h => ?_) (l2.mono (fun _ _ h => h) fun q c _ h => ?_)
  · rcases h with h | h
    · by_cases h8 : c.p.ram 0x0E = 8
      · obtain ⟨w, sc⟩ := h.switch (b' := bmax + 3) h8 hw hfin (by omega)
        exact .inl ⟨w, by omega⟩
      · exact .inr (.inl ⟨h, h8⟩)
    · exact .inr (.inr (.inl h))
  · rcases h with ⟨h, f⟩ | h
    · exact .inr (.inr (.inl ⟨h, by omega⟩))
    · exact .inr (.inr (.inr h))

end Smb.Level.Play
