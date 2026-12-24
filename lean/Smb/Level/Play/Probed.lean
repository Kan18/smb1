import Smb.Level.Play.Floor
import Smb.Level.Probe

/-!
# The right foot's probe as a cut, and legs with cuts of one's own

`probeJoint` is the cut `$DD07` to `$DD0A` (`Smb.Level.Probe`). The check alone takes the tile under the right foot to be
any tile of the block buffer. Here it needs that the tile is not `$11`, the right half of an enterable pipe's top, and the
box behind it has A in the buffer's other tiles, so the pipe routine is never entered. The need is about the RAM at the
very read that the routine uses.

`Area.legIn` is the leg of an area in normal control with any such cuts behind his routine and any condition for the
loader. `stage_leg` and `screen_leg` are its two uses: while the loader is short of a point, and with the screen past one.
Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)

/-! ## The cut -/

/-- The tiles the condition allows in the block buffer, but for `$11`. -/
def footTiles (g : Global) : List UInt8 :=
  ((List.range 256).map Nat.toUInt8).filter fun v => v != 0x11 && (List.range 0x1A0).any fun i => (gAt g (0x500 + i.toUInt16)).mem v

/-- What is known of the cells the probe writes. -/
def footCells (g : Global) : Cells :=
  [(2, .set ((List.range 13).map fun i => (16 * i).toUInt8)), (3, .set (footTiles g)), (4, .set ((List.range 16).map Nat.toUInt8)),
    (6, .set ((List.range 16).map Nat.toUInt8 ++ (List.range 16).map fun i => (0xD0 + i).toUInt8)), (7, .set [5])]

def probeCut (g : Global) : Cut where
  pc := 0xDD07
  root := 0xF5
  pre b := b.s == 0xF4 && b.p.sub (.set flags) && b.y.sub (.set [1, 8, 15]) &&
    (known g b 0xCE).sub (.set ((List.range 0xD0).map Nat.toUInt8))
  after b := [{ b with
    pc := 0xDD0A, a := .set (footTiles g), x := .set [0], y := .set [2, 9, 16], p := .set flags,
    cells := footCells g ++ b.cells.filter fun c => !Probe.used.contains c.1 }]

theorem foot_tile {A : Area} {r : Ram} (m : A.Mem r) (on : r 0xCE < 0xD0) (h : r (Probe.spot r) ≠ 0x11) :
    (VS.set (footTiles A.G)).mem (r (Probe.spot r)) = true := by
  obtain ⟨lo, hi⟩ := Smb.Bound.Sweep.Pixel.resident (r 0x6D) (r 0x86) 12 (r 0xCE) on
  change 0x500 ≤ Probe.spot r at lo
  change Probe.spot r ≤ 0x69F at hi
  have g := m.glob (Probe.spot r)
  generalize Probe.spot r = i at lo hi g h ⊢
  have lt : i - 0x500 < 0x1A0 := by bv_decide
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, footTiles, List.mem_filter, List.mem_map, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true]
  refine ⟨⟨_, (r i).toNat_lt, UInt8.ofNat_toNat⟩, h, (i - 0x500).toNat, UInt16.lt_iff_toNat_lt.1 lt, ?_⟩
  rw [show (i - 0x500).toNat.toUInt16 = i - 0x500 from UInt16.ofNat_toNat, show 0x500 + (i - 0x500) = i by bv_decide]
  exact g

theorem row_mem {y : UInt8} (h : y < 0xD0) : (VS.set ((List.range 13).map fun i => (16 * i).toUInt8)).mem (Probe.row y) = true := by
  have k : (List.range 0xD0).all (fun n => (VS.set ((List.range 13).map fun i => (16 * i).toUInt8)).mem (Probe.row n.toUInt8)) = true := by decide
  have := List.all_eq_true.1 k y.toNat (List.mem_range.2 (UInt8.lt_iff_toNat_lt.1 h))
  rwa [show y.toNat.toUInt8 = y from UInt8.ofNat_toNat] at this

theorem lo_mem {c : UInt8} (h : c ≤ 31) :
    (VS.set ((List.range 16).map Nat.toUInt8 ++ (List.range 16).map fun i => (0xD0 + i).toUInt8)).mem (Probe.lo c) = true := by
  have k : (List.range 32).all (fun n => (VS.set ((List.range 16).map Nat.toUInt8 ++ (List.range 16).map fun i => (0xD0 + i).toUInt8)).mem
      (Probe.lo n.toUInt8)) = true := by decide
  have := List.all_eq_true.1 k c.toNat (List.mem_range.2 (Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.1 h)))
  rwa [show c.toNat.toUInt8 = c from UInt8.ofNat_toNat] at this

theorem nib_mem {v : UInt8} (h : v ≤ 15) : (VS.set ((List.range 16).map Nat.toUInt8)).mem v = true := by
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨v.toNat, Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.1 h), UInt8.ofNat_toNat⟩

/-- **The right foot's probe**, where the tile under the foot is not `$11`. -/
def probeJoint (A : Area) (hl : A.limitsOk = true) (hf : A.free Probe.used = true) : Joint A where
  cut := probeCut A.G
  eff := colliding.Still
  need r := A.Mem r → r 0xCE < 0xD0 → r (Probe.spot r) ≠ 0x11
  sound := by
    intro x c hpc hpre f hn
    have hh := f.hold
    simp only [probeCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨hs, hp⟩, hy⟩, hce⟩ := hpre
    have on : c.p.ram 0xCE < 0xD0 := by
      have := VS.sub_sound hce (known_mem hh 0xCE)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨n, hn, e⟩ := this
      rw [← e, UInt8.lt_iff_toNat_lt]
      show n % 256 < 208
      omega
    have ne := hn f.mem on
    have y3 : c.p.regs.y = 1 ∨ c.p.regs.y = 8 ∨ c.p.regs.y = 15 := by
      have := VS.sub_sound hy hh.y
      simpa [VS.mem] using this
    have still {m : Ram} (h : ∀ a, a ∉ Probe.used → m a = c.p.ram a) : A.Mem m :=
      f.mem.write hl hf (by decide) h
    refine (Probe.foot (S := A.spec) (V := V) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩
      (mem_flags _ (VS.sub_sound hp hh.p)) (by decide) y3 on fun m hm => (still hm).quiet hl).mono ?_
    rintro c' ⟨⟨p, m, I, h3⟩, other, h2, ht, h4, h6, h7⟩
    have m' : A.Mem c'.p.ram := still other
    have t := foot_tile f.mem on ne
    refine ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [I.prg]; exact f.code i hi, I.nmi, ?_, m'⟩,
      .of_same fun a ha => other a (by revert a; decide), fun a ha => other a (by revert a; decide)⟩
    refine ⟨by rw [I.regs], by rw [I.regs]; exact hs.symm, by rw [I.regs]; exact t, by rw [I.regs]; rfl, ?_, by rw [I.regs]; exact flags_mem _ h3,
      by rw [I.regs]; exact Ins.irq h3, I.bad, fun d hd => ?_, m'.glob, fun _ _ => rfl⟩
    · rw [I.regs]
      show (VS.set [2, 9, 16]).mem (c.p.regs.y + 1) = true
      rcases y3 with e | e | e <;> rw [e] <;> rfl
    · rcases List.mem_append.1 hd with hd | hd
      · simp only [footCells, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · show VS.mem _ (c'.p.ram 2) = true
          rw [h2]; exact row_mem on
        · show VS.mem _ (c'.p.ram 3) = true
          rw [ht]; exact t
        · exact nib_mem h4
        · show VS.mem _ (c'.p.ram 6) = true
          rw [h6]; exact lo_mem (Probe.col_le _ _ _)
        · show VS.mem _ (c'.p.ram 7) = true
          rw [h7]; rfl
      · obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
        rw [other d.1 (by simpa using hn)]
        exact hh.cells d hd

/-! ## Legs -/

section
variable {A : Area} {hints : String} {hm : A.moveOk hints = true} {hl : A.limitsOk = true} {hp : A.pushOk = true} {need : Ram → Prop}
  {hf : ∀ r, need r → ∃ cs, A.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true} {E : A.Loads} {hk : A.loadKeeps loadMore = true}

/-- The cuts of a frame in normal control, with `mid` behind his routine and the loader under the condition `need`. -/
def joints (A : Area) {hints : String} (hm : A.moveOk hints = true) (hl : A.limitsOk = true) (hp : A.pushOk = true)
    (need : Ram → Prop) (hf : ∀ r, need r → ∃ cs, A.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true) (E : A.Loads)
    (hk : A.loadKeeps loadMore = true) (mid : List (Joint A)) : List (Joint A × Follow) :=
  (moveJoint A hl hm, colliding) :: mid.map (fun j => (j, colliding)) ++
    [(pushJoint A hl hp, colliding), (markJoint A hl, afterMove), (loadJointIn A hl need hf E loadMore hk, afterMove)]

/-- A trail of the collision's mode through cuts that do no more than the mode allows is a trail without them. -/
theorem Trail.skip {es : List ((Ram → Ram → Prop) × Follow)} :
    ∀ (mid : List (Joint A)) (_ : ∀ j ∈ mid, ∀ x y, j.eff x y → colliding.Still x y) {r r' : Ram},
      Trail colliding (effsOf (mid.map fun j => (j, colliding)) ++ es) r r' → Trail colliding es r r'
  | [], _, _, _, t => t
  | j :: mid, h, _, _, t => by
    have ih := fun {r r'} => Trail.skip (es := es) mid (fun j' hj => h j' (List.mem_cons_of_mem _ hj)) (r := r) (r' := r')
    rcases t with t | ⟨_, _, h1, h2, h3⟩
    · exact ih t
    · exact (ih h3).after (h1.trans (h j List.mem_cons_self _ _ h2))

theorem effs_in {mid : List (Joint A)} (h : ∀ j ∈ mid, ∀ x y, j.eff x y → colliding.Still x y) {r r' : Ram}
    (t : Trail beforeMove (effsOf (joints A hm hl hp need hf E hk mid)) r r') :
    Trail beforeMove (walkEffs A.listEnd A.lastCol) r r' := by
  have e : effsOf (joints A hm hl hp need hf E hk mid) = (Stepped, colliding) :: (effsOf (mid.map fun j => (j, colliding)) ++
      (walkEffs A.listEnd A.lastCol).drop 1) := by
    simp only [effsOf, joints, List.cons_append, List.map_cons, List.map_append]
    rfl
  rw [e] at t
  rcases t with t | ⟨a, b, h1, h2, h3⟩
  · exact .inl t
  · exact .inr ⟨a, b, h1, h2, Trail.skip mid h h3⟩

theorem needs_end {fin : UInt8} {b : Nat} {x : Ram} (p : Behind fin b x) (hn : ∀ y, Behind fin b y → need y) :
    Needs colliding ((joints A hm hl hp need hf E hk []).drop 1) x := by
  have load {m : Follow} (hm' : Behind.Mode m) {x : Ram} (p : Behind fin b x) : Needs m ((joints A hm hl hp need hf E hk []).drop 3) x :=
    ⟨fun _ => trivial, fun a ha => ⟨hn a (p.congr (mode_coast hm' ha).2), fun _ _ => trivial⟩⟩
  have mark {m : Follow} (hm' : Behind.Mode m) {x : Ram} (p : Behind fin b x) : Needs m ((joints A hm hl hp need hf E hk []).drop 2) x :=
    ⟨fun _ => load hm' p, fun a ha => ⟨trivial, fun y e => by
      have e : y = a := e
      subst e
      exact load (.inr rfl) (p.congr (mode_coast hm' ha).2)⟩⟩
  exact ⟨fun _ => mark (.inl rfl) p, fun y hy => ⟨trivial, fun z hz => mark (.inl rfl) ((p.congr (mode_coast (.inl rfl) hy).2).pushed hz)⟩⟩

theorem needs_mid {x : Ram} {rest : List (Joint A × Follow)} :
    ∀ (mid : List (Joint A)) {y : Ram} (_ : colliding.Still x y) (_ : ∀ j ∈ mid, ∀ y z, j.eff y z → colliding.Still y z)
      (_ : ∀ j ∈ mid, ∀ y, colliding.Still x y → j.need y) (_ : Needs colliding rest x),
      Needs colliding (mid.map (fun j => (j, colliding)) ++ rest) y
  | [], _, hy, _, _, hr => hr.after hy
  | j :: mid, y, hy, hs, h, hr => by
    have ih := fun {y} (hy : colliding.Still x y) => needs_mid (rest := rest) mid hy (fun j' hj => hs j' (List.mem_cons_of_mem _ hj))
      (fun j' hj => h j' (List.mem_cons_of_mem _ hj)) hr
    exact ⟨fun _ => ih hy, fun a ha => ⟨h j List.mem_cons_self a (hy.trans ha), fun b hb =>
      ih ((hy.trans ha).trans (hs j List.mem_cons_self a b hb))⟩⟩

/-- **The leg of an area in normal control with cuts of one's own**, for a class `I` of states that gives what the cuts and
the loader need, and that each frame keeps or leaves for `X`. -/
theorem Area.legIn {fh : String} (mid : List (Joint A)) (still : ∀ j ∈ mid, ∀ x y, j.eff x y → colliding.Still x y)
    (hs : A.startOk (watched normalStart beforeMove) = true)
    (hfr : A.frameOk fh normalStart beforeMove (cutsOf (joints A hm hl hp need hf E hk mid)) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (none : A.leaves = [])
    {T : Nat} (I X : Cls) (fits : ∀ q c, I q c → Entry A.Between c)
    (engine : ∀ q c, I q c → c.p.ram 0x0E = 8) (steer : ∀ q c, I q c → Steer c.p.ram)
    (load : ∀ q c, q < T → I q c → ∃ b, Behind A.listEnd b c.p.ram ∧ ∀ x, Behind A.listEnd (b + 3) x → need x)
    (mids : ∀ q c, q < T → I q c → ∀ a x y, beforeMove.Still c.p.ram a → Stepped a x → colliding.Still x y →
      ∀ j ∈ mid, j.need y)
    (step : ∀ q c c', q + 1 < T → I q c → Tick A.spec c 1 c' → Entry A.Between c' →
      Trail beforeMove (walkEffs A.listEnd A.lastCol) c.p.ram c'.p.ram → I (q + 1) c' ∨ X (q + 1) c') :
    Leg A.spec T I fun q c => X q c ∨ Entry A.Off c := by
  refine Area.leg_to (js := joints A hm hl hp need hf E hk mid) hs hfr ext I X fits (fun _ c _ _ => Area.no_exit none c)
    (fun q c _ h d hd => ?_) (fun q c hq h => ?_) fun q c c' hq h ht e t => step q c c' hq h ht e (effs_in still t)
  · simp only [normalStart, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, engine q c h]
    · simp [VS.mem, (steer q c h).size]
  · obtain ⟨b, p, hb⟩ := load q c hq h
    have s := steer q c h
    refine ⟨fun (h : true = false) => Bool.noConfusion h, fun a ha => ⟨trivial, fun x st => ?_⟩⟩
    have sa : Steer a := Coast.steer (r := c.p.ram) ⟨fun i hi => ha.1 i (by revert i; decide), .inl (ha.1 _ (by decide)), fun c hc => .inl (ha.1 _ (by
        have : ∀ c ∈ colliding.loose.map (·.1), c ∈ beforeMove.held := by decide
        exact this _ (List.mem_map.2 ⟨c, hc, rfl⟩)))⟩ s
    have px := (p.congr fun i hi => ha.1 i (by revert i; decide)).stepped sa st
    exact needs_mid mid (.refl _ _) still (fun j hj y hy => mids q c hq h a x y ha st hy j hj)
      (needs_end (hm := hm) (hl := hl) (hp := hp) (hf := hf) (E := E) (hk := hk) px hb)

/-- **While the loader is short of a point** (`lead_leg` with any condition for the loader). -/
theorem stage_leg {fh : String} (hs : A.startOk (watched normalStart beforeMove) = true)
    (hfr : A.frameOk fh normalStart beforeMove (cutsOf (joints A hm hl hp need hf E hk [])) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (none : A.leaves = [])
    {T base offset age k bmax : Nat} (h1 : ∀ x, Behind A.listEnd (bmax + 3) x → need x) (h2 : bmax + 3 < 16 * A.lastCol)
    (h3 : base + 640 * (age + T) < 256 * 0xFF00) :
    Leg A.spec T (fun q c => Toward A base offset age k bmax q c)
      fun q c => Past A base offset age k bmax q c ∨ Entry A.Off c := by
  refine Area.legIn [] (fun _ h => nomatch h) hs hfr ext none _ (fun q c => Past A base offset age k bmax q c)
    (fun _ _ h => h.entry) (fun _ _ h => h.engine) (fun _ _ h => h.steer)
    (fun q c hq h => ⟨bmax, h.load, h1⟩) (fun _ _ _ _ _ _ _ _ _ _ _ h => nomatch h) fun q c c' hq h _ e t => ?_
  obtain ⟨m, w⟩ := h.way
  have world := w.world (by omega)
  obtain ⟨s, ⟨l, _, w'⟩, p⟩ := walk_frame (col := A.lastCol) h.engine h.steer w world h.load h2 t
  have ld := (Lead.walk (k := k) h.steer world h.load h2 t).2 h.lead
  by_cases h8 : c'.p.ram 0x0E = 8
  · by_cases hb : ahead c'.p.ram ≤ bmax
    · exact .inl ⟨e, h8, s, ⟨l, w'⟩, ⟨p.1, hb⟩, ld⟩
    · exact .inr ⟨e, s, ⟨l, w'⟩, p, ld, .inr (by omega)⟩
  · exact .inr ⟨e, s, ⟨l, w'⟩, p, ld, .inl h8⟩

/-- **With the screen at least `s0` in** (`floor_leg` with cuts of one's own). -/
theorem screen_leg {fh : String} (mid : List (Joint A)) (still : ∀ j ∈ mid, ∀ x y, j.eff x y → colliding.Still x y)
    (hs : A.startOk (watched normalStart beforeMove) = true)
    (hfr : A.frameOk fh normalStart beforeMove (cutsOf (joints A hm hl hp need hf E hk mid)) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (none : A.leaves = [])
    {T base offset age b s0 : Nat} (h1 : ∀ x, Behind A.listEnd (b + 3 * T) x → need x) (h2 : b + 3 * T < 16 * A.lastCol)
    (h3 : base + 640 * (age + T) < 256 * 0xFF00)
    (mids : ∀ i y l, i < age + T → Steer y → Way base offset (i + 1) l y → s0 ≤ Scroll.screen y → ∀ j ∈ mid, j.need y) :
    Leg A.spec T (fun q c => Walking A base offset age b q c ∧ s0 ≤ Scroll.screen c.p.ram)
      fun q c => (Interrupted A base offset age b q c ∧ s0 ≤ Scroll.screen c.p.ram) ∨ Entry A.Off c := by
  refine Area.legIn mid still hs hfr ext none _ (fun q c => Interrupted A base offset age b q c ∧ s0 ≤ Scroll.screen c.p.ram)
    (fun _ _ h => h.1.entry) (fun _ _ h => h.1.engine) (fun _ _ h => h.1.steer)
    (fun q c hq h => ⟨b + 3 * q, h.1.load, fun x p => h1 x (p.mono (by omega))⟩) (fun q c hq h a x y ha st hy => ?_) fun q c c' hq h _ e t => ?_
  · obtain ⟨m, w⟩ := h.1.way
    obtain ⟨sy, ⟨l, wy⟩, sc⟩ := moved_mid h.1.engine h.1.steer w (w.world (by omega)) ha st hy
    exact mids (age + q) y l (by omega) sy wy (Nat.le_trans h.2 sc)
  · obtain ⟨m, w⟩ := h.1.way
    have world := w.world (by omega)
    obtain ⟨s, ⟨l, _, w'⟩, p⟩ := walk_frame (col := A.lastCol) h.1.engine h.1.steer w world h.1.load (by omega) t
    have sc := (Lead.walk (k := 0) h.1.steer world h.1.load (by omega) t).1
    have p : Behind A.listEnd (b + 3 * (q + 1)) c'.p.ram := p.mono (by omega)
    have fl := Nat.le_trans h.2 sc
    by_cases h8 : c'.p.ram 0x0E = 8
    · exact .inl ⟨⟨e, h8, s, ⟨l, w'⟩, p⟩, fl⟩
    · exact .inr ⟨⟨e, h8, s, ⟨l, w'⟩, p⟩, fl⟩

end

#print axioms probeJoint
#print axioms stage_leg
#print axioms screen_leg
end Smb.Level.Play
