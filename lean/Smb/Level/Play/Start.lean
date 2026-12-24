import Smb.Level.Play.Area
import Smb.Level.Flags
import Smb.Level.Upload

/-!
# The start of a frame in any area: from `$808F` to the sound engine

The mask register, the scroll reset, the upload of the selected buffer, and emptying that buffer. The two straight
pieces are solved like any other region. The upload loop is `Reader.leaf_updateScreen`, which needs the buffers to hold
whole records (the relation `.buffers` of `Area.Mem`).
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

theorem Thru.drop {S : Spec} {V : List UInt16} {c : Plan.Core} {Q : Plan.Core → Prop} (h : Thru S V c Q) : Thru S [] c Q :=
  fun δ _ t e k hc => (h δ t e k hc).imp
    (fun ⟨s, a⟩ => ⟨⟨s.bad, s.quiet, s.good, fun j hj => ⟨(s.before j hj).1, (s.before j hj).2.1, List.not_mem_nil⟩⟩, a⟩)
    fun ⟨m, hm, s, q⟩ => ⟨m, hm, ⟨s.bad, s.quiet, s.good, fun j hj => ⟨(s.before j hj).1, (s.before j hj).2.1, List.not_mem_nil⟩⟩, q⟩

/-! ## A short region -/

/-- Checked by running it: the region from the boxes `E` to `stop` passes, its ends satisfy `post`, and it leaves the
cells `same` alone and keeps the relations `keep`. -/
def Area.pieceOk (A : Area) (hints : String) (E : List Box) (stop : UInt16) (post : Box → Bool) (same : List UInt16)
    (keep : List Nat) : Bool :=
  let (o, ps) := A.solved hints false stop 0xFC []
  A.limitsOk && allOk (stepM V A.G) A.rels [] o.forks A.G K ps && ps.size != 0 &&
  (let p := ps[ps.size - 1]!
   E.all (fun e => p.entries.any (Box.le A.G e)) &&
   p.exits.all (fun b => b.pc == stop && b.s == 0xFC && b.p.sub (.set flags) && post b) && p.aborts.isEmpty &&
   same.all p.prot && (p.keeps ++ p.owns).all (· < A.rels.size) && keep.all (p.keeps ++ p.owns).contains)

theorem Area.pieceOk_limits {A : Area} {hints : String} {E : List Box} {stop : UInt16} {post : Box → Bool} {same : List UInt16}
    {keep : List Nat} (h : A.pieceOk hints E stop post same keep = true) : A.limitsOk = true := by
  unfold Area.pieceOk at h
  revert h; split; intro h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

/-- How it ends. -/
structure Area.Here (A : Area) (stop : UInt16) (post : Box → Bool) (same : List UInt16) (keep : List Nat) (r : Ram)
    (c : Plan.Core) : Prop where
  here : At stop 0xFC c
  flags : c.p.regs.p &&& 0x3C = 0x24
  base : A.Base c.p.ram
  glob : ∀ a, (gAt A.G a).mem (c.p.ram a) = true
  rel : ∀ n ∈ keep, RelOk A.rels[n]! c.p.ram
  box : ∃ b, post b = true ∧ ∀ a, (known A.G b a).mem (c.p.ram a) = true
  same : ∀ a ∈ same, c.p.ram a = r a

theorem Area.piece {A : Area} {hints : String} {E : List Box} {stop : UInt16} {post : Box → Bool} {same : List UInt16}
    {keep : List Nat} (hp : A.pieceOk hints E stop post same keep = true) {c : Plan.Core} {pc : UInt16} (h : At pc 0xFC c)
    (m : A.Mem c.p.ram) {e : Box} (he : e ∈ E) (hold : Holds (fun _ => true) A.G c.p.ram e c.p) :
    Thru A.spec V c (A.Here stop post same keep c.p.ram) := by
  simp only [Area.pieceOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize A.solved hints false stop 0xFC [] = sol at hp
  obtain ⟨⟨⟨hl, hall⟩, hne⟩, ⟨⟨⟨⟨hent, hex⟩, hab⟩, hsv⟩, hlt⟩, hge⟩ := hp
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_eq_mem] at hent hex hab hsv hlt hge
  obtain ⟨e', he', hle⟩ := hent e he
  have hk := (checked_of_procOk (allOk_at hall (sol.2.size - 1) (by omega) (by omega))).keeps
  refine (calls_sound (env hl) hall (fun i hi => absurd hi (Nat.not_lt_zero i)) _ (by omega) c h.code h.nmiOff m.base
    (fun n hn => m.rel n (hlt n hn)) ⟨e', he', { holds_le hold hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc', ho', _, ⟨x, hx, hh, hr⟩ | ⟨x, hx, _⟩⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex x hx
    exact ⟨⟨hh.pc.trans h1, hc', hh.bad, hh.i, ho', hh.sp.trans h2⟩, mem_flags _ (VS.sub_sound h3 hh.p),
      (env hl).keep _ _ (fun a ha => hh.frame a (hk a ha)) m.base, hh.glob, fun n hn => hr n (hge n hn),
      ⟨x, h4, known_mem hh⟩, fun a ha => hh.frame a (hsv a ha)⟩
  · rw [hab] at hx; exact absurd hx List.not_mem_nil

/-! ## The three parts -/

/-- A state at `pc` with the selector `v`. -/
def selBox (pc : UInt16) (v : UInt8) : Box := { extEntry pc 0xFC with cells := [(0x773, .set [v])] }

def scrollHints : String :=
  "entry 808F FC\ncase 773=0\ncase 773=6\nexit 80C3\nnes\nfast\np 24 25 26 27 64 65 66 67 a4 a5 a6 a7 e4 e5 e6 e7\ntrack 0 1\ntrack 773\nsplitcr 773 808f 80c3\n"

def clearHints (v : String) : String :=
  "entry 80C6 FC\ncell 773 " ++ v ++ "\nexit 80E4\nnes\nfast\np 24 25 26 27 64 65 66 67 a4 a5 a6 a7 e4 e5 e6 e7\nwriters 80C6\ntrack 300 301\ntrack 340 341\ntrack 773\n"

def is (g : Global) (b : Box) (a : UInt16) (v : UInt8) : Bool := (known g b a).sub (.set [v])

/-- The pointer is at the selected buffer. -/
def ptrOk (g : Global) (b : Box) : Bool :=
  is g b 1 3 && ((is g b 0x773 0 && is g b 0 1) || (is g b 0x773 6 && is g b 0 0x41))

/-- The cells the upload may write: the pointer, the copy of `$2000`, and its stack. -/
def upCells : List UInt16 := [0, 1, 0x778, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]

/-- The relations without buffers, and the one with them. -/
def Area.plain (A : Area) : List Nat := (List.range A.rels.size).filter fun n => !A.rels[n]!.buf

/-- The upload leaves the area's condition alone. -/
def Area.uploadFits (A : Area) : Bool :=
  A.G.size ≤ 0x800 && [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC].all (fun a => isTop (gAt A.G a)) &&
  (match gAt A.G 0x773 with | .set l => l.all fun v => v == 0 || v == 6 | .top => false) &&
  (let v := gAt A.G 0x778
   (List.range 256).all fun n => !v.mem n.toUInt8 || (n.toUInt8 &&& 0x80 == 0 && (List.range 256).all fun m =>
     !(m.toUInt8 &&& 0x80 == 0 && m.toUInt8 &&& 0xFB == n.toUInt8 &&& 0xFB) || v.mem m.toUInt8)) &&
  (List.range A.rels.size).all (fun n => A.rels[n]!.cells.all (fun a => a < 0x800 && !upCells.contains a) &&
    (!A.rels[n]!.buf || A.rels[n]!.vals.all fun vs => vs.all isTop)) &&
  (List.range A.rels.size).any (fun n => A.rels[n]!.buf)

def without (a b : UInt16) : List UInt16 := bufCells.filter fun c => c != a && c != b

/-- What must stay put from `$808F` to `$80E4`: what the interrupt saved, and the cells `w` that the frame is to know. -/
def Area.startOk (A : Area) (w : List UInt16) : Bool :=
  let kept := saved ++ w
  A.uploadFits && w.all (fun a => a < 0x800 && !upCells.contains a) &&
  A.pieceOk scrollHints [selBox 0x808F 0, selBox 0x808F 6] 0x80C3 (ptrOk A.G) ([0x340, 0x773] ++ kept) (List.range A.rels.size) &&
  A.pieceOk (clearHints "0") [selBox 0x80C6 0] 0x80E4 (fun b => is A.G b 0x300 0 && is A.G b 0x301 0 && is A.G b 0x773 0)
    (without 0x300 0x301 ++ kept) A.plain &&
  A.pieceOk (clearHints "6") [selBox 0x80C6 6] 0x80E4 (fun b => is A.G b 0x340 0 && is A.G b 0x341 0 && is A.G b 0x773 0)
    (without 0x340 0x341 ++ kept) A.plain

/-- The start's check includes the area's limits. -/
theorem Area.startOk_limits {A : Area} {w : List UInt16} (h : A.startOk w = true) : A.limitsOk = true := by
  unfold Area.startOk at h
  simp only [Bool.and_eq_true] at h
  exact Area.pieceOk_limits h.1.1.2

theorem is_sound {g : Global} {b : Box} {a : UInt16} {v : UInt8} {r : Ram} (h : is g b a v = true)
    (k : ∀ a, (known g b a).mem (r a) = true) : r a = v := by simpa [VS.mem] using VS.sub_sound h (k a)

/-- The buffers' relation needs only whole records. -/
theorem relOk_buffers {r : Tie} {x y : Ram} (hx : RelOk r x) (htop : ∀ vs ∈ r.vals, ∀ v ∈ vs, isTop v = true)
    (hc : Committed.Committed 52 33 y) : RelOk r y := by
  obtain ⟨⟨row, hm, _⟩, _⟩ := hx
  refine ⟨⟨row, hm, fun c hcm => ?_⟩, fun _ => hc⟩
  obtain ⟨vals, hv, rfl⟩ := List.mem_map.1 hm
  exact isTop_mem (htop vals hv _ (List.of_mem_zip hcm).2) _

structure Fits (A : Area) : Prop where
  size : A.G.size ≤ 0x800
  top : ∀ a ∈ [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC], isTop (gAt A.G a) = true
  sel : ∀ v, (gAt A.G 0x773).mem v = true → v = 0 ∨ v = 6
  ctrl : ∀ v, (gAt A.G 0x778).mem v = true → v &&& 0x80 = 0 ∧
    ∀ w : UInt8, w &&& 0x80 = 0 → w &&& 0xFB = v &&& 0xFB → (gAt A.G 0x778).mem w = true
  cells : ∀ n, n < A.rels.size → ∀ a ∈ A.rels[n]!.cells, a < 0x800 ∧ a ∉ upCells
  tops : ∀ n, n < A.rels.size → A.rels[n]!.buf = true → ∀ vs ∈ A.rels[n]!.vals, ∀ v ∈ vs, isTop v = true
  buf : ∃ n, n < A.rels.size ∧ A.rels[n]!.buf = true

theorem fits {A : Area} (h : A.uploadFits = true) : Fits A := by
  simp only [Area.uploadFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, fun v hv => ?_, fun v hv => ?_, fun n hn => (h5 n hn).1, fun n hn hb => ?_, h6⟩
  · split at h3
    · rename_i l hl
      rw [hl] at hv
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at hv
      simpa using List.all_eq_true.1 h3 v hv
    · cases h3
  · have e (u : UInt8) : u.toNat.toUInt8 = u := UInt8.ofNat_toNat
    have := h4 v.toNat v.toNat_lt
    rw [e, hv] at this
    simp only [Bool.true_eq_false, false_or, beq_iff_eq] at this
    refine ⟨this.1, fun w h1 h2 => ?_⟩
    have := this.2 w.toNat w.toNat_lt
    rw [e] at this
    refine this.resolve_left fun h => ?_
    rw [h1, h2] at h; simp at h
  · rcases (h5 n hn).2 with h | h
    · rw [hb] at h; cases h
    · exact h

theorem stack_cells (a : UInt16) (l : 0x1F8 ≤ a) (u : a ≤ 0x1FC) (hn : a ∉ upCells) : False := by
  simp only [upCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨-, -, -, n1, n2, n3, n4, n5⟩ := hn
  revert l u n1 n2 n3 n4 n5
  bv_decide

/-- **The upload.** -/
theorem Area.upload {A : Area} (f : Fits A) (hl : A.limitsOk = true) {same : List UInt16} {r : Ram}
    (hs : ∀ a ∈ same, a < 0x800 ∧ a ∉ upCells) {c : Plan.Core}
    (h : A.Here 0x80C3 (ptrOk A.G) same (List.range A.rels.size) r c) :
    Thru A.spec [] c fun c' => At 0x80C6 0xFC c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ A.Mem c'.p.ram ∧
      c'.p.ram 0x773 = c.p.ram 0x773 ∧ ∀ a ∈ same, c'.p.ram a = r a := by
  have hrel : ∀ n, n < A.rels.size → RelOk A.rels[n]! c.p.ram := fun n hn => h.rel n (List.mem_range.2 hn)
  obtain ⟨nb, hnb, hb⟩ := f.buf
  have com := (hrel nb hnb).2 hb
  obtain ⟨b, hp, hk⟩ := h.box
  simp only [ptrOk, Bool.and_eq_true, Bool.or_eq_true] at hp
  have us : Reader.USPre 52 33 c.p.ram := ⟨com, by decide, by decide, (f.ctrl _ (h.glob 0x778)).1,
    hp.2.imp (fun z => ⟨is_sound z.1 hk, is_sound z.2 hk, is_sound hp.1 hk⟩) fun z => ⟨is_sound z.1 hk, is_sound z.2 hk, is_sound hp.1 hk⟩⟩
  have seg : SegOk (fun d => (At 0x80C3 0xFC d ∧ (0xFC : UInt8).toNat ≥ 3 + 2 ∧ Reader.USPre 52 33 d.p.ram) ∧
      d.p.regs.p &&& 0x3C = 0x24) Reader.callDom (0x80C3 + 3) (fun d d' => (At (0x80C3 + 3) 0xFC d' ∧
        Reader.USPost d.p.ram d'.p.ram ∧ ∀ a, a < 0x800 → Reader.usF a = false → ¬ stackArea 0xFC (3 + 2) a →
          d'.p.ram a = d.p.ram a) ∧ d'.p.regs.p &&& 0x3C = 0x24) := fun δ _ t hpre k first => by
    obtain ⟨g1, g2, g3⟩ := Reader.leaf_updateScreen 52 33 δ t hpre.1 k first
    exact ⟨g1, g2, fun e => ⟨g3 e, Flags.upload t hpre.1 hpre.2 k first⟩⟩
  refine (Thru.of_seg (S := A.spec) (V := []) (c := c) seg ?_ ⟨⟨h.here, by decide, us⟩, h.flags⟩ ?_).mono ?_
  · intro a ha
    simp only [Reader.callDom, Reader.inReader, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
    refine ⟨?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert ha; decide)
  · intro δ _ t e k first
    subst e
    have q : A.spec.out t.p.ram = false := Area.quiet_of h.base (evOk_of hl) (h.glob 0x0E)
    exact Area.quiet_keep q fun a ha => ReaderKeep.reader_seen 52 33 δ t ⟨h.here, by decide, us⟩ k first a (by
      simp only [Seen4, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
  · rintro c' ⟨⟨hat, hQ, hfr⟩, hfl⟩
    have keep : ∀ a, a < 0x800 → a ∉ upCells → c'.p.ram a = c.p.ram a := fun a ha hn => by
      refine hfr a ha ?_ fun hst => ?_
      · simp only [upCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        simp [Reader.usF, hn.1, hn.2.1, hn.2.2.1]
      · obtain ⟨l, u⟩ := Reader.stack_range hst
        simp only [upCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        exact stack_cells a l u (by simpa only [upCells, List.mem_cons, List.not_mem_nil, or_false, not_or] using hn)
    refine ⟨hat, hfl, ⟨env_base h.base keep, fun a => ?_, fun n hn =>
      relOk_congr (fun a ha => keep a (f.cells n hn a ha).1 (f.cells n hn a ha).2) (hrel n hn)⟩,
      keep _ (by decide) (by decide), fun a ha => (keep a (hs a ha).1 (hs a ha).2).trans (h.same a ha)⟩
    by_cases lt : a < 0x800
    · by_cases mem : a ∈ upCells
      · by_cases e8 : a = 0x778
        · subst e8; exact (f.ctrl _ (h.glob 0x778)).2 _ hQ.1 hQ.2.1
        · refine isTop_mem (f.top a ?_) _
          simp only [upCells, List.mem_cons, List.not_mem_nil, or_false, e8, false_or] at mem
          simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem
      · rw [keep a lt mem]; exact h.glob a
    · rw [gAt_out f.size lt]; rfl
where
  env_base {r r' : Ram} (b : A.Base r) (keep : ∀ a, a < 0x800 → a ∉ upCells → r' a = r a) : A.Base r' :=
    ⟨(keep _ (by decide) (by decide)).trans b.1, (keep _ (by decide) (by decide)).trans b.2.1,
      (keep _ (by decide) (by decide)).trans b.2.2.1, (keep _ (by decide) (by decide)).trans b.2.2.2⟩

/-- Emptying a buffer: its first two bytes are 0 and the rest of both buffers is as before. -/
theorem cleared {x y : Ram} {a b : UInt16} (hab : (a = 0x300 ∧ b = 0x301) ∨ (a = 0x340 ∧ b = 0x341))
    (hx : Committed.Committed 52 33 x) (h0 : y a = 0) (h1 : y b = 0) (hs : ∀ c ∈ without a b, y c = x c) :
    Committed.Committed 52 33 y := by
  let z : Ram := fun c => if c = a ∨ c = b then 0 else x c
  have hz : Committed.Committed 52 33 z := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Reader.committed_clear1 hx (by decide) (by simp [z]) (by simp [z]) fun c h1 h2 _ => by simp [z, h1, h2]
    · exact Reader.committed_clear2 hx (by decide) (by simp [z]) (by simp [z]) fun c h1 h2 _ => by simp [z, h1, h2]
  refine committed_same (fun c hc => ?_) hz
  by_cases e : c = a ∨ c = b
  · simp only [z, if_pos e]; rcases e with rfl | rfl <;> assumption
  · simp only [z, if_neg e]
    rw [not_or] at e
    exact hs c (List.mem_filter.2 ⟨bufCells_in hc, by simp [e.1, e.2]⟩)

/-- The state the body of the frame starts in. -/
structure Area.Ready (A : Area) (w : List UInt16) (r : Ram) (c : Plan.Core) : Prop where
  here : At 0x80E4 0xFC c
  flags : c.p.regs.p &&& 0x3C = 0x24
  empty : c.p.ram 0x340 = 0
  first : c.p.ram 0x773 = 0
  mem : A.Mem c.p.ram
  same : ∀ a ∈ saved ++ w, c.p.ram a = r a

/-- **The start of a frame.** The buffer that is sent is the one that may be full. -/
theorem Area.start {A : Area} {w : List UInt16} (hs : A.startOk w = true) {c : Plan.Core} (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : A.Mem c.p.ram) :
    Thru A.spec [] c (A.Ready w c.p.ram) := by
  simp only [Area.startOk, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨hfit, hw⟩, p1⟩, p2⟩, p3⟩ := hs
  have f := fits hfit
  have box {c : Plan.Core} {pc : UInt16} {v : UInt8} (h : At pc 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
      (m : A.Mem c.p.ram) (hv : c.p.ram 0x773 = v) : Holds (fun _ => true) A.G c.p.ram (selBox pc v) c.p :=
    ⟨h.pc, h.sp, rfl, rfl, rfl, flags_mem _ hf, h.i, h.bad, fun d hd => by
      rw [List.mem_singleton.1 hd]; simp [VS.mem, hv], m.glob, fun _ _ => rfl⟩
  have first : Thru A.spec [] c (A.Here 0x80C3 (ptrOk A.G) ([0x340, 0x773] ++ (saved ++ w)) (List.range A.rels.size) c.p.ram) := by
    rcases f.sel _ (m.glob 0x773) with v | v
    · exact Thru.drop (A.piece p1 h m (List.mem_cons_self) (box h hf m v))
    · exact Thru.drop (A.piece p1 h m (List.mem_cons_of_mem _ List.mem_cons_self) (box h hf m v))
  have hsame0 : ∀ a ∈ [0x340, 0x773] ++ (saved ++ w), a < 0x800 ∧ a ∉ upCells := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (by decide : ∀ a ∈ ([0x340, 0x773] : List UInt16), a < 0x800 ∧ a ∉ upCells) a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (by decide : ∀ a ∈ saved, a < 0x800 ∧ a ∉ upCells) a ha
    · have := List.all_eq_true.1 hw a ha
      simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] using this
  refine first.bind fun c1 H1 => (A.upload f (Area.pieceOk_limits p1) hsame0 H1).bind fun c2 ⟨hat, hfl, m2, e773, hsame⟩ => ?_
  have s773 : c2.p.ram 0x773 = c.p.ram 0x773 := hsame _ (List.mem_append_left _ (by decide))
  have s340 : c2.p.ram 0x340 = c.p.ram 0x340 := hsame _ (List.mem_append_left _ (by decide))
  obtain ⟨nb, hnb, hb⟩ := f.buf
  have com := (m2.rel nb hnb).2 hb
  have emptied {a b : UInt16} {c3 : Plan.Core} {post : Box → Bool} (hab : (a = 0x300 ∧ b = 0x301) ∨ (a = 0x340 ∧ b = 0x341))
      (H : A.Here 0x80E4 post (without a b ++ (saved ++ w)) A.plain c2.p.ram c3) (h0 : c3.p.ram a = 0) (h1 : c3.p.ram b = 0)
      (he : c3.p.ram 0x340 = 0) (h7 : c3.p.ram 0x773 = 0) : A.Ready w c.p.ram c3 := by
    have hc := cleared hab com h0 h1 fun d hd => H.same d (List.mem_append_left _ hd)
    refine ⟨H.here, H.flags, he, h7, ⟨H.base, H.glob, fun n hn => ?_⟩, fun d hd =>
      (H.same d (List.mem_append_right _ hd)).trans (hsame d (List.mem_append_right _ hd))⟩
    by_cases hbn : A.rels[n]!.buf = true
    · exact relOk_buffers (m2.rel n hn) (f.tops n hn hbn) hc
    · exact H.rel n (List.mem_filter.2 ⟨List.mem_range.2 hn, by simpa using hbn⟩)
  rcases f.sel _ (m2.glob 0x773) with v | v
  · refine (Thru.drop (A.piece p2 hat m2 (List.mem_singleton.2 rfl) (box hat hfl m2 v))).mono fun c3 H => ?_
    obtain ⟨b, hp, hk⟩ := H.box
    simp only [Bool.and_eq_true] at hp
    refine emptied (Or.inl ⟨rfl, rfl⟩) H (is_sound hp.1.1 hk) (is_sound hp.1.2 hk) ?_ (is_sound hp.2 hk)
    rw [H.same _ (List.mem_append_left _ (by decide)), s340]
    exact h2.resolve_right fun h => by rw [← s773, v] at h; cases h
  · refine (Thru.drop (A.piece p3 hat m2 (List.mem_singleton.2 rfl) (box hat hfl m2 v))).mono fun c3 H => ?_
    obtain ⟨b, hp, hk⟩ := H.box
    simp only [Bool.and_eq_true] at hp
    exact emptied (Or.inr ⟨rfl, rfl⟩) H (is_sound hp.1.1 hk) (is_sound hp.1.2 hk) (is_sound hp.1.1 hk) (is_sound hp.2 hk)

/-- The cells a frame's first mode and its starting facts are about. -/
def watched (st : Cells) (m : Follow) : List UInt16 := m.cells ++ st.map (·.1)


/-- **The body of the handler**, from `$808F` to `$8178`, or to one of the area's stops. -/
theorem Area.body {A : Area} {hints : String} {st : Cells} {m : Follow} {js : List (Joint A × Follow)}
    (hs : A.startOk (watched st m) = true) (hp : A.frameOk hints st m (cutsOf js) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) {c : Plan.Core} (h : At 0x808F 0xFC c)
    (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (hst : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) (mm : A.Mem c.p.ram) (n : Needs m js c.p.ram) :
    Thru A.spec [] c (A.Done m (effsOf js) c.p.ram) := by
  refine (A.start hs h hf h2 mm).bind fun c1 R => ?_
  have w {a : UInt16} (ha : a ∈ watched st m) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have still : m.Still c.p.ram c1.p.ram := .of_same fun a ha => w (List.mem_append_left _ ha)
  refine (Thru.drop (Area.frame hp ext R.here R.flags R.empty R.first (fun d hd => ?_) R.mem (n.after still))).mono fun _ D =>
    D.after (fun a ha => R.same a (List.mem_append_left _ ha)) still
  rw [w (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩))]; exact hst d hd

#print axioms Area.body
end Smb.Level.Play
