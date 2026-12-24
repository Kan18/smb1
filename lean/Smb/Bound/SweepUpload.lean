import Smb.Bound.SweepReach
import Smb.Bound.SweepHear
import Smb.Level.Play.Start

/-!
# From the prologue behind the upload, for any committed buffer 1

`$808F` to `$80C3` is a small box table that leaves both buffers alone. The upload is `Reader.leaf_updateScreen`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Level Smb.Level.Play Smb.Level.Pipe Smb.Sim Smb.Sum

def frontText : String := "entry 808F FC
nes
exit 80C3
p 24 25 26 27 64 65 66 67 a4 a5 a6 a7 e4 e5 e6 e7
track 0 1
track 773
track 779
cell 773 0
cell 779 06 1e"

def frontConf : Config.C := Config.parse frontText
def frontCells : List UInt16 := [0, 1, 0x779, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]
def frontProt (a : UInt16) : Bool := !frontCells.contains a
def frontBox : Box := frontConf.entries.head!
def frontTable : Table := frontConf.tableWith Slice.G0 Smb.prg

def masks779 : VS := .set [0x06, 0x1E]

def frontOk : Bool :=
  regionOk [] (· == 0x80C3) frontProt Slice.G0 frontTable && entryIn Slice.G0 frontTable frontBox &&
  (frontBox.pc == 0x808F && frontBox.s == 0xFC && isTop frontBox.a && isTop frontBox.x && isTop frontBox.y && plainP.sub frontBox.p &&
    frontBox.cells.all fun c => (c.1 == 0x773 && (VS.set [0]).sub c.2) || (c.1 == 0x779 && masks779.sub c.2)) &&
  (frontTable.at 0x80C3).all fun b => b.s == 0xFC && b.p.sub plainP && (known Slice.G0 b 0).sub (.set [1]) &&
    (known Slice.G0 b 1).sub (.set [3]) && (known Slice.G0 b 0x779).sub masks779

theorem front_checked : frontOk = true := by native_decide

/-- At `$80C3`, on the way from RAM `r`. -/
structure Fronted (r : Ram) (d : Plan.Core) : Prop where
  here : At 0x80C3 0xFC d
  flags : d.p.regs.p &&& 0x3C = 0x24
  low : d.p.ram 0 = 1
  high : d.p.ram 1 = 3
  mask : masks779.mem (d.p.ram 0x779) = true
  same : ∀ a, a ∉ frontCells → d.p.ram a = r a

theorem quiet_same {r r' : Ram} (q : pipeSpec.out r = false) (h : ∀ a ∈ Seen4, r' a = r a) : pipeSpec.out r' = false := by
  rw [← q]
  show (leftRam r' || pipeRam r') = (leftRam r || pipeRam r)
  unfold leftRam pipeRam
  rw [h 0x770 (by decide), h 0x75F (by decide), h 0x75C (by decide), h 0x772 (by decide), h 0x0E (by decide)]

theorem four {p : UInt16 → Prop} (h1 : p 0x75C) (h2 : p 0x75F) (h3 : p 0x770) (h4 : p 0x772) (h5 : p 0x0E) : ∀ a ∈ Seen4, p a := by
  intro a ha
  simp only [Seen4, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem front {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h3 : c.p.ram 0x773 = 0)
    (h9 : masks779.mem (c.p.ram 0x779) = true) (q : pipeSpec.out c.p.ram = false) : Reach c (Fronted c.p.ram) := by
  have ok := front_checked
  simp only [frontOk, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨region, ent⟩, ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩⟩, fin⟩ := ok
  have hold : Holds frontProt Slice.G0 c.p.ram frontBox c.p := by
    refine ⟨h.pc.trans b1.symm, h.sp.trans b2.symm, isTop_mem b3 _, isTop_mem b4 _, isTop_mem b5 _,
      VS.sub_sound b6 ((plainP_mem _).2 hf), h.i, h.bad, fun d hd => ?_, fun _ => rfl, fun _ _ => rfl⟩
    have := List.all_eq_true.1 b7 d hd
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨e, s⟩ | ⟨e, s⟩
    · rw [e]; exact VS.sub_sound s (by simp [VS.mem, h3])
    · rw [e]; exact VS.sub_sound s h9
  have far : ∀ a ∈ Seen4, frontProt a = true := by
    refine four ?_ ?_ ?_ ?_ ?_ <;> decide
  refine (Reach.of_thru (Thru.of_table (S := pipeSpec) region ent h.code h.nmiOff hold (fun r _ _ i _ => rfl)
    fun r hr => quiet_same q fun a ha => hr a (far a ha))).mono ?_
  rintro d ⟨pc, code, off, b, hb, hh⟩
  have pc : d.p.regs.pc = 0x80C3 := beq_iff_eq.1 pc
  rw [pc] at hb
  have z := List.all_eq_true.1 fin b hb
  simp only [Bool.and_eq_true, beq_iff_eq] at z
  obtain ⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩ := z
  exact ⟨⟨pc, code, hh.bad, hh.i, off, hh.sp.trans z1⟩, (plainP_mem _).1 (VS.sub_sound z2 hh.p),
    by simpa [VS.mem] using VS.sub_sound z3 (known_mem hh 0), by simpa [VS.mem] using VS.sub_sound z4 (known_mem hh 1),
    VS.sub_sound z5 (known_mem hh 0x779), fun a ha => hh.frame a (by simp [frontProt, ha])⟩

/-- Behind the upload, on the way from RAM `r`. -/
structure Sent (r : Ram) (d : Plan.Core) : Prop where
  here : At 0x80C6 0xFC d
  flags : d.p.regs.p &&& 0x3C = 0x24
  mask : masks779.mem (d.p.ram 0x779) = true
  ctrl : d.p.ram 0x778 &&& 0x80 = 0 ∧ d.p.ram 0x778 &&& 0xFB = r 0x778 &&& 0xFB
  same : ∀ a, a < 0x800 → a ∉ frontCells → a ≠ 0x778 → d.p.ram a = r a

/-- **The upload of buffer 1**, whatever committed records it holds. Adapted from `Area.upload`. -/
theorem sent {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h3 : c.p.ram 0x773 = 0)
    (h9 : masks779.mem (c.p.ram 0x779) = true) (h8 : c.p.ram 0x778 &&& 0x80 = 0) (com : Committed.Committed 52 33 c.p.ram)
    (q : pipeSpec.out c.p.ram = false) : Reach c (Sent c.p.ram) := by
  refine (front h hf h3 h9 q).bind fun d H => ?_
  have q' : pipeSpec.out d.p.ram = false := quiet_same q (four (H.same _ (by decide)) (H.same _ (by decide)) (H.same _ (by decide))
    (H.same _ (by decide)) (H.same _ (by decide)))
  have away : ∀ a ∈ bufCells, a ∉ frontCells := by decide
  have com' : Committed.Committed 52 33 d.p.ram := committed_same (fun a ha => H.same a (away a (bufCells_in ha))) com
  have us : Reader.USPre 52 33 d.p.ram := ⟨com', by decide, by decide, by rw [H.same _ (by decide)]; exact h8,
    .inl ⟨by rw [H.same _ (by decide)]; exact h3, H.low, H.high⟩⟩
  have seg : SegOk (fun d => (At 0x80C3 0xFC d ∧ (0xFC : UInt8).toNat ≥ 3 + 2 ∧ Reader.USPre 52 33 d.p.ram) ∧
      d.p.regs.p &&& 0x3C = 0x24) Reader.callDom (0x80C3 + 3) (fun d d' => (At (0x80C3 + 3) 0xFC d' ∧
        Reader.USPost d.p.ram d'.p.ram ∧ ∀ a, a < 0x800 → Reader.usF a = false → ¬ stackArea 0xFC (3 + 2) a →
          d'.p.ram a = d.p.ram a) ∧ d'.p.regs.p &&& 0x3C = 0x24) := fun δ _ t hpre k first => by
    obtain ⟨g1, g2, g3⟩ := Reader.leaf_updateScreen 52 33 δ t hpre.1 k first
    exact ⟨g1, g2, fun e => ⟨g3 e, Flags.upload t hpre.1 hpre.2 k first⟩⟩
  refine (Reach.of_thru (Thru.of_seg (S := pipeSpec) (V := []) (c := d) seg ?_ ⟨⟨H.here, by decide, us⟩, H.flags⟩ ?_)).mono ?_
  · intro a ha
    simp only [Reader.callDom, Reader.inReader, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
    refine ⟨?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert ha; decide)
  · intro δ _ t e k first
    subst e
    exact quiet_same q' fun a ha => ReaderKeep.reader_seen 52 33 δ t ⟨H.here, by decide, us⟩ k first a (by
      simp only [Seen4, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
  · rintro e ⟨⟨hat, hQ, hfr⟩, hfl⟩
    have keep (a : UInt16) (lt : a < 0x800) (hn : a ∉ upCells) : e.p.ram a = d.p.ram a := by
      refine hfr a lt ?_ fun hst => ?_
      · simp only [upCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        simp [Reader.usF, hn.1, hn.2.1, hn.2.2.1]
      · obtain ⟨l, u⟩ := Reader.stack_range hst
        exact stack_cells a l u hn
    refine ⟨hat, hfl, by rw [keep _ (by decide) (by decide)]; exact H.mask, ⟨hQ.1, by rw [hQ.2.1, H.same _ (by decide)]⟩, fun a lt hn ne => ?_⟩
    refine (keep a lt fun hm => ?_).trans (H.same a hn)
    simp only [upCells, frontCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm hn
    obtain ⟨n0, n1, _, n2, n3, n4, n5, n6⟩ := hn
    rcases hm with h | h | h | h | h | h | h | h <;> contradiction

#print axioms sent
end Smb.Bound.Sweep
