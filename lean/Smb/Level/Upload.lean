import Smb.Level.Rows
import Smb.Level.ReaderKeep
import Smb.Sim.EntryPrologue
import Smb.Sim.Leaf.InitScroll

/-!
# The start of every frame: scroll reset and the upload

From `$808F` (NMIs off) to the sound engine's call at `$80E4`: the mask register, the scroll reset,
the selected upload buffer sent to the PPU and then emptied. Every mode of the game runs this. The
rows need only the selector, the two PPU mirrors and well-formed buffers.
-/
namespace Smb.Level
open Smb.Model.Play Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sim.Leaf Smb.Committed

/-- The selector of an upload: buffer 1 or 2. -/
def selRow : UInt16 × VS := (0x773, .set [0, 6])
def ctrlRow : UInt16 × VS := (0x778, S778)

/-- Rows with the selector known. -/
def withSel (v : UInt8) (ks : List Rows) : List Rows := ks.map ((0x773, .set [v]) :: ·)

/-- The upload changes `$00`, `$01`, its stack, and bit 2 of `$778`. -/
def uploadOk (ks : List Rows) : Bool := ks.all fun k => k.gives ctrlRow && k.all fun d =>
  (d.1 < 0x800 && !Reader.usF d.1 && !stackB 0xFC 5 d.1) || (d.1 == 0x778 && S778.sub d.2)

/-- Emptying a buffer leaves the rows. -/
def clearOk (L : Leaf.Spec) (v : UInt8) (ks : List Rows) (cells : List UInt16) : Bool :=
  leafFit [] L && preOk L (withSel v ks) && postOk L (withSel v ks) ks && bufOut L cells

def selOk (v lo : UInt8) (L : Leaf.Spec) (ks : List Rows) : Bool :=
  leafOk [] L (withSel v ks) ((withSel v ks).map ([(0, VS.set [lo]), (1, VS.set [3])] ++ ·))

def uploadRows (ks : List Rows) : Bool :=
  leafOk [] EntryPrologue.suffixSpec ks ks && leafOk [] spec_initScroll ks ks &&
  selOk 0 1 spec_sh2a ks && selOk 6 0x41 spec_sh2b ks && uploadOk (withSel 0 ks) && uploadOk (withSel 6 ks) &&
  clearOk spec_sh3a 0 ks [0x300, 0x301, 0x773] && clearOk spec_sh3b 6 ks [0x340, 0x341, 0x773] &&
  ks.all fun k => k.gives selRow

section
variable {S : Spec} {r : Ram} {c : Plan.Core} {ks : List Rows}

/-- Splitting on the selector. -/
theorem alts_sel {x : Ram} (h : (ks.all fun k => k.gives selRow) = true) (hx : Inv ks x) :
    Inv (withSel 0 ks) x ∨ Inv (withSel 6 ks) x := by
  obtain ⟨⟨k, hk, hr⟩, hc⟩ := hx
  have := Rows.gives_sound (List.all_eq_true.mp h k hk) hr
  have hv : x 0x773 = 0 ∨ x 0x773 = 6 := by simpa [selRow, VS.mem] using this
  have add (v : UInt8) (e : x 0x773 = v) : Inv (withSel v ks) x :=
    ⟨⟨_, List.mem_map_of_mem hk, fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · simp [VS.mem, e]
      · exact hr d hd⟩, hc⟩
  exact hv.imp (add 0) (add 6)

theorem s778_all : (List.range 256).all (fun v => (List.range 256).all fun w =>
    !(S778.mem v.toUInt8 && w.toUInt8 &&& 0x80 == 0 && w.toUInt8 &&& 0xFB == v.toUInt8 &&& 0xFB) || S778.mem w.toUInt8) = true := by
  native_decide

theorem s778_bit {v w : UInt8} (hv : S778.mem v = true) (h1 : w &&& 0x80 = 0) (h2 : w &&& 0xFB = v &&& 0xFB) :
    S778.mem w = true := by
  have := List.all_eq_true.mp (List.all_eq_true.mp s778_all v.toNat (List.mem_range.mpr v.toNat_lt)) w.toNat (List.mem_range.mpr w.toNat_lt)
  simp only [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat, show w.toNat.toUInt8 = w from UInt8.ofNat_toNat] at this
  simpa [hv, h1, h2] using this

theorem s778_low {v : UInt8} (hv : S778.mem v = true) : v &&& 0x80 = 0 ∧ v < 0x80 := by
  have := s778_all_low v hv
  exact this
where
  s778_all_low (v : UInt8) (hv : S778.mem v = true) : v &&& 0x80 = 0 ∧ v < 0x80 := by
    simp only [S778, VS.mem, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- **The upload**, from rows that fix the selector and the pointer. -/
theorem Thru.upload {v lo : UInt8} (hv : (v = 0 ∧ lo = 1) ∨ (v = 6 ∧ lo = 0x41)) (ok : uploadOk (withSel v ks) = true)
    (watch : Watch S) (out : S.out r = false)
    (h : Stage (Inv ((withSel v ks).map ([(0, VS.set [lo]), (1, VS.set [3])] ++ ·))) r 0x80C3 0xFC c) :
    Thru S [] c (Stage (Inv (withSel v ks)) r 0x80C6 0xFC) := by
  have hpre : ∀ x, Inv ((withSel v ks).map ([(0, VS.set [lo]), (1, VS.set [3])] ++ ·)) x → Reader.USPre 52 33 x := by
    rintro x ⟨⟨k, hk, hr⟩, hc⟩
    obtain ⟨k1, hk1, rfl⟩ := List.mem_map.1 hk
    have hk1' := hk1
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk1
    have e0 := hr (0, VS.set [lo]) (by simp)
    have e1 := hr (1, VS.set [3]) (by simp)
    have e3 := hr (0x773, VS.set [v]) (by simp)
    simp only [VS.mem, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at e0 e1 e3
    have g := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp ok _ hk1').1
    have e8 := s778_low (Rows.gives_sound g fun d hd => hr d (List.mem_append_right _ hd))
    refine ⟨hc, by decide, by decide, e8.1, ?_⟩
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨e3, e0, e1⟩
    · exact Or.inr ⟨e3, e0, e1⟩
  have us := hpre _ h.inv
  refine (Thru.of_seg (S := S) (V := []) (c := c) (Reader.leaf_updateScreen 52 33) ?_ ⟨h.here, by decide, us⟩ ?_).mono ?_
  · intro a ha
    simp only [Reader.callDom, Reader.inReader, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
    refine ⟨?_, ?_, ?_, by simp⟩ <;> (rintro rfl; revert ha; decide)
  · intro δ _ t e k first
    subst e
    rw [watch r _ fun a ha => ?_]; exact out
    have := ReaderKeep.reader_seen 52 33 δ t ⟨h.here, by decide, us⟩ k first a (by
      simp only [Seen4, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
    rw [this]
    refine h.agree a ?_
    simp only [Seen4, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro c' ⟨hat, hQ, hfr⟩
    refine ⟨hat, fun i hi => ?_, ⟨?_, Reader.committed_call _ _ us hfr⟩, fun e he => by simp [frameS] at he⟩
    · obtain ⟨o0, o1, o2, o3⟩ := Reader.mcell_out hi
      rw [hfr i (Mcell_lt hi) (by simp [Reader.usF, o0, o1, o2]) (fun hs => o3 (Reader.stack_range hs))]
      exact h.agree i hi
    · obtain ⟨⟨k, hk, hr⟩, _⟩ := h.inv
      obtain ⟨k1, hk1, rfl⟩ := List.mem_map.1 hk
      have hr1 : Rows.Holds k1 c.p.ram := fun d hd => hr d (List.mem_append_right _ hd)
      have g := List.all_eq_true.mp ok _ hk1
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at g
      refine ⟨k1, hk1, fun d hd => ?_⟩
      rcases g.2 d hd with ⟨⟨a1, a2⟩, a3⟩ | ⟨a1, a2⟩
      · rw [hfr d.1 a1 a2 fun hs => by rw [(stackB_iff _ _ _).mpr hs] at a3; cases a3]
        exact hr1 d hd
      · rw [a1]
        exact VS.sub_sound a2 (s778_bit (Rows.gives_sound g.1 hr1) hQ.1 hQ.2.1)

/-- **From `$808F` to the sound engine.** -/
theorem Thru.start (ok : uploadRows ks = true) (watch : Watch S) (out : S.out r = false)
    (h : Stage (Inv ks) r 0x808F 0xFC c) : Thru S [] c (Stage (Inv ks) r 0x80E4 0xFC) := by
  simp only [uploadRows, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩ := ok
  have part {v lo : UInt8} {L L' : Leaf.Spec} (hv : (v = 0 ∧ lo = 1) ∨ (v = 6 ∧ lo = 0x41))
      (chk : L.check = true) (sel : selOk v lo L ks = true) (at1 : L.site = 0x80AE ∧ L.s = 0xFC ∧ L.stop = 0x80C3 ∧ L.sOut = L.s)
      (up : uploadOk (withSel v ks) = true) (chk' : L'.check = true)
      (at2 : L'.site = 0x80C6 ∧ L'.s = 0xFC ∧ L'.stop = 0x80E4 ∧ L'.sOut = L'.s) (fit : leafFit [] L' = true)
      (pre : preOk L' (withSel v ks) = true) (keeps : LeafKeeps2 (Inv (withSel v ks)) (Inv ks) L')
      {c : Plan.Core} (h : Stage (Inv (withSel v ks)) r 0x80AE 0xFC c) : Thru S [] c (Stage (Inv ks) r 0x80E4 0xFC) := by
    obtain ⟨a1, a2, a3, a4⟩ := at1
    obtain ⟨b1, b2, b3, b4⟩ := at2
    have s1 := Thru.leaf chk sel watch out (by rw [a1, a2]; exact h) a4
    rw [a2, a3] at s1
    refine (s1.bind fun _ h => Thru.upload hv up watch out h).bind fun _ h => ?_
    have s2 := Thru.leafWith chk' fit (leafPre_of pre) keeps watch out (by rw [b1, b2]; exact h) b4
    rw [b2, b3] at s2
    exact s2
  refine (Thru.leaf EntryPrologue.suffixChecked o1 watch out h).bind fun _ h => ?_
  refine (Thru.leaf check_initScroll o2 watch out h).bind fun _ h => ?_
  simp only [clearOk, Bool.and_eq_true] at o7 o8
  rcases alts_sel o9 h.inv with i | i
  · refine part (Or.inl ⟨rfl, rfl⟩) check_sh2a o3 ⟨rfl, rfl, rfl, rfl⟩ o5 check_sh3a ⟨rfl, rfl, rfl, rfl⟩ o7.1.1.1 o7.1.1.2 ?_
      ⟨h.here, h.agree, i, h.frm⟩
    exact clear_keeps o7.1.2 fun x y hx q fr => committed_clear1_of o7.2 (by decide) (by decide) hx
      (q_val q (by simp [Leaf.Spec.qalts, spec_sh3a])) (q_val q (by simp [Leaf.Spec.qalts, spec_sh3a])) fr
  · refine part (Or.inr ⟨rfl, rfl⟩) check_sh2b o4 ⟨rfl, rfl, rfl, rfl⟩ o6 check_sh3b ⟨rfl, rfl, rfl, rfl⟩ o8.1.1.1 o8.1.1.2 ?_
      ⟨h.here, h.agree, i, h.frm⟩
    exact clear_keeps o8.1.2 fun x y hx q fr => committed_clear2_of o8.2 (by decide) (by decide) hx
      (q_val q (by simp [Leaf.Spec.qalts, spec_sh3b])) (q_val q (by simp [Leaf.Spec.qalts, spec_sh3b])) fr

#print axioms Thru.start
end
end Smb.Level
