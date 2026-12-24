import Smb.Level.Upload
import Smb.Sim.SoundSeg
import Smb.Sim.JoySeg
import Smb.Sim.PauseSeg
import Smb.Sim.TimersSeg
import Smb.Sim.LeafDone

/-!
# The first half of every frame

`Thru.front`: from `$808F` to the mode tree's call (`$8175`), or, when the game is paused, to the
handler's return (`$8178`). In between the upload, the sound engine, the pads, the pause button, the top
score, the timers, the random bits and the sprite-0 wait have run, on any device.

`frontRows` is what it asks of a level's rows: the selector, the PPU mirrors, the sound engine's
request bytes, the pause latch and the sprite shuffle. The game cells end as
`frontRam j₁ j₂ r`: the pads are whatever the device gave, then the pause button and the timers act on
them. All later proofs of a frame start from there, in every level.
-/
namespace Smb.Level
open Smb.Model.Play Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sim.Leaf Smb.Committed

/-- The pads, as the device gave them. -/
def padsRam (j₁ j₂ : UInt8) (r : Ram) : Ram := Model.Play.Ram.set (Model.Play.Ram.set r 0x6FC j₁) 0x6FD j₂

/-- The game's cells after the first half of a frame. -/
def frontRam (j₁ j₂ : UInt8) (r : Ram) : Ram := timersApply (pauseSt (padsRam j₁ j₂ r))

/-- `$776`: paused or not, the button held or not. -/
def pauseVals : VS := .set [0, 1, 0x80, 0x81]
def pauseRow : UInt16 × VS := (0x776, pauseVals)

/-- A table's text with the watched cells protected. -/
def watched (text : String) : Config.C := Config.parse (text ++ "\nprot 75c\nprot 75f\nprot 770\nprot 772\nprot e")

def pauseW (i : UInt16) : Bool := i == 0x776 || i == 0x777 || i == 0xFA || i == 0x1FB || i == 0x1FC

/-- The rows the timers keep although they write the cell: a stopped timer. -/
def zeroRow (a : UInt16) : UInt16 × VS := (a, .set [0])
def timersNew (ks : List Rows) : Rows :=
  [zeroRow 0x747, zeroRow 0x79F].filter fun d => ks.all fun k => k.gives d

/-- Rows with the pause bit known. -/
def withPause (on : Bool) (ks : List Rows) : List Rows :=
  ks.map ((0x776, .set (bif on then [1, 0x81] else [0, 0x80])) :: ·)

/-- The pads' leaf writes the two pad cells, which are the game's, so it is not fit in `leafFit`'s sense. -/
def joyFit : Bool := leafAway [] spec_joypads && spec_joypads.regsTop && quietOk spec_joypads

def frontRows (ks : List Rows) : Bool :=
  uploadRows ks && leafOk [] spec_sound ks ks && joyFit && preOk spec_joypads ks && postOk spec_joypads ks ks &&
  every (fun a => !inBuf a || kept spec_joypads a) &&
  tabOk [] (watched textPS) 0x80EA 0xFC 0x80ED ks && fnOk pauseW ks ks [pauseRow] && ks.all (fun k => k.gives pauseRow) &&
  leafOk [] spec_topScore ks ks &&
  tabOk [] (watched textTM) 0x80F0 0xFC 0x8138 ks && fnOk tmW ks ks (timersNew ks) &&
  leafOk [] spec_spr1 ks ks && leafOk [] spec_sprT0 (withPause false ks) ks && leafOk [] spec_sprT1 (withPause true ks) ks

section
variable {S : Spec} {r : Ram} {c : Plan.Core} {ks : List Rows}

theorem pauseSt_frame (x : Ram) (i : UInt16) (h : pauseW i = false) : pauseSt x i = x i := by
  simp only [pauseW, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [pauseSt, beq_false_of_ne h4, beq_false_of_ne h5, Bool.cond_false]
  exact pauseApply_out h1 h2 h3 x

theorem pauseVals_iff (v : UInt8) : pauseVals.mem v = true ↔ v = 0 ∨ v = 1 ∨ v = 0x80 ∨ v = 0x81 := by
  simp [pauseVals, VS.mem]

theorem pauseSt_776 (x : Ram) (h : pauseVals.mem (x 0x776) = true) : pauseVals.mem (pauseSt x 0x776) = true := by
  rw [pauseVals_iff] at h ⊢
  simp only [pauseSt, pauseApply, show ((0x776 : UInt16) == 0x1FB) = false from rfl, show ((0x776 : UInt16) == 0x1FC) = false from rfl,
    show ((0x776 : UInt16) == 0x777) = false from rfl, show ((0x776 : UInt16) == 0xFA) = false from rfl, BEq.rfl, Bool.cond_false,
    Bool.cond_true]
  cases pauseOn x <;> cases x 0x777 != 0 <;> cases x 0x6FC &&& 0x10 == 0 <;>
    rcases h with h | h | h | h <;> rw [h] <;> decide

set_option maxRecDepth 4000 in
theorem timers_zero (x : Ram) {a : UInt16} (ha : a = 0x747 ∨ a = 0x79F) (h : x a = 0) : timersApply x a = 0 := by
  have l : ∀ b : UInt16, (b == 0x7A7 || b == 0x7A8 || b == 0x7A9 || b == 0x7AA || b == 0x7AB || b == 0x7AC ||
      b == 0x7AD || b == 0 || b == 9 || b == 0x77F) = true → (a == b) = false := by
    intro b hb; rcases ha with rfl | rfl <;> (revert hb; bv_decide)
  have h7 : (0x780 ≤ (0x747 : UInt16) && (0x747 : UInt16) ≤ 0x780 + (tTop x).toUInt16) = false := by simp
  rcases ha with rfl | rfl
  · simp only [timersApply, rotApply, inc09, tDecN, tCtrl, l 0x7A7 rfl, l 0x7A8 rfl, l 0x7A9 rfl, l 0x7AA rfl,
      l 0x7AB rfl, l 0x7AC rfl, l 0x7AD rfl, l 0 rfl, l 9 rfl, l 0x77F rfl, h, h7, bne_self_eq_false,
      Bool.and_false, Bool.false_and, cond_false, BEq.rfl, Bool.cond_true]
    cases x 0x776 &&& 1 != 0 <;> rfl
  · simp only [timersApply, rotApply, inc09, tDecN, tCtrl, l 0x7A7 rfl, l 0x7A8 rfl, l 0x7A9 rfl, l 0x7AA rfl,
      l 0x7AB rfl, l 0x7AC rfl, l 0x7AD rfl, l 0 rfl, l 9 rfl, l 0x77F rfl, show ((0x79F : UInt16) == 0x747) = false from rfl, h,
      bne_self_eq_false, Bool.and_false, Bool.false_and, cond_false]
    cases x 0x776 &&& 1 != 0 <;> cases x 0x747 != 0 && x 0x747 - 1 != 0 <;> rfl

/-- **The first half of a frame.** -/
theorem Thru.front (ok : frontRows ks = true) (watch : Watch S) (out : S.out r = false)
    (h : Stage (Inv ks) r 0x808F 0xFC c) :
    Thru S [] c fun c' => ∃ j₁ j₂, let q := frontRam j₁ j₂ r
      (q 0x776 &&& 1 = 0 ∧ Stage (Inv ks) q 0x8175 0xFB c') ∨ (q 0x776 &&& 1 ≠ 0 ∧ Stage (Inv ks) q 0x8178 0xFB c') := by
  simp only [frontRows, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, oA⟩, oB⟩, oC⟩, oD⟩, oE⟩, oF⟩ := ok
  refine (Thru.start o1 watch out h).bind fun _ h => ?_
  refine (Thru.leaf check_sound o2 watch out h).bind fun c h => ?_
  -- the pads
  have joy : Thru S [] c fun c => ∃ j₁ j₂, Stage (Inv ks) (padsRam j₁ j₂ r) 0x80EA 0xFC c := by
    have fit := o3
    simp only [joyFit, Bool.and_eq_true] at fit
    obtain ⟨⟨away, o4'⟩, hq⟩ := fit
    exact (Thru.of_leaf (S := S) (V := []) check_joypads away h.here (spec_joypads.R_of_top o4' _) (leafPre_of o4 _ h.inv)
      (quiet_of watch hq (quiet_of_stage watch out h))).first (fun c' x => x.here.pc) (done_joy (leafKeeps_of o5 o6) r) h
  refine joy.bind fun _ ⟨j₁, j₂, h⟩ => ?_
  let p : Ram := padsRam j₁ j₂ r
  have out1 : S.out p = false := by
    rw [watch r p fun a ha => ?_]; exact out
    simp only [Seen4, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl
  have pass {f : Ram → Ram} {q : Ram} {w : UInt16 → Bool} (hw : Seen4.all (fun a => !w a) = true)
      (fr : ∀ x i, w i = false → f x i = x i) (o : S.out q = false) : S.out (f q) = false := by
    rw [watch q (f q) fun a ha => fr q a (by simpa using List.all_eq_true.mp hw a ha)]; exact o
  -- the pause button
  refine (Thru.fn (C := fun _ => True) (r := p) o7 o8 pause_seg pauseSt_respM pauseSt_frame ?_ (fun _ _ _ _ => trivial) watch out1 h).bind
    fun _ h => ?_
  · rintro x ⟨k, hk, hr⟩ d hd
    obtain rfl := List.mem_singleton.1 hd
    exact pauseSt_776 x (Rows.gives_sound (List.all_eq_true.mp o9 k hk) hr)
  have out2 := pass (w := pauseW) (by decide) pauseSt_frame out1
  refine (Thru.leaf check_topScore oA watch out2 h).bind fun _ h => ?_
  -- the timers and the random bits
  refine (Thru.fn (C := fun _ => True) oB oC timers_seg timers_respM timersApply_out ?_ (fun _ _ _ _ => trivial) watch out2 h).bind
    fun _ h => ?_
  · rintro x ⟨k, hk, hr⟩ d hd
    obtain ⟨hd, g⟩ := List.mem_filter.1 hd
    have g := Rows.gives_sound (List.all_eq_true.mp g k hk) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp only [zeroRow, VS.mem, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at g ⊢
    · exact timers_zero x (Or.inl rfl) g
    · exact timers_zero x (Or.inr rfl) g
  have out3 := pass (w := tmW) (by decide) timersApply_out out2
  -- sprite 0, and the choice between the game and the return
  refine (Thru.leaf check_spr1 oD watch out3 h).bind fun c h => ?_
  have e776 : c.p.ram 0x776 = frontRam j₁ j₂ r 0x776 := h.agree _ (by decide)
  have split : ∀ on : Bool, (c.p.ram 0x776 &&& 1 != 0) = on → Inv (withPause on ks) c.p.ram := by
    intro on hon
    obtain ⟨⟨k, hk, hr⟩, hc⟩ := h.inv
    refine ⟨⟨_, List.mem_map_of_mem hk, fun d hd => ?_⟩, hc⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · have : c.p.ram 0x776 = 0 ∨ c.p.ram 0x776 = 1 ∨ c.p.ram 0x776 = 0x80 ∨ c.p.ram 0x776 = 0x81 :=
        (pauseVals_iff _).1 (Rows.gives_sound (List.all_eq_true.mp o9 k hk) hr)
      show (VS.set _).mem (c.p.ram 0x776) = true
      rw [← hon]
      rcases this with e | e | e | e <;> rw [e] <;> decide
    · exact hr d hd
  cases on : c.p.ram 0x776 &&& 1 != 0 with
  | false =>
    refine (Thru.leafS 0xFB check_sprT0 oE (by decide) watch out3 ⟨h.here, h.agree, split _ on, h.frm⟩).mono fun c' h => ?_
    exact ⟨j₁, j₂, Or.inl ⟨by rw [← e776]; simpa using on, h⟩⟩
  | true =>
    refine (Thru.leafS 0xFB check_sprT1 oF (by decide) watch out3 ⟨h.here, h.agree, split _ on, h.frm⟩).mono fun c' h => ?_
    exact ⟨j₁, j₂, Or.inr ⟨by rw [← e776]; simpa using on, h⟩⟩

#print axioms Thru.front
end
end Smb.Level
