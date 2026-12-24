import Smb.Level.Front
import Smb.Sim.CoreSeg
import Smb.Sim.CtrlInSeg
import Smb.Sim.MsPreSeg
import Smb.Sim.RunDone
import Smb.Sim.AirSeg
import Smb.Sim.Ctrl2Seg
import Smb.Sim.ScrollSeg
import Smb.Sim.RelSeg
import Smb.Sim.RetSegs
import Smb.Sim.RomLeafDone

/-!
# Mario's movement in normal control

`Thru.toGame`: from the mode tree's call to `PlayerCtrlRoutine` in a running level (`$0E` = 8).
`Thru.move`: from there, through the pads, friction, the jump or the fall, the scroll and the bounding
box, to the collision with the background at `$B15A`. The game's cells end as `moveRam r`, a function
made of the routines' own models.

Both hold for every level: they need Mario dry, not climbing, not changing size, on no springboard,
with a vertical speed in the game's range. They write only the game's own cells.
-/
namespace Smb.Level
open Smb.Model.Play Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sim.Leaf Smb.Committed

/-- The moves themselves, by player state. -/
def stepRam (r : Ram) : Ram :=
  let q := Model.Play.Ram.set r 0x789 0x18
  bif r 0x1D == 0 then onGroundApply q else bif r 0x1D == 1 then jumpSwimApply q else fallingApply q

/-- `PlayerCtrlRoutine` up to the background collision. -/
def moveRam (r : Ram) : Ram := relApply (scrollApply (ctrl2Apply (stepRam (msPreApply (ctrlInApply r)))))

/-- Cells the movement writes. Outside the game's own cells there are only these, and one bit of `$778`. -/
def moveW (i : UInt16) : Bool :=
  Mcell i || Free i || msW.contains i || airW.contains i || i == 0x499 || i == 0x3B8 || i == 0x3C4 ||
  i == 0x3D0 || i == 0x1FA || i == 0x1FB || (0x4AC ≤ i && i ≤ 0x4AF)

/-- Rows that the movement keeps: cells it does not write, and the PPU mirror. -/
def stillRows (ks : List Rows) : Bool := ks.all fun k => k.gives ctrlRow && k.all fun d =>
  d.1 < 0x800 && !junkB d.1 && ((!moveW d.1 && d.1 != 0x778) || (d.1 == 0x778 && S778.sub d.2))

/-- What every routine here does to RAM. -/
structure Still (f : Ram → Ram) : Prop where
  resp : RespM f
  frame : ∀ x i, moveW i = false → i ≠ 0x778 → f x i = x i
  mirror : ∀ x, f x 0x778 &&& 0xFE = x 0x778 &&& 0xFE

theorem s778_bit0_all : (List.range 256).all (fun v => (List.range 256).all fun w =>
    !(S778.mem v.toUInt8 && w.toUInt8 &&& 0xFE == v.toUInt8 &&& 0xFE) || S778.mem w.toUInt8) = true := by native_decide

theorem s778_bit0 {v w : UInt8} (hv : S778.mem v = true) (h : w &&& 0xFE = v &&& 0xFE) : S778.mem w = true := by
  have := List.all_eq_true.mp (List.all_eq_true.mp s778_bit0_all v.toNat (List.mem_range.mpr v.toNat_lt)) w.toNat (List.mem_range.mpr w.toNat_lt)
  simp only [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat, show w.toNat.toUInt8 = w from UInt8.ofNat_toNat] at this
  simpa [hv, h] using this

theorem buf_still : every (fun a => !inBuf a || (!moveW a && a != 0x778 && !junkB a)) = true := by native_decide

theorem Still.keeps {f : Ram → Ram} (h : Still f) {ks : List Rows} (ok : stillRows ks = true) : FnKeeps (Inv ks) f := by
  rintro x y ⟨⟨k, hk, hr⟩, hc⟩ hy
  have g := List.all_eq_true.mp ok k hk
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at g
  refine ⟨⟨k, hk, fun d hd => ?_⟩, committed_same (fun a ha => ?_) hc⟩
  · obtain ⟨⟨_, j⟩, w | ⟨e, s⟩⟩ := g.2 d hd
    · rw [hy _ (not_junk j), h.frame _ _ w.1 w.2]; exact hr d hd
    · rw [e, hy _ (by simp [Junk])]
      exact VS.sub_sound s (s778_bit0 (Rows.gives_sound g.1 hr) (h.mirror x))
  · have := every_sound buf_still (inBuf_lt ha)
    simp only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at this
    rw [hy _ (not_junk this.2), h.frame _ _ this.1.1 this.1.2]

theorem moveW_false {i : UInt16} (h : moveW i = false) : Mcell i = false ∧ Free i = false ∧ msW.contains i = false ∧
    airW.contains i = false ∧ i ≠ 0x499 ∧ i ≠ 0x3B8 ∧ i ≠ 0x3C4 := by
  simp only [moveW, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem still_writesM {f : Ram → Ram} (r : RespM f) (w : WritesM f) : Still f :=
  ⟨r, fun x i h e => w.1 x i (moveW_false h).1 (moveW_false h).2.1 e, w.2⟩

theorem still_id : Still (fun r => r) := still_writesM id_respM id_writesM
theorem still_ground : Still onGroundApply := still_writesM onGroundApply_respM onGroundApply_writesM
theorem still_789 : Still (fun r => Model.Play.Ram.set r 0x789 0x18) := still_writesM (setc_respM _ _) set789_writesM
theorem still_scroll : Still scrollApply := still_writesM scrollApply_respM scrollApply_writesM
theorem still_ms : Still msPreApply :=
  ⟨msPre_respM, fun x i h _ => msPreApply_keep x i (moveW_false h).2.2.1, fun x => by rw [msPreApply_keep x _ (by decide)]⟩
theorem still_js : Still jumpSwimApply :=
  ⟨jumpSwim_respM, fun x i h _ => jumpSwim_keep x i (moveW_false h).2.2.2.1, fun x => by rw [jumpSwim_keep x _ (by decide)]⟩
theorem still_fa : Still fallingApply :=
  ⟨falling_respM, fun x i h _ => falling_keep x i (moveW_false h).2.2.2.1, fun x => by rw [falling_keep x _ (by decide)]⟩

private theorem ne_mc {a i : UInt16} (ha : Mcell a = true) (h : Mcell i = false) : (i == a) = false := by
  rw [beq_eq_false_iff_ne]; rintro rfl; rw [h] at ha; cases ha

theorem still_ctrlIn : Still ctrlInApply := by
  refine ⟨ctrlIn_respM, fun x i h _ => ?_, fun x => ?_⟩
  · have m := (moveW_false h).1
    simp only [ctrlInApply, ne_mc (a := 0x6FC) rfl m, ne_mc (a := 0x0A) rfl m, ne_mc (a := 0x0B) rfl m, ne_mc (a := 0x0C) rfl m,
      Bool.cond_false, Bool.cond_self]
  · simp only [ctrlInApply, show ((0x778 : UInt16) == 0x6FC) = false from rfl, show ((0x778 : UInt16) == 0x0A) = false from rfl,
      show ((0x778 : UInt16) == 0x0B) = false from rfl, show ((0x778 : UInt16) == 0x0C) = false from rfl, Bool.cond_false, Bool.cond_self]
theorem still_ctrl2 : Still ctrl2Apply := by
  refine ⟨ctrl2_respM, fun x i h _ => ?_, fun x => ?_⟩
  · have m := (moveW_false h).1
    simp only [ctrl2Apply, ne_mc (a := 0x45) rfl m, beq_false_of_ne (moveW_false h).2.2.2.2.1, Bool.false_and, Bool.cond_false]
  · rfl
theorem still_rel : Still relApply := by
  refine ⟨rel_respM, fun x i h _ => ?_, fun x => ?_⟩
  · have m := (moveW_false h).1
    simp only [relApply, ne_mc (a := 0x3AD) rfl m, beq_false_of_ne (moveW_false h).2.2.2.2.2.1, Bool.false_and, Bool.cond_false]
  · simp only [relApply, show ((0x778 : UInt16) == 0x3AD) = false from rfl, show ((0x778 : UInt16) == 0x3B8) = false from rfl,
      Bool.false_and, Bool.cond_false]
theorem still_hole : Still holeApply := by
  refine ⟨hole_respM, fun x i h _ => ?_, fun x => ?_⟩
  · simp only [holeApply, beq_false_of_ne (moveW_false h).2.2.2.2.2.2, Bool.false_and, Bool.cond_false]
  · rfl

/-- A leaf without entry conditions that only writes cells of the movement. -/
def leafStill (L : Leaf.Spec) : Bool :=
  preOk L [[]] && kept L 0x778 && every fun a => kept L a || moveW a || a == 0x778 || junkB a

theorem leafStill_pre {L : Leaf.Spec} (h : leafStill L = true) {I : Ram → Prop} : LeafPre I L := fun x _ => by
  simp only [leafStill, Bool.and_eq_true, preOk, List.all_cons, List.all_nil, Bool.and_true, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨cs, hcs, hall⟩, _⟩, _⟩ := h
  exact ⟨cs, hcs, fun d hd => by have := hall d hd; simp [Rows.gives] at this⟩

theorem leafStill_keeps {L : Leaf.Spec} (h : leafStill L = true) {ks : List Rows} (ok : stillRows ks = true) :
    LeafKeeps (Inv ks) L := by
  simp only [leafStill, Bool.and_eq_true] at h
  rintro x y ⟨⟨k, hk, hr⟩, hc⟩ _ hfr
  have keep {a : UInt16} (lt : a < 0x800) (w : moveW a = false) (n : a ≠ 0x778) (j : junkB a = false) : y a = x a := by
    refine kept_frame hfr ?_
    have := every_sound h.2 lt
    simpa [w, j, beq_false_of_ne n] using this
  have g := List.all_eq_true.mp ok k hk
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at g
  refine ⟨⟨k, hk, fun d hd => ?_⟩, committed_same (fun a ha => ?_) hc⟩
  · obtain ⟨⟨lt, j⟩, w | ⟨e, _⟩⟩ := g.2 d hd
    · rw [keep lt w.1 w.2 j]; exact hr d hd
    · have := hr d hd
      rw [e] at this ⊢
      rw [kept_frame hfr h.1.2]; exact this
  · have := every_sound buf_still (inBuf_lt ha)
    simp only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at this
    exact keep (inBuf_lt ha) this.1.1 this.1.2 this.2

/-- A program counter where the collision or what follows leaves normal control: the flagpole, the two
pipes, a climb, the pit. And the end of the player's routine. The last is where `Thru.move` ends, `$B15A`: with it in
the list the end is the first visit, so a value proved there can be joined to another segment that ends there
(`Thru.at_first`). -/
def playerAvoid : List UInt16 := [0xAF01, 0xDEFA, 0xDDFC, 0xDE75, 0xDE88, 0xB1B8, 0xB15A]

def zeroR (a : UInt16) : UInt16 × VS := (a, .set [0])
def isR (a : UInt16) (v : UInt8) : UInt16 × VS := (a, .set [v])

/-- What the movement needs of the game's cells. -/
structure Walks (r : Ram) : Prop where
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  size : r 0x70B = 0
  spring : r 0x70E = 0
  dry : r 0x704 = 0
  vertical : r 0x9F + 0x40 < 0x80

section
variable {S : Spec} {r : Ram} {c : Plan.Core} {ks : List Rows}

/-- The movement does not touch the watched cells. -/
def Calm (f : Ram → Ram) : Prop := ∀ x, ∀ a ∈ Seen4, f x a = x a

theorem Calm.out {f : Ram → Ram} (h : Calm f) (watch : Watch S) (out : S.out r = false) : S.out (f r) = false := by
  rw [watch r (f r) (h r)]; exact out

theorem calm_tables :
    tabOk playerAvoid (watched textCI) 0xB0E9 0xF7 0xB12B [[]] = true ∧
    tabOk playerAvoid (watched textMS) 0xB12B 0xF7 0xB33E [[(0x1D, .set [0, 1, 2])]] = true ∧
    tabOk playerAvoid (watched textD0) 0xB33E 0xF5 0xB35A [[isR 0x1D 0, zeroR 0x70B]] = true ∧
    tabOk playerAvoid (watched textD1) 0xB33E 0xF5 0xB376 [[isR 0x1D 1, zeroR 0x70B]] = true ∧
    tabOk playerAvoid (watched textD2) 0xB33E 0xF5 0xB36D [[isR 0x1D 2, zeroR 0x70B]] = true ∧
    tabOk playerAvoid (watched textOG) 0xB35A 0xF5 0xB36C [[]] = true ∧
    tabOk playerAvoid (watched textGR) 0xB36C 0xF5 0xB12E [[]] = true := by native_decide

def slowV : VS := .set ((List.range 0x40 ++ (List.range 0x40).map (· + 0xC0)).map Nat.toUInt8)

theorem calm_tables2 :
    tabOk playerAvoid (watched textJS) 0xB376 0xF5 0xB12E [[zeroR 0x70E, zeroR 0x704, (0x9F, slowV)]] = true ∧
    tabOk playerAvoid (watched textFA) 0xB36D 0xF5 0xB12E [[zeroR 0x70E, (0x9F, slowV)]] = true ∧
    tabOk playerAvoid (watched textC2) 0xB12E 0xF7 0xB14C [[]] = true ∧
    tabOk playerAvoid (watched textSC) 0xB14C 0xF7 0xB14F [[]] = true ∧
    tabOk playerAvoid (watched textR1) 0xB152 0xF7 0xB155 [[]] = true ∧
    (leafFit playerAvoid spec_offs1 && leafStill spec_offs1) = true ∧
    (leafFit playerAvoid spec_bbox && leafStill spec_bbox) = true := by native_decide

/-! ### The watched cells -/

theorem seen4 {p : UInt16 → Prop} (h1 : p 0x75C) (h2 : p 0x75F) (h3 : p 0x770) (h4 : p 0x772) (h5 : p 0x0E) : ∀ a ∈ Seen4, p a := by
  intro a ha
  simp only [Seen4, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem calm_ms : Calm msPreApply := fun x a ha =>
  msPreApply_keep x a (seen4 (p := fun a => msW.contains a = false) (by decide) (by decide) (by decide) (by decide) (by decide) a ha)
theorem calm_js : Calm jumpSwimApply := fun x a ha =>
  jumpSwim_keep x a (seen4 (p := fun a => airW.contains a = false) (by decide) (by decide) (by decide) (by decide) (by decide) a ha)
theorem calm_fa : Calm fallingApply := fun x a ha =>
  falling_keep x a (seen4 (p := fun a => airW.contains a = false) (by decide) (by decide) (by decide) (by decide) (by decide) a ha)
theorem calm_789 : Calm (fun r => Model.Play.Ram.set r 0x789 0x18) := fun x => seen4 rfl rfl rfl rfl rfl
theorem calm_ctrlIn : Calm ctrlInApply := fun x => by
  have : ∀ a : UInt16, (a == 0x6FC) = false → (a == 0x0A) = false → (a == 0x0B) = false → (a == 0x0C) = false →
      ctrlInApply x a = x a := fun a h1 h2 h3 h4 => by simp only [ctrlInApply, h1, h2, h3, h4, Bool.cond_false, Bool.cond_self]
  exact seen4 (this _ rfl rfl rfl rfl) (this _ rfl rfl rfl rfl) (this _ rfl rfl rfl rfl) (this _ rfl rfl rfl rfl) (this _ rfl rfl rfl rfl)
theorem calm_ctrl2 : Calm ctrl2Apply := fun x => seen4 rfl rfl rfl rfl rfl
theorem calm_rel : Calm relApply := fun x => seen4 rfl rfl rfl rfl rfl
theorem calm_hole : Calm holeApply := fun x => seen4 rfl rfl rfl rfl rfl
/-- The cells of the ground movement. -/
def ogCells : List UInt16 := [0x6FF, 0x400, 0x86, 0x6D, 0x705, 0x57, 0x700, 0x33, 0x70C, 0x703, 0x45]

theorem calm_ground : Calm onGroundApply := fun x => by
  have key : ∀ a : UInt16, ogCells.contains a = false → onGroundApply x a = x a := fun a h => by
    simp only [ogCells, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := h
    unfold onGroundApply mphApply fricApply animApply
    simp only [Model.Play.Ram.set, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, ite_false]
    split <;> simp [Model.Play.Ram.set, n5, n6, n8, n9, n10, n11]
  exact seen4 (key _ (by decide)) (key _ (by decide)) (key _ (by decide)) (key _ (by decide)) (key _ (by decide))
set_option maxRecDepth 20000 in
theorem calm_scroll : Calm scrollApply := fun x => by
  refine seen4 ?_ ?_ ?_ ?_ ?_ <;> sym_exec [scrollApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
theorem calm_step : Calm stepRam := fun x a ha => by
  have e : Model.Play.Ram.set x 0x789 0x18 a = x a := calm_789 x a ha
  unfold stepRam
  cases x 0x1D == 0 <;> cases x 0x1D == 1 <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact (calm_fa _ a ha).trans e
  · exact (calm_js _ a ha).trans e
  · exact (calm_ground _ a ha).trans e
  · exact (calm_ground _ a ha).trans e

/-! ### The segments -/

theorem slowV_all : (List.range 256).all (fun n => !(n.toUInt8 + 0x40 < 0x80) || slowV.mem n.toUInt8) = true := by native_decide

theorem slowV_mem {v : UInt8} (h : v + 0x40 < 0x80) : slowV.mem v = true := by
  have := List.all_eq_true.mp slowV_all v.toNat (List.mem_range.mpr v.toNat_lt)
  rw [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at this
  simpa [h] using this

theorem isR_holds {a : UInt16} {v : UInt8} {r : Ram} (h : r a = v) : (isR a v).2.mem (r (isR a v).1) = true := by
  simp [isR, VS.mem, h]

/-- The state of Mario just before his step: what the physics leaves of `Walks`. -/
theorem walks_step {r : Ram} (w : Walks (msPreApply (ctrlInApply r))) (watch : Watch S) (still : stillRows ks = true)
    (out : S.out (msPreApply (ctrlInApply r)) = false) (h : Stage (Inv ks) (msPreApply (ctrlInApply r)) 0xB33E 0xF5 c) :
    Thru S playerAvoid c (Stage (Inv ks) (stepRam (msPreApply (ctrlInApply r))) 0xB12E 0xF7) := by
  generalize msPreApply (ctrlInApply r) = q at *
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := calm_tables
  obtain ⟨u1, u2, -, -, -, -, -⟩ := calm_tables2
  have o1 := calm_789.out watch out
  have k789 := still_789.keeps still
  rcases w.state with e | e | e
  · have eq : stepRam q = onGroundApply (Model.Play.Ram.set q 0x789 0x18) := by simp [stepRam, e]
    rw [eq]
    refine (Thru.free [isR 0x1D 0, zeroR 0x70B] (by
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact isR_holds e
      · exact isR_holds w.size) t3 (done_disp0 k789 q w.size e) watch out h).bind fun _ h => ?_
    refine (Thru.free [] (fun _ hd => absurd hd (by simp)) t6 (done_ground (still_ground.keeps still) _) watch o1 h).bind fun _ h => ?_
    exact Thru.free [] (fun _ hd => absurd hd (by simp)) t7 (done_groundRet (still_id.keeps still) _) watch (calm_ground.out watch o1) h
  · have eq : stepRam q = jumpSwimApply (Model.Play.Ram.set q 0x789 0x18) := by simp [stepRam, e]
    rw [eq]
    refine (Thru.free [isR 0x1D 1, zeroR 0x70B] (by
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact isR_holds e
      · exact isR_holds w.size) t4 (done_disp1 k789 q w.size e) watch out h).bind fun _ h => ?_
    refine Thru.free [zeroR 0x70E, zeroR 0x704, (0x9F, slowV)] (by
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact isR_holds w.spring
      · exact isR_holds w.dry
      · exact slowV_mem w.vertical) u1 (done_jumpSwim (still_js.keeps still) _ ⟨w.spring, w.vertical, w.dry⟩) watch o1 h
  · have eq : stepRam q = fallingApply (Model.Play.Ram.set q 0x789 0x18) := by simp [stepRam, e]
    rw [eq]
    refine (Thru.free [isR 0x1D 2, zeroR 0x70B] (by
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact isR_holds e
      · exact isR_holds w.size) t5 (done_disp2 k789 q w.size e) watch out h).bind fun _ h => ?_
    refine Thru.free [zeroR 0x70E, (0x9F, slowV)] (by
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact isR_holds w.spring
      · exact slowV_mem w.vertical) u2 (done_falling (still_fa.keeps still) _ ⟨w.spring, w.vertical⟩) watch o1 h

/-- **Mario's movement**, from his routine to the collision with the background. -/
theorem Thru.move (w : Walks (msPreApply (ctrlInApply r))) (n3 : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) (watch : Watch S) (still : stillRows ks = true)
    (out : S.out r = false) (h : Stage (Inv ks) r 0xB0E9 0xF7 c) :
    Thru S playerAvoid c (Stage (Inv ks) (moveRam r) 0xB15A 0xF7) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := calm_tables
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := calm_tables2
  have none : ∀ q : Ram, Rows.Holds [] q := fun _ _ hd => absurd hd (by simp)
  have o1 := calm_ctrlIn.out watch out
  have o2 := calm_ms.out watch o1
  have e1 : ctrlInApply r 0x1D = r 0x1D := by
    simp only [ctrlInApply, show ((0x1D : UInt16) == 0x6FC) = false from rfl, show ((0x1D : UInt16) == 0x0A) = false from rfl,
      show ((0x1D : UInt16) == 0x0B) = false from rfl, show ((0x1D : UInt16) == 0x0C) = false from rfl, Bool.cond_false, Bool.cond_self]
  refine (Thru.free [] (none _) t1 (done_ctrlIn (still_ctrlIn.keeps still) r) watch out h).bind fun _ h => ?_
  refine (Thru.free [(0x1D, .set [0, 1, 2])] (by
    intro d hd
    obtain rfl := List.mem_singleton.1 hd
    show (VS.set [0, 1, 2]).mem (ctrlInApply r 0x1D) = true
    rw [e1]; rcases n3 with e | e | e <;> rw [e] <;> rfl) t2
    (done_msPre (still_ms.keeps still) _ (by rw [e1]; rcases n3 with e | e | e <;> rw [e] <;> decide)) watch o1 h).bind fun _ h => ?_
  refine (walks_step w watch still o2 h).bind fun _ h => ?_
  have o3 := calm_step.out watch o2
  refine (Thru.free [] (none _) u3 (done_ctrl2 (still_ctrl2.keeps still) _) watch o3 h).bind fun _ h => ?_
  have o4 := calm_ctrl2.out watch o3
  refine (Thru.free [] (none _) u4 (done_scroll (still_scroll.keeps still) _) watch o4 h).bind fun _ h => ?_
  have o5 := calm_scroll.out watch o4
  simp only [Bool.and_eq_true] at u6 u7
  refine (Thru.leafWith check_offs1 u6.1 (leafStill_pre u6.2) (leafStill_keeps u6.2 still) watch o5 h).bind fun _ h => ?_
  refine (Thru.free [] (none _) u5 (done_rel (still_rel.keeps still) _) watch o5 h).bind fun _ h => ?_
  exact Thru.leafWith check_bbox u7.1 (leafStill_pre u7.2) (leafStill_keeps u7.2 still) watch (calm_rel.out watch o5) h

/-! ### From the mode tree to Mario's routine -/

theorem still_core : Still coreApply := by
  refine ⟨core_respM, fun x i h _ => ?_, fun x => ?_⟩
  · have m := (moveW_false h).1
    have a2 : (i == 0x1FA) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert h; decide
    have a3 : (i == 0x1FB) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert h; decide
    simp only [coreApply, ne_mc (a := 0x6FC) rfl m, a2, a3, Bool.cond_false]
  · rfl

theorem calm_core : Calm coreApply := fun x => seen4 rfl rfl rfl rfl rfl

theorem game_tables :
    tabOk playerAvoid (watched textCore) 0x8175 0xFB 0xB04A [[isR 0x770 1, isR 0x772 3, (0x753, .set [0, 1])]] = true ∧
    tabOk playerAvoid (watched textDisp8) 0xB04A 0xF7 0xB0E9 [[isR 0x0E 8]] = true := by native_decide

set_option maxRecDepth 100000 in
/-- **Into the running game**: from the mode tree's call to Mario's routine in normal control. -/
theorem Thru.toGame (mode : r 0x770 = 1) (task : r 0x772 = 3) (one : r 0x753 = 0) (engine : r 0x0E = 8)
    (watch : Watch S) (still : stillRows ks = true) (out : S.out r = false) (h : Stage (Inv ks) r 0x8175 0xFB c) :
    Thru S playerAvoid c (Stage (Inv ks) (coreApply r) 0xB0E9 0xF7) := by

  have mk : Rows.Holds [isR 0x770 1, isR 0x772 3, (0x753, .set [0, 1])] r := by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact isR_holds mode
    · exact isR_holds task
    · simp [VS.mem, one]
  have seg : StSeg (Inv ks) r 0x8175 0xFB (coreApply r) 0xB04A 0xF7 :=
    fn_stage_frmI core_seg (dom_of_all dom_Core) core_respM (still_core.keeps still) fun x ha _ _ =>
      ⟨(ha 0x770 (by decide)).trans mode, (ha 0x772 (by decide)).trans task, Or.inl ((ha 0x753 (by decide)).trans one)⟩
  refine (Thru.free _ mk game_tables.1 seg watch out h).bind fun _ h => ?_
  have e8 : coreApply r 0x0E = 8 := engine
  exact Thru.free [isR 0x0E 8] (fun d hd => by obtain rfl := List.mem_singleton.1 hd; exact isR_holds e8) game_tables.2
    (done_disp8 (still_id.keeps still) _ e8) watch (calm_core.out watch out) h

#print axioms Thru.move
#print axioms Thru.toGame
end
end Smb.Level
