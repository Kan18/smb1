import Smb.Level.Room.WalkCall

/-!
# Mario's part of a frame in the bonus room, on the cartridge

`moved_collided`: from his routine at `$B0E9` to the instruction behind the background collision, `$B15D`. The run is safe, keeps the
area's memory condition, and moves small Mario by the faithful step `tStepF` of the movement model on the live block buffer. The
search `faith_search_ok` is about this step.

The theorem is for any area with the checks `moveOk` and `collideOk`. That the buffer is the bonus room's (`RoomBuf`) is a hypothesis about
the state.
-/
namespace Smb.Level.Room
open Smb Smb.Plan Smb.Sim Smb.Model.Play Smb.Model.Game Smb.Movement Smb.Level.Play Smb.Sum Smb.Abs
open Smb.Bound Smb.Bound.LaunchMotion Smb.Bound.SurfaceTiming Smb.Bound.RoomPaths Smb.Bound.SpeedPlay
open Smb.Routine.BonusBG (collideF tStepF)
open Smb.Model.Game.BonusCoinLink (tR bufMapOf)
open Smb.Model.Game.BonusFrame (withA collideF_withA)
open Smb.Routine.BonusBufSub (preT)
open Smb.Goal.BonusFaithDP (RoomBuf CoinMono CoinGone)
open RoomContact
set_option maxRecDepth 8000

/-- What the model must say of his place in front of the collision: he is on the screen's page above y = 207, under no brick that he
could bump, and he does not enter the side pipe. -/
structure Free (B : Map) (x : In) (t : T) : Prop where
  page : (preT x t).pos >>> 16 = 0
  yh : (preT x t).yh = 1
  high : (preT x t).s.y < 207
  speed : (preT x t).s.v ≠ 128
  clear : ClearHead B (preT x t)
  fire : (tStepF B x t).evt ≠ 1

section
variable (t : T) (a : UInt8)
private theorem withA_pos : (withA t a).pos = t.pos := rfl
private theorem withA_yh : (withA t a).yh = t.yh := rfl
private theorem withA_y : (withA t a).s.y = t.s.y := rfl
private theorem withA_v : (withA t a).s.v = t.s.v := rfl
private theorem withA_evt : (withA t a).evt = t.evt := rfl
private theorem withA_clear (B : Map) : ClearHead B (withA t a) ↔ ClearHead B t := Iff.rfl
private theorem withA_gone (B B' : Map) : CoinGone B (withA t a) B' ↔ CoinGone B t B' := Iff.rfl
end

private theorem tR_yh (r : Ram) : (tR r).yh = r 0xB5 := rfl
private theorem tR_y (r : Ram) : (tR r).s.y = r 0xCE := rfl
private theorem tR_v (r : Ram) : (tR r).s.v = r 0x57 := rfl

/-- He is small and the first player is on. -/
structure Small (r : Ram) : Prop where
  size : r 0x754 = 1
  player : r 0x753 = 0

private theorem page_of {r : Ram} (h : (tR r).pos >>> 16 = 0) : r 0x6D = 0 := by
  simp only [tR] at h
  generalize r 0x6D = a at *; generalize r 0x86 = b at *; generalize r 0x400 = c at *
  bv_decide

/-- What the area's table must say for the collision. The second VRAM buffer is empty in front of it (`$340`): a coin is taken off the screen
through that buffer. -/
def _root_.Smb.Level.Play.Area.collideOk (A : Area) (hints : String) (w : List (UInt16 × UInt16)) : Bool :=
  A.stretchOk hints 0xB15A 0xB15D 0xF7 [(0x0E, .set [8]), (0x340, .set [0]), (0x754, .set [1])] w &&
    isZero (gAt A.G 0x704) && isZero (gAt A.G 0x70E) && isZero (gAt A.G 0x716) && !(gAt A.G 0x74E).mem 0 &&
    (gAt A.G 0x300).sub (.set ((List.range 0xE1).map Nat.toUInt8))

/-- How his part of the frame ends: `a` is the RAM at `$B0E9`, `x` the input and `t` his state at the start of the frame. -/
structure Walked (a : Ram) (x : In) (t : T) (d : Ram) : Prop where
  pose : tR d = withA (tStepF (bufMapOf a) x t) t.s.prevA
  mono : CoinMono (bufMapOf d) (bufMapOf a)
  gone : CoinGone (bufMapOf a) (preT x t) (bufMapOf d)
  pad : d 0x0A &&& 0x80 = heldA x
  /-- Only coins are gone from the block buffer. -/
  sub : Routine.BonusMapKeep.CoinSub (bufMapOf d) (bufMapOf a)
  engine : d 0x0E = 8
  small : Small d
  /-- He is still on the screen. -/
  high : d 0xB5 = 1
  kept : ∀ i ∈ Call.callerCells, i < 0x800 → inRanges moveRanges i = false → d i = a i

attribute [local irreducible] preT collideF withA tR bufMapOf

/-- **His part of a frame.** -/
theorem moved_collided {A : Area} {hints hints' : String} {w : List (UInt16 × UInt16)} (hl : A.limitsOk = true) (hm : A.moveOk hints = true)
    (hp : A.collideOk hints' w = true) {c : Plan.Core} (h : At 0xB0E9 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h8 : c.p.ram 0x0E = 8)
    (hs : FrameOk 0xF7 c.p.ram) (m : A.Mem c.p.ram) (ctl : Controls c.p.ram) (sm : Small c.p.ram)
    (empty : c.p.ram 0x340 = 0) (room : RoomBuf (bufMapOf c.p.ram))
    {t : T} (timed : tR c.p.ram = terrainTimers t) (free : Free (bufMapOf c.p.ram) (input c.p.ram) t) :
    Thru A.spec V c fun d => At 0xB15D 0xF7 d ∧ d.p.regs.p &&& 0x3C = 0x24 ∧ A.Mem d.p.ram ∧
      (∀ i, i < 0x800 → inRanges moveRanges i = false → inRanges w i = false → d.p.ram i = c.p.ram i) ∧
      Walked c.p.ram (input c.p.ram) t d.p.ram := by
  simp only [Area.collideOk, Bool.and_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨⟨⟨⟨⟨table, z704⟩, z70E⟩, z716⟩, z74E⟩, z300⟩ := hp
  refine (Area.move hl hm h hf h8 hs m).bind ?_
  rintro b ⟨q, st⟩
  obtain ⟨pose, map, pad⟩ := Stepped.pre st ctl h8 timed
  have keep {i : UInt16} (lt : i < 0x800) (no : inRanges moveRanges i = false) : b.p.ram i = c.p.ram i := q.same i lt no
  have e8 : b.p.ram 0x0E = 8 := (keep (by decide) (by decide)).trans h8
  have size : b.p.ram 0x754 = 1 := (keep (by decide) (by decide)).trans sm.size
  have two : b.p.ram 0x340 = 0 := (keep (by decide) (by decide)).trans empty
  have crouch : b.p.ram 0x714 = 0 := by
    have ag := st.agree (Controls.steady ctl h8)
    rw [moveRam_probe] at ag
    rw [ag 0x714 (by decide)]
    exact probe_small sm.size
  have cell (i : UInt16) : (gAt A.G i).mem (b.p.ram i) = true := q.mem.glob i
  have site : Site b.p.ram := by
    refine ⟨⟨zero_mem z716 (cell _), e8, zero_mem z704 (cell _), size, crouch, ?_, ?_, ?_, ?_,
      (keep (by decide) (by decide)).trans sm.player, ?_⟩, zero_mem z70E (cell _), ?_, by rw [map]; exact room, ?_⟩
    · exact page_of (by rw [pose, withA_pos]; exact free.page)
    · rw [← tR_yh b.p.ram, pose, withA_yh]; exact free.yh
    · rw [← tR_y b.p.ram, pose, withA_y]; exact free.high
    · intro e
      have := cell 0x74E
      rw [e, z74E] at this; cases this
    · have := VS.sub_sound z300 (cell 0x300)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at this
      obtain ⟨n, hn, e⟩ := this
      rw [← e, UInt8.le_iff_toNat_le]
      show n % 256 ≤ 0xE0
      omega
    · rw [← tR_v b.p.ram, pose, withA_v]; exact free.speed
    · rw [map, pose, withA_clear]; exact free.clear
  have nf : (collideF (bufMapOf b.p.ram) (input c.p.ram).down (tR b.p.ram)).evt ≠ 1 := by
    rw [map, pose, collideF_withA, withA_evt]; exact free.fire
  have irq : (b.p.regs.p &&& 4 == 0) = false := by simpa using q.here.i
  have tab := Area.stretch table q.here q.flags (fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e8, size, two]) q.mem
  have ret : Returned b.p.ram (input c.p.ram).down ((CPU.runTo (σ := Plain) 0xB15D 2000).run b.p).2 := by
    have code : Cartridge b.p.prg := q.here.code
    have r := call code site nf b.p.regs.a b.p.regs.x b.p.regs.y b.p.regs.p b.p.cyc irq
    have e : b.p = ⟨⟨0xB15A, b.p.regs.a, b.p.regs.x, b.p.regs.y, 0xF7, b.p.regs.p⟩, b.p.ram, b.p.prg, b.p.cyc, false⟩ := by
      have e1 := q.here.pc; have e2 := q.here.sp; have e3 := q.here.bad
      generalize b.p = p at e1 e2 e3
      obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _, _⟩ := p
      simp only at e1 e2 e3; subst e1 e2 e3; rfl
    rw [e]; exact r
  have val := tab.value (b := 0xB15D) List.mem_cons_self (fun _ a => a.here.pc) ⟨_, rfl, ret.pc, ret.bad, ret⟩
  refine (val.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro d ⟨a, z⟩
  have k {i : UInt16} (hi : i ∈ Call.callerCells) : d.p.ram i = b.p.ram i := z.kept i hi
  refine ⟨a.here, a.flags, a.mem, fun i lt n1 n2 => (a.same i lt n2).trans (keep lt n1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hi lt n1 => (k hi).trans (keep lt n1)⟩
  · rw [z.coll.motion, map, pose, collideF_withA]; rfl
  · have := z.coll.mono; rwa [map] at this
  · have := z.coll.gone; rw [map, pose, withA_gone] at this; exact this
  · rw [k (by decide)]; exact pad
  · have := z.sub; rwa [map] at this
  · exact (k (by decide)).trans e8
  · exact ⟨(k (by decide)).trans size, (k (by decide)).trans ((keep (by decide) (by decide)).trans sm.player)⟩
  · refine (k (by decide)).trans ?_
    rw [← tR_yh b.p.ram, pose, withA_yh]; exact free.yh

#print axioms moved_collided
end Smb.Level.Room
