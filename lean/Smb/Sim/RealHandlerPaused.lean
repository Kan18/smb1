import Smb.Sim.RealHandlerPausedClosure

/-!
# Paused normal play with a nonzero debounce timer

`handler` starts from the certified physical entry and the game's description
of it. Every clean inside prefix is regular and fault-free. For every clean
first return, `HandlerResult.returned` supplies an actual game edge of cost
one and the next-entry facts. The precise leaf domains force a returning run
through the tail, even when the final control byte is unspecified.

The remaining entry RAM condition in the general case is `c_sound`.
`handler_audio` closes it for the paused latch with empty effect and queue.
An arbitrary device may leave the sprite poll waiting; the prefix result also
applies to those runs. The paused route uses `timed_stage`
and never consumes a gameplay row from `SegsW`.
-/
namespace Smb.Sim.RealHandler.Paused
open Smb.Plan Smb.Hardware Smb.Model.Play Smb.Model.Game Smb.Sim.Leaf

/-- Hardware and buffer readiness, physical RAM facts, and a canonical game
edge. The debounce byte can drop to zero on this run. -/
structure Successor (w : WideRows) (g : Game) (src : Ram) (c : Plan.Core) : Prop where
  edge : ∃ b g', Abs c g' ∧ Outcome.next g' 1 ∈ relStep w g b
  ready : Ready src c.p.ram
  entryRegs : Ok.okEntryB (Ok.entryRegsOf c) c.p.ram = true
  saved : ChainCase.SavedFrame c.p.ram
  active : inPlay c.p.ram = true
  status : c.p.ram 0x776 = src 0x776
  countdown : c.p.ram 0x777 = src 0x777 - 1
  stable : Ok.clausesHold Ok.stablePaused c.p.ram = true
  ok_iff : Ok.HandlerEntryOk c ↔ Ok.c_sound c.p.ram = true

/-- The same paused case applies again while at least two debounce ticks
remained on entry. At one tick the successor still has its pause bit set. -/
theorem Successor.hold_again {w g src c} (next : Successor w g src c)
    (start : Hold src) (more : src 0x777 ≠ 1) : Hold c.p.ram := by
  have play := next.active
  simp only [inPlay,Bool.and_eq_true,beq_iff_eq] at play
  refine ⟨play.1,play.2,?_,?_⟩
  · simpa only [paused,next.status] using start.2.2.1
  · rw [next.countdown]
    have nz (b : UInt8) (h : b ≠ 1) : b-1 ≠ 0 := by bv_decide
    exact nz _ more

private theorem next_of_tail {δ} [Device δ] (z : Mach δ) {c : Plan.Core} {g} (w : WideRows)
    (ok : Ok.HandlerEntryOk c) (abs : Abs c g) (h : Hold c.p.ram) (out : Tail c.p.ram z.core) :
    z.Done 5 ∧ Successor w g c.p.ram (enterCore (Mach.run 5 z).core) := by
  obtain ⟨j,k,st⟩ := out
  let src := c.p.ram
  let p := afterPause src j k
  let o : Ram × Ext := (timersApply p,g.ext)
  have hp : paused p = true := stays j k h
  have mem : o ∈ playStepW w.handler.full j k g.ext src := by
    change (_,_) ∈ tailOutW _ _ (timersApply p)
    simp [tailOutW,timers_pause hp]
  obtain ⟨er,saved⟩ := ext_saved st.inv.1 abs.2 ok.saved
  have model := paused_wide_next (w := w) abs.1 j k hp mem
  obtain ⟨done,sp,pc,sp',bad,code,ram,ready,agree,saved'⟩ := ChainCase.tail_next z st saved
  let next := enterCore (Mach.run 5 z).core
  have status : next.p.ram 0x776 = src 0x776 := by
    rw [agree 0x776 (by decide),timersApply_out _ 0x776 (by decide)]
    simp [src,afterPause,pauseSt,pauseApply,pauseOn,Ram.set,h.1,h.2.1,h.2.2.2]
  have edge : Abs next ⟨canon o.1,g.ext⟩ := ⟨(canon_of_agreeM agree).symm,ram.symm ▸ er⟩
  have ergs : Ok.okEntryB (Ok.entryRegsOf next) next.p.ram = true := by
    obtain ⟨_,_,_,_,ent,sav⟩ := (close_out (F := w.handler.full) (Inv := fun _ => Ready src)
      (t := z) (e := g.ext) (r := src) ⟨j,k,o,mem,st⟩ saved).2
    exact okEntry ent sav
  refine ⟨done,⟨⟨activeByte (toRam g) j k,⟨canon o.1,g.ext⟩,edge,?_⟩,ready,ergs,saved',
    play_of_keep h ready.1,status,(agree 0x777 (by decide)).trans (debounce_next h j k),
    stable_of_keep ok.ok.2 ready.1 status,?_⟩⟩
  · simpa only [canonicalOutcome,abs.cost_eq,show cost src = 1 by simp [cost,h.2.1],o,src] using model
  · have eq := ram_iff_sound ok.ok.2 h ready status
    exact ⟨fun n => eq.mp n.ok.2,fun rem => ⟨code,bad,⟨ergs,eq.mpr rem⟩,saved'⟩⟩

structure HandlerResult {δ} [Device δ] (t : Mach δ) (w : WideRows) (g : Game) extends
    Result t (Successor w g t.p.ram) where
  returned : ∀ k, t.Done k → t.Clean k → Successor w g t.p.ram (enterCore (Mach.run k t).core)

theorem handler {δ} [Device δ] (t : Mach δ) (w : WideRows) {g} (ok : Ok.HandlerEntryOk t.core)
    (hg : Abs t.core g) (hold : Hold t.p.ram) :
    HandlerResult t w g := by
  have play : inPlay t.p.ram = true := by simp [inPlay,hold.1,hold.2.1]
  have entry := entryOfOk ok play
  have five := EntryPrologue.prefix (I := Shell t.p.ram (E₀ 52 33)) t entry.code entry.pc entry.sp entry.bad
    entry.i entry.inv.2.2.2 entry.agree entry.inv
  have pre := phasePrefix five
  obtain ⟨run,pass⟩ := bodyBoth hold hg.2 ok.saved
  have close (m : Nat) (_ : TailVisit t m) (q : Tail t.p.ram (Mach.run m t).core) :=
    next_of_tail (Mach.run m t) w ok hg hold q
  have result : Result t (Successor w g t.p.ram) := by
    refine ⟨regular pre run ?_,fun m hin cl first hit => completed pre run m hin cl first hit close,
      fun k d cl on => completed_on pre run ?_ k d cl on close⟩
    · rintro m _ ⟨j,k,st⟩
      exact ⟨tailPre st (ext_saved st.inv.1 hg.2 ok.saved).2,st.here.code⟩
    · have off : (Mach.run 5 t).ctrl &&& 0x80 = 0 := five.stage.here.nmiOff
      simp [nmiOn,off]
  refine ⟨result,?_⟩
  intro k dk clean
  have hk : 5 ≤ k := Nat.le_of_not_lt (fun short => (pre.before k short).2 dk.2)
  obtain ⟨m,hm,j,p,st⟩ := pass δ (Mach.run 5 t) five.stage (k-5) (done_suffix dk hk)
  have hit : ∃ i ≤ k, pcAt t i = 0x8178 :=
    ⟨5+m,by omega,by rw [pcAt_add]; exact st.here.pc⟩
  obtain ⟨i,hi,atTail,first⟩ := Smb.Slice.first_hit k hit
  obtain ⟨other,out⟩ := result.firstTail i (fun j hj => dk.1 j (by omega))
    (fun j hj => clean j (by omega)) first atTail
  rcases Nat.lt_trichotomy k (i+5) with lt|eq|gt
  · exact (other.1 k lt dk.2).elim
  · rw [eq]; exact out
  · exact (dk.1 _ gt other.2).elim

/-- Full certified next-entry closure for the paused audio latch with empty
effect and queue. Only the initial latch is assumed; its preservation is
proved along the same arbitrary-device run. -/
theorem handler_audio {δ} [Device δ] (t : Mach δ) (w : WideRows) {g}
    (ok : Ok.HandlerEntryOk t.core) (hg : Abs t.core g) (hold : Hold t.p.ram)
    (audio : Ok.PausedAudio t.p.ram) (k : Nat) (done : t.Done k) (clean : t.Clean k) :
    let c := enterCore (Mach.run k t).core
    (Mach.run k t).p.bad = false ∧ RegPc δ t k ∧ Ok.HandlerEntryOk c ∧
      Ok.PausedAudio c.p.ram ∧ Successor w g t.p.ram c := by
  have res := handler t w ok hg hold
  have next := res.returned k done clean
  obtain ⟨sound,guard⟩ := next.ready.1.audio audio
  have startSound : Ok.c_sound t.p.ram = true := by
    change Ok.c_sound t.core.p.ram = true
    have h := ok.ok.2
    simp only [Ok.OkRam,Ok.okRamB,Bool.and_eq_true] at h
    simp only [h]
  exact ⟨(res.prefixSafe k done.1 clean).1,(res.prefixSafe k done.1 clean).2,
    next.ok_iff.mpr (sound.trans startSound),guard,next⟩

#print axioms handler_audio
#print axioms handler
end Smb.Sim.RealHandler.Paused
