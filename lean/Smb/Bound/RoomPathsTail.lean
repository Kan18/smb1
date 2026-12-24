import Smb.Bound.RoomPathsMotion
import Smb.Model.Play.GameTimer

/-! Inversion of the actual engine tail, including both empty enemy outcomes,
both flag choices and live clock ticks. Based on the current SurfaceNormal
decomposition, in the reverse direction and with the full room projection. -/
namespace Smb.Bound.RoomPaths
open Smb Smb.Plan Smb.Model.Play Smb.Model.Game Smb.Sim Smb.Movement
open Smb.Model.Game.BonusCoinLink (tR bufMapOf bufMapOf_congr)
open Smb.Model.Game.BonusFrame (withA)
set_option maxRecDepth 8000

def aux : List UInt16 := [0x1B,0x71F,0x73D,0x79F,0x7F8,0x7F9,0x7FA,0x756]
def Before (r s : Ram) := ∀ i ∈ keys ++ aux, s i = r i

theorem Before.trans {r s t} (h : Before r s) (k : Before s t) : Before r t :=
  fun i hi => (k i hi).trans (h i hi)
theorem Before.keeps {r s} (h : Before r s) : Keeps r s :=
  fun i hi => h i (List.mem_append_left _ hi)

private def untouched (i : UInt16) :=
  !gfxW.contains i && !([0x3C4,0x3AD,0x3B8,0x41C,0x750,0x751] : List UInt16).contains i

private theorem untouched_all : (keys ++ aux).all untouched = true := by native_decide

theorem before_steps (r : Ram) (v : UInt8) :
    Before r (holeApply r) ∧ Before r (Exec.Play.withPair r (Exec.Play.pairOf r)) ∧
    Before r ((gfxApply (relApply r)).set 0x41C v) := by
  have h (i : UInt16) (hi : i ∈ keys ++ aux) := List.all_eq_true.mp untouched_all i hi
  refine ⟨?_,?_,?_⟩ <;> intro i hi <;> have t := h i hi <;>
    simp only [untouched,Bool.and_eq_true,Bool.not_eq_true',List.contains_cons,List.contains_nil,
      Bool.or_eq_false_iff,beq_eq_false_iff_ne] at t <;>
    obtain ⟨gfx,a,b,c,d,e,f,_⟩ := t
  · simp [holeApply,a]
  · simp [Exec.Play.withPair,e,f]
  · rw [Ram.set_ne _ _ d,gfxApply_keep _ gfx]
    simp [relApply,b,c]

structure Idle (r : Ram) : Prop where
  flag : Exec.Play.flagHere r = false
  clock : ¬ clockZero r
  star : starNarrow r = true
  parser : engIdle r = true

theorem Idle.transfer {r s : Ram} (h : Idle r) (k : Before r s) : Idle s := by
  have read (i : UInt16) (hi : i ∈ aux) : s i = r i := k i (List.mem_append_right _ hi)
  constructor
  · rw [Exec.Play.flagHere,read 0x1B (by decide)]; exact h.flag
  · rw [clockZero,read 0x7F8 (by decide),read 0x7F9 (by decide),read 0x7FA (by decide)]
    exact h.clock
  · rw [starNarrow,read 0x79F (by decide)]; exact h.star
  · rw [engIdle,read 0x71F (by decide),read 0x73D (by decide)]; exact h.parser

def latch (r : Ram) := r.set 0x0D (r 0x0A)

theorem latch_obs (r : Ram) :
    tR (latch r) = withA (tR r) (r 0x0A &&& 0x80) ∧ bufMapOf (latch r) = bufMapOf r := by
  refine ⟨rfl,bufMapOf_congr ?_⟩
  intro i lo _
  exact Ram.set_ne _ _ (by intro eq; subst i; contradiction)

private theorem idle_end (w : WideRows) (slot coin : Bool) {r s : Ram}
    (k : Keeps r s) (h : Idle s) :
    let F := w.gameFns slot coin
    Keeps (latch r) (F.d.engEnd (F.d.star (F.d.gameTimer s))) := by
  let F := w.gameFns slot coin
  let t := F.d.gameTimer s
  have clock : t = s ∨ t = gameTimerApply s := by
    change (if gtIdle s then s else if clockZero s then _ else gameTimerApply s) = s ∨ _
    by_cases g : gtIdle s
    · exact Or.inl (ite_eq_left g)
    · right; simp only [t,F,WideRows.gameFns,WideRows.handler,Fns0W.full,Fns0.full,g,h.clock,ite_false]
  have tick (i : UInt16) (hi : i ≠ 0x787 ∧ i ≠ 0x7F8 ∧ i ≠ 0x7F9 ∧ i ≠ 0x7FA) :
      t i = s i := by
    rcases clock with e|e
    · rw [e]
    · rw [e]; exact gameTimerApply_keep _ hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have star : starNarrow t = true := by rw [starNarrow,tick _ (by decide)]; exact h.star
  have parser : engIdle t = true := by rw [engIdle,tick 0x71F (by decide),tick 0x73D (by decide)]; exact h.parser
  have se : F.d.star t = t := ite_eq_left star
  have en : F.d.engEnd t = engIdleApply t := ite_eq_left parser
  change Keeps (latch r) (F.d.engEnd (F.d.star t))
  rw [se,en]
  have ck : keys.all (fun i => !([0x787,0x7F8,0x7F9,0x7FA,0x0C] : List UInt16).contains i) = true := by native_decide
  intro i hi
  have avoid := List.all_eq_true.mp ck i hi
  simp only [Bool.not_eq_true',List.contains_cons,List.contains_nil,
    Bool.or_eq_false_iff,beq_eq_false_iff_ne] at avoid
  obtain ⟨a,b,c,d,e,_⟩ := avoid
  simp [engIdleApply,latch,Ram.set,e,tick i ⟨a,b,c,d⟩,tick 0x0A (by decide),k i hi,k 0x0A (by decide)]

/-- The model always adds two loop outcomes. Only *additional* outcomes
of the two callbacks need a frame condition. -/
def Extra (w : WideRows) (e : Ext) (r : Ram) : Prop :=
  ∀ o ∈ w.rom.load e r ++ w.rom.enemies e r, Before r o.1 ∧
    blockMTT o.2 = true ∧ blockObjT o.2 = true

structure Tail (w : WideRows) (e : Ext) (r : Ram) : Prop where
  near : holeNear r = true
  fire : fireNarrow r = true
  idle : Idle r
  mt : blockMTT e = true
  obj : blockObjT e = true
  extra : Extra w e (holeApply r)

theorem tail_keeps {w : WideRows} {e : Ext} {r : Ram} (slot coin : Bool)
    (play : inPlay r = true) (h : Tail w e r) {o : Ram × Ext}
    (mem : o ∈ tailEngW (w.gameFns slot coin) ((w.gameFns slot coin).d.hole r,e)) :
    Keeps (latch r) o.1 := by
  let F := w.gameFns slot coin
  let u := holeApply r
  have hu : Before r u := (before_steps r 0).1
  have he : F.d.hole r = u := ite_eq_left h.near
  have task : 3 ≤ u 0x772 := by
    rw [hu.keeps _ (by decide),(show r 0x772 = 3 from (beq_iff_eq.mp (Bool.and_eq_true_iff.mp play).2))]
    decide
  have narrow : fireNarrow u = true := by
    rw [fireNarrow,hu 0x756 (List.mem_append_right _ (by decide))]; exact h.fire
  change o ∈ tailEngW F (F.d.hole r,e) at mem
  rw [he] at mem
  have fire : F.fireball e u = [(u,e)] := ite_eq_left narrow
  simp only [tailEngW,ite_eq_left task,fire,List.flatMap_singleton] at mem
  change o ∈ engineOutW F e u at mem
  obtain ⟨⟨s,z⟩,enemy,rest⟩ := List.mem_flatMap.mp mem
  have step : Before u s ∧ blockMTT z = true ∧ blockObjT z = true := by
    change (s,z) ∈ loopOuts e u ++ w.rom.load e u ++ w.rom.enemies e u at enemy
    rw [List.append_assoc] at enemy
    rcases List.mem_append.mp enemy with l|l
    · simp only [loopOuts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at l
      rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨fun _ _ => rfl,h.mt,h.obj⟩
      · exact ⟨(before_steps _ 0).2.1,h.mt,h.obj⟩
    · exact h.extra _ l
  let p := gfxApply (relApply s)
  have mt : F.blockMT z p = [(p,z)] := ite_eq_left step.2.1
  have ob : F.blockObj z p = [(p,z)] := ite_eq_left step.2.2
  obtain ⟨m,hm,b⟩ := List.mem_flatMap.mp rest
  change m ∈ F.blockMT z p at hm
  rw [mt,List.mem_singleton] at hm
  subst m
  obtain ⟨x,hx,f⟩ := List.mem_flatMap.mp b
  change x ∈ F.blockObj z p at hx
  rw [ob,List.mem_singleton] at hx
  subst x
  obtain ⟨y,hy,last⟩ := List.mem_flatMap.mp f
  change y ∈ [(w.rom.d.full.flag (p.set 0x41C 0),z),(w.rom.d.full.flag (p.set 0x41C 1),z)] at hy
  have both (v : UInt8) : Before r (p.set 0x41C v) :=
    (hu.trans step.1).trans (before_steps s v).2.2
  have flag (v : UInt8) : w.rom.d.full.flag (p.set 0x41C v) = p.set 0x41C v := by
    simp only [Fns0.full,(h.idle.transfer (both v)).flag,Bool.false_eq_true,ite_false]
  rw [flag,flag] at hy
  simp only [List.mem_singleton] at last
  subst o
  rcases List.mem_cons.mp hy with rfl|hy
  · exact idle_end w slot coin (both 0).keeps (h.idle.transfer (both 0))
  · rw [List.mem_singleton] at hy; subst y
    exact idle_end w slot coin (both 1).keeps (h.idle.transfer (both 1))

#print axioms tail_keeps
end Smb.Bound.RoomPaths
