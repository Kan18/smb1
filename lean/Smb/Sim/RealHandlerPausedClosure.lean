import Smb.Sim.RealHandlerPausedOk
import Smb.Sim.Leaf.PausedOkCost
import Smb.Sim.Leaf.PausedOkSound

namespace Smb.Sim.RealHandler.Paused
open Smb.Plan Smb.Sim.Leaf Smb.Sim.Leaf.Ok

private def staticInputs : List UInt16 :=
  (cells_base ++ cells_active).filter fun a => !([0x300,0x340,0x773,0x779] : List UInt16).contains a

private theorem static_check : staticInputs.all frozen = true := by native_decide

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private theorem limits {x : Ram} (buf : Smb.Committed.Committed 52 33 x) :
    Ok.rd x 768 ≤ 52 ∧ Ok.rd x 832 ≤ 33 := by
  obtain ⟨⟨_,l1⟩,n,_,l2,counter⟩ := buf
  change (x 0x300).toNat ≤ (52 : Int) ∧ (x 0x340).toNat ≤ (33 : Int)
  rcases counter with zero|eq
  · rw [zero]; exact ⟨by omega,by decide⟩
  · rw [← eq] at l2; exact ⟨by omega,by omega⟩

private theorem ctrlBits (v : UInt8) (hv : v &&& 0xB8 = 0x10) :
    (band (v.toNat : Int) 16 != 0 && band (v.toNat : Int) 168 == 0) = true :=
  OkInv.u8_all (P := fun v => v &&& 0xB8 = 0x10 →
    (band (v.toNat : Int) 16 != 0 && band (v.toNat : Int) 168 == 0) = true) (by native_decide) v hv

private theorem base_active {dp src x} (start : OkRam dp src) (h : Ready src x) :
    c_base x = true ∧ c_active x = true := by
  have initial : c_base src = true ∧ c_active src = true := by
    simp only [OkRam,okRamB,Bool.and_eq_true] at start; simp only [start,and_self]
  have f : ∀ a ∈ staticInputs, x a = src a := fun a ha =>
    h.1.frame a (List.all_eq_true.mp static_check a ha)
  obtain ⟨l1,l2⟩ := limits h.2.1
  have sel : Ok.rd x 1907 ≤ 18 := by
    change ((x 0x773).toNat : Int) ≤ 18
    rcases h.2.2 with a|a <;> rw [a] <;> decide
  have mask : ([(0:Int),6,24,30].contains (Ok.rd x 1913)) = true := by
    change ([(0:Int),6,24,30].contains ((x 0x779).toNat : Int)) = true
    rcases ((ctl_P_iff _).mp h.1.ctrl).2 with a|a|a <;> rw [a] <;> decide
  have l2' : Ok.rd x 832 ≤ 144 := by omega
  obtain ⟨b,act⟩ := initial
  -- The finite ranges are precisely those in the generated clause congruences.
  simp only [c_base,c_active,d_mo,d_tk,d_play,d_demo,d_area,kAREA,ptrsE,lev,
    allR,List.range,List.range.loop,List.all_cons,List.all_nil,Int.reduceSub,Int.reduceToNat] at b act ⊢
  simp (disch := decide) only [rd_congr f,sel,l1,l2,l2',mask,decide_true,Bool.and_true]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at b act ⊢
  grind

private theorem byRead {src x} (h : Keep src x) {f : Ram → Bool} {cs : List UInt16}
    (congr : ∀ {r s : Ram}, (∀ a ∈ cs,r a = s a) → f r = f s)
    (check : cs.all frozen = true) : f x = f src :=
  congr fun a ha => h.frame a (List.all_eq_true.mp check a ha)

/-- At a real paused successor every generated entry RAM clause except the
relational sound invariant already follows from the actual path. -/
theorem ram_iff_sound {dp src x} (start : OkRam dp src) (hold : Hold src) (h : Ready src x)
    (status : x 0x776 = src 0x776) : OkRam dp x ↔ c_sound x = true := by
  constructor
  · intro ok
    simp only [OkRam,okRamB,Bool.and_eq_true] at ok
    simp only [ok]
  intro sound
  apply (ram_iff_touched start hold h status).mpr
  have play := (OkInv.play_of (play_of_keep hold h.1)).1
  obtain ⟨cost,buf,allbuf,len⟩ := play_buffer_clauses play h.2.2 h.2.1
  obtain ⟨base,active⟩ := base_active start h
  have ctrl := (ctl_P_iff _).mp h.1.ctrl
  have bits : c_ctrl778 x = true := ctrlBits _ ctrl.1
  have goodMask : c_mask779 x = true := by
    change ([(0:Int),6,30].contains ((x 0x779).toNat : Int)) = true
    rcases ctrl.2 with a|a|a <;> rw [a] <;> decide
  have mode : d_mo x = 1 := (OkInv.play_of (play_of_keep hold h.1)).2.2
  have gov : c_gameOver x = true := by simp [c_gameOver,mode]
  have selectors : c_uploadSel x = true ∧ c_titleCopyAt x = true ∧ c_uploadMode x = true := by
    rcases h.2.2 with a|a
    all_goals have rdSel : Ok.rd x 1907 = ((x 0x773).toNat : Int) := rfl
    all_goals simp [c_uploadSel,c_titleCopyAt,c_uploadMode,d_titleCopy,rdSel,a]
  have sb := soundBytes_of_post (x := x) (y := x) h.1.sound
  have sprite := byRead h.1 c_sprite0_congr (by native_decide)
  have setup := byRead h.1 c_setup_congr (by native_decide)
  have shuffle := byRead h.1 c_shuffle_congr (by native_decide)
  simp only [OkRam,okRamB,Bool.and_eq_true] at start
  simp only [clausesHold,touchedPaused,List.all_cons,List.all_nil,Bool.and_true,
    goodMask,gov,base,active,sound,selectors.1,cost,sprite,setup,shuffle,bits,buf,selectors.2.2,
    sb,allbuf,selectors.2.1,len,start]

end Smb.Sim.RealHandler.Paused
