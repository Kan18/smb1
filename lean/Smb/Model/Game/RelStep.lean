import Smb.Model.Game.EntryRelHandover
import Smb.Plan.RelModel

/-! # The game relation over the wide ROM step

One input byte names the active player's saved joypad byte (ROM bit order).
On player two's turn the model also chooses the Start bit of player one.
The four head-hit alternatives supply the slot parity and the coin-brick
condition at the collision site. These bytes are absent from canonical RAM.
-/
namespace Smb.Model.Game
open Smb.Plan Smb.Model.Play Smb.Sim

/-- The remaining ROM rows, including the off-row enemy and load outcomes,
and the castle parser's decision to create the star flag. -/
structure WideRows where
  rom : Fns0O Ext
  fireball : Ext → Ram → List (Ram × Ext)
  star : Ram → Ram
  starLoad : Ram → Bool

def WideRows.handler (w : WideRows) : Fns0W Ext where
  o := w.rom
  fireballW := w.fireball
  starW := w.star
  blockMTW := blockMT
  blockObjW := blockObj
  blockMTT := blockMTT
  blockObjT := blockObjT
  ctrlE := ctrlE w.rom.d.full.bgc
  engEndE := engEndE w.starLoad

/-- Reconstruct only the two observations used by the head-hit updater.
The background-collision result was computed from its original input. -/
def hitInputs (r : Ram) (second coin : Bool) : Ram :=
  ((r.set 0x3EE (if second then 1 else 0)).set 0x6BC (if coin then 0 else 1)).set 0x79D 0

def WideRows.gameFns (w : WideRows) (second coin : Bool) : FnsW Ext :=
  let f := w.handler.full
  { f with
    ctrlE := fun e r => ctrlE (fun _ => f.d.bgc r) e (hitInputs r second coin)
    flag := flagO f.d.flag }

/-- The game exit guard at entry, including the prefix of length zero. -/
def exitReady (r : Ram) (p : Ram) : Bool :=
  leftRam r || (r 0x770 == 1 && r 0x772 == 3 && r 0x0E == 5 && r 0x746 == 5 && !paused p)

def afterPause (r : Ram) (j₁ j₂ : UInt8) : Ram := pauseSt ((r.set 0x6FC j₁).set 0x6FD j₂)

def hitChoices : List (Bool × Bool) := [(false,false), (false,true), (true,false), (true,true)]

def canonicalOutcome (charge : Nat) (o : Ram × Ext) : Outcome Game :=
  .next ⟨canon o.1, o.2⟩ charge

def pairStep (w : WideRows) (g : Game) (j₁ j₂ : UInt8) : List (Outcome Game) :=
  let r := toRam g
  let p := afterPause r j₁ j₂
  let exits := if exitReady r p then [.exit] else []
  exits ++ hitChoices.flatMap fun (slot,coin) =>
    (playStepW (w.gameFns slot coin) j₁ j₂ (timersE g.ext p) r).map (canonicalOutcome (cost r))

def relStep (w : WideRows) (g : Game) (b : UInt8) : List (Outcome Game) :=
  (pads (toRam g) b).flatMap fun (j₁,j₂) => pairStep w g j₁ j₂

def relModel (w : WideRows) (ok : Plan.Core → Prop) : RelModel where
  Game := Game
  Abs := Abs
  Init := Init
  Ok := ok
  step := relStep w

theorem wide_next_mem {w : WideRows} {g : Game} {b j₁ j₂ : UInt8} {o : Ram × Ext}
    (hp : (j₁,j₂) ∈ pads (toRam g) b) (slot coin : Bool)
    (ho : o ∈ playStepW (w.gameFns slot coin) j₁ j₂ (timersE g.ext (afterPause (toRam g) j₁ j₂)) (toRam g)) :
    canonicalOutcome (cost (toRam g)) o ∈ relStep w g b := by
  apply List.mem_flatMap.mpr ⟨(j₁,j₂), hp, ?_⟩
  apply List.mem_append_right
  apply List.mem_flatMap.mpr ⟨(slot, coin), by cases slot <;> cases coin <;> decide, ?_⟩
  exact List.mem_map.mpr ⟨o, ho, rfl⟩

theorem exit_mem_iff {w : WideRows} {g : Game} {b : UInt8} :
    Outcome.exit ∈ relStep w g b ↔ ∃ j ∈ pads (toRam g) b,
      exitReady (toRam g) (afterPause (toRam g) j.1 j.2) = true := by
  simp [relStep, pairStep, List.mem_flatMap, List.mem_map, canonicalOutcome]

theorem track_common (r : Ram) (a : UInt16)
    (h : a ∈ ([0x770,0x772,0x753,0x776,0x777,0x75F,0x75C] : List UInt16)) :
    track r a = true := by
  by_cases m : r 0x770 = 1 <;> by_cases k : r 0x772 = 0 <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [track,m,k] <;> decide

theorem Abs.cost_eq {c : Plan.Core} {g : Game} (h : Abs c g) : cost (toRam g) = cost c.p.ram := by
  simp only [cost, h.toRam_eq (track_common _ _ (by decide : (0x770 : UInt16) ∈ _)),
    h.toRam_eq (track_common _ _ (by decide : (0x772 : UInt16) ∈ _))]

/-- Select the representative for any pair actually returned by the joypad reads. -/
def padRep (r : Ram) (j₁ j₂ : UInt8) : UInt8 × UInt8 :=
  if r 0x753 = 0 then (j₁,0) else (j₁ &&& 0x10,j₂)

def activeByte (r : Ram) (j₁ j₂ : UInt8) : UInt8 := if r 0x753 = 0 then j₁ else j₂

theorem padRep_mem (r : Ram) (j₁ j₂ : UInt8) :
    padRep r j₁ j₂ ∈ pads r (activeByte r j₁ j₂) := by
  have bits : j₁ &&& 0x10 = 0 ∨ j₁ &&& 0x10 = 0x10 := by bv_decide
  by_cases h : r 0x753 = 0 <;> rcases bits with b | b <;> simp [padRep,pads,activeByte,h,b]

/-- GameMenuRoutine reads the OR of both saved joypads. In that row the
existential input byte is the OR, even when the inactive pad supplies Start. -/
theorem menu_pads (r : Ram) (j k : UInt8) :
    ∃ d ∈ pads r (j ||| k), d.1 ||| d.2 = j ||| k := by
  by_cases h : r 0x753 = 0
  · exact ⟨(j ||| k,0),by simp [pads,h],by simp⟩
  · exact ⟨(0,j ||| k),by simp [pads,h],by simp⟩

#print axioms wide_next_mem
#print axioms exit_mem_iff
end Smb.Model.Game
