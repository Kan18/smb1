import Smb.Level.Room.DescentLast
import Smb.Level.Room.DescentTail
import Smb.Level.Room.DescentStart
import Smb.Level.Room.Open
import Smb.Bound.SweepRiseOrder

/-!
# The way into the side pipe: the area, and the count's cut

`aside` is `openRoom`, the condition of play in the bonus room, while Mario goes into the side pipe: `$0E = 2`, and the cells of
`sideCells`. A frame has two cuts besides the pause test: the count at `$B20B` (`sideJoint`) and, in the last frame, `$B218`.
The count `$6DE` may start at 0, which gives 256 frames, so here it can be any byte but 1 before a frame that is not the last.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play
open Smb.Sim.Reader (upd upd_same upd_other)

/-- The states of a coin that jumps out of a block, with `$30`, which it has for a moment before it is cleared. -/
def slotSet : VS := .set ((List.range 0x31).map Nat.toUInt8)

/-- What play in the room leaves as it is: the flags of the idle loop, the area pointer and the cells of `carried` (`keptRoom_frame`). -/
def roomKept : Cells := [(0x1FD, .set [0xA5]), (0x750, .set [0xA5]), (0x751, .set [0x0A])] ++ carried

/-- Play in the room with these. -/
def keptRoom : Area := { openRoom with G := paint openRoom.G roomKept }

/-- What the side walk and the load after it need besides `keptRoom`. He stands on the floor (`$1D`, `$B5`), the count may have any
value, the time is not up and 200 units of it are left. The slots for small objects hold at most coins (`coinTie`). -/
def sideCells : Cells := [(0x0E, .set [2]), (0x6DE, .top), (0x1D, .set [0]), (0xB5, .set [1]), (0x759, .set [0]),
  (0x7F8, .set [2,3,4,5,6,7,8,9]), (0x7F9, below 10), (0x30, slotSet), (0x31, slotSet), (0x32, slotSet)]

/-- The coins' relation as the solver reads it: the next after the room's. -/
def slotText : String :=
  let l := String.intercalate "," ((List.range 0x30).map fun n => String.ofList (Nat.toDigits 16 n))
  s!"rel {openRoom.rels.size} 30={l} 31={l} 32={l}\n"

def aside : Area := { keptRoom with text := keptRoom.text ++ slotText, G := paint keptRoom.G sideCells, rels := keptRoom.rels.push coinTie }

/-- What a frame leaves alone between the cuts: the count, his size and status, and the digits of the game timer. -/
def walking : Follow := { held := [0x6DE, 0x754, 0x756, 0x7F8, 0x7F9, 0x7FA] }
/-- What is followed in the last frame. -/
def shutting : Follow := { held := [0x754, 0x756, 0x7F8, 0x7F9, 0x7FA] }

/-- `$B20B`: the count goes down, but not to 0. -/
def sideCut (g : Global) : Cut where
  pc := 0xB20B
  pre b := b.p.sub (.set flags) && match known g b 0x6DE with | .set l => l.all (· != 1) | .top => false
  after b := [{ b with pc := 0xB20E, p := .set (flags.filter fun p => p &&& 2 == 0), cells := putC b.cells 0x6DE (mapVS g b 0x6DE (· - 1)) }]

def OneOff (r r' : Ram) : Prop := r 0x6DE ≠ 1 ∧ r' 0x6DE = r 0x6DE - 1 ∧ ∀ a, a ≠ 0x6DE → r' a = r a

open Ins Scroll in
def sideJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts [(0x6DE, .top)] = true) : Joint A where
  cut := sideCut A.G
  eff := OneOff
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [sideCut, Bool.and_eq_true] at hpre
    have one1 : c.p.ram 0x6DE ≠ 1 := by
      have k := known_mem hh 0x6DE
      have h2 := hpre.2
      revert k h2
      cases known A.G x 0x6DE with
      | top => intro _ h; cases h
      | set l => intro k h; simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at k; simpa using List.all_eq_true.1 h _ k
    have B {a v} (h : countCode.contains (a, v) = true) := count_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpre.1 hh.p)
    have is0 := is_at f hpc
    simp only [sideCut] at is0
    refine one (dec_abs (b := 0xDE) (c := 6) (n := 0xB20E) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (B (by decide))
      (by decide) (by decide)) (f.mem.quiet hl) (at_ok (a := 0xB20B) rfl) ?_ c is0
    rw [show base 0xDE 6 = 0x6DE by decide]
    have n1 : c.p.ram 0x6DE - 1 ≠ 0 := by revert one1; generalize c.p.ram 0x6DE = u; intro h; bv_decide
    have f3 := (nz_3C c.p.regs.p (c.p.ram 0x6DE - 1)).trans fl
    have z3 : nz c.p.regs.p (c.p.ram 0x6DE - 1) &&& 2 = 0 := (nz_2 _ _).2 n1
    have m2 : A.Mem (upd c.p.ram 0x6DE (c.p.ram 0x6DE - 1)) := f.mem.put1 hl hf (List.mem_singleton.2 rfl) rfl
    intro c' J
    have e9 : c'.p.ram 0x6DE = c.p.ram 0x6DE - 1 := by rw [J.ram, upd_same]
    have eo {i : UInt16} (h' : i ≠ 0x6DE) : c'.p.ram i = c.p.ram i := by rw [J.ram, upd_other _ _ _ _ h']
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m2
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
      ⟨one1, e9, fun a h' => eo h'⟩, fun a ha => eo (by revert a; decide)⟩
    exact ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, by rw [J.regs]; exact hh.a, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
      by rw [J.regs]; exact clear_flags f3 z3, by rw [J.regs]; exact irq f3, J.bad,
      put_cells (fun d hd _ => hh.cells d hd) (fun i _ hn => eo hn) (by rw [e9]; exact mapVS_mem (f := (· - 1)) (known_mem hh 0x6DE)),
      m'.glob, fun _ _ => rfl⟩

/-- At `$B218`, with the count at 0. -/
def sideDown : List Box := [{ extEntry 0xB218 0xF7 with a := .set [0], cells := [(0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]), (0x1FA, .set [0x77]),
  (0x1FB, .set [0x81]), (0x340, .set [0]), (0x752, .set [2]), (0x773, .set [0]), (0x776, .set [0, 0x80])] }]

def stWalk : Cells := [(0x6DE, .set (((List.range 256).map Nat.toUInt8).filter (· != 1)))]

theorem aside_limits : aside.limitsOk = true := by native_decide
theorem aside_count : aside.puts [(0x6DE, .top)] = true := by native_decide

/-- A frame that is not the last, up to the enemies. The game may be paused; if it is not, the count goes down. -/
def sideHead : List (Station aside) :=
  [(.must, pauseJoint aside aside_limits, walking), (.gate, markJointAt aside aside_limits 0x8175, walking),
    (.must, sideJoint aside aside_limits aside_count, walking)]
/-- The last frame, up to `$B218`. -/
def sideLast : List (Station aside) :=
  [(.must, pauseJoint aside aside_limits, walking), (.gate, markJointAt aside aside_limits 0x8175, shutting)]

end Smb.Level.Room
