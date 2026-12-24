import Smb.Bound.SweepProfile

/-!
# Re-entering the title after an expired demo

The title copier can fill $0300..$0439 from completely arbitrary PPU
responses. In particular a zero count in the resulting command stream
means 256 iterations, not zero. The checker below does not assume
well-formed commands, a successful return, or the actual CHR data.

Three checked single-instruction partitions keep the address bounded:
* split the TAX count into singletons, so DEX cannot invent a wrap;
* distinguish the uncertain low bytes from the zero suffix of page 4;
* distinguish page 3 from page 4 after storing the high byte.

Loop memoization is checked by subsumption. The particular bounds here
are hints; a bad relaxation is never trusted, even at a cutpoint.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

namespace Stream

def span (i n : Nat) : VS := .set ((List.range n).map (fun j => (i+j).toUInt8))
def small : VS := span 0 58
def rest : VS := span 58 198
def noCarry : VS := .set (regP.elems.filter fun p => p &&& 1 == 0)

def regs (pc : UInt16) : Box :=
  {pc, s := 0xFA, a := .top, x := .top, y := .top, p := regP, cells := []}

/-- Every ticket is justified by exactly the same instruction checker
used for a normal step. Inapplicable tickets are silently skipped. -/
def certify (b : Box) (rd : Cells) (wr : List UInt16) (bs : List Box) : List (Ticket cart) :=
  let s : Node := ⟨b, paint (Array.replicate 0x774 .top) ((0x773, .set [5]) :: rd)⟩
  let h : Patch := ⟨0x773 :: rd.map Prod.fst,wr,bs⟩
  if ok : verify cart s h then [⟨s.view h.rd,h,ok⟩] else []

def counts : List (Ticket cart) :=
  let y : VS := .set [2,3]
  certify { regs 0x8EB5 with a := span 0 64, y } [(1,.set [4])] []
    ((List.range 64).map fun n => { regs 0x8EB6 with x := .set [n.toUInt8], y })

def splitLow (p : VS) : List (Ticket cart) :=
  certify { regs 0x8EC5 with p } [] [0]
    ([small,rest].map fun v => { regs 0x8EC7 with p, cells := [(0,v)] })

def lows := splitLow noCarry ++ splitLow regP

def highs : List (Ticket cart) :=
  certify { regs 0x8ECB with a := .set [3,4] } [] [1]
    ([3,4].map fun v => { regs 0x8ECD with cells := [(1,.set [v])] })

def extra (pc : UInt16) : List (Ticket cart) :=
  if pc == 0x8EB5 then counts else if pc == 0x8EC5 then lows else
  if pc == 0x8ECB then highs else []

def memo (pc : UInt16) : Bool :=
  pc == 0x8EDD || pc == 0x8EB5 || pc == 0x8EB6 || pc == 0x8EC1 || keep pc

def relax (s : Node) : Node := Id.run do
  let pc := s.reg.pc
  if keep pc then return coarsen s
  if !eqByte s.g 0x773 5 || s.reg.s != 0xFA then return s
  let in3 := eqByte s.g 1 3
  let lo := if in3 then VS.top else if (gAt s.g 0).sub small then small else rest
  let g := paint s.g ([(0,lo),(0x778,.set [0x10,0x14])] ++ forget [0x1F8,0x1F9,0x1FA])
  let r := regs pc
  if pc == 0x8EDD || in3 then return ⟨r,g⟩
  if pc == 0x8EB5 then return ⟨{r with a := span 0 64, y := .set [2,3]},g⟩
  if pc == 0x8EC1 then return ⟨{r with y := span 2 65},g⟩
  return s

end Stream

def streamed : Order := { phased with memo := Stream.memo, relax := Stream.relax, extra := fun pc => Stream.extra pc ++ searchIndex joyRows pc }

end Smb.Bound.Sweep
