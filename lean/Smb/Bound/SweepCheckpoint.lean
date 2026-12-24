import Smb.Bound.SweepTitle
import Smb.Exec.Game.SweepLayers

/-!
# Portable mask proposals

A proposed checkpoint contains only RAM deltas, never a trusted step or
an assertion about reachability. Both sides of a batch use the very same
Lean value. The upstream check must cover it and the downstream check
must start from it. Malformed or lossy input cannot silently drop paths.

Each group starts with the cold RAM mask. Each row is a delta against its
predecessor. Cells are in decimal: "address:byte,byte" or "address:*".
-/
namespace Smb.Bound.Sweep
open Smb.Abs

def readCellSet (s : String) : VS :=
  if s == "*" then .top else if s == "-" then .set [] else
    .set ((s.splitOn ",").map fun t => ((t.toNat?).getD 0).toUInt8)

def readRows (text : String) : List Node := Id.run do
  if text.isEmpty then return []
  let mut last := cold.g
  let mut out : Array Node := #[]
  for row in text.splitOn "|" do
    for pair in row.splitOn " " do
      if let [a,v] := pair.splitOn ":" then
        last := last.setIfInBounds ((a.toNat?).getD 2048) (readCellSet v)
    out := out.push (entry last)
  return out.toList

def checkpoint (ready later : String) : Layer :=
  ⟨readRows ready,readRows later⟩

def showCellSet : VS → String
  | .top => "*"
  | .set [] => "-"
  | .set b => String.intercalate "," (b.map (fun v => toString v.toNat))

def writeRows (rows : List Node) : String := Id.run do
  let mut last := cold.g
  let mut out : Array String := #[]
  for row in rows do
    let mut cells : Array String := #["r"]
    for i in [:0x800] do
      let v := gAt row.g i.toUInt16
      if v != gAt last i.toUInt16 then cells := cells.push s!"{i}:{showCellSet v}"
    out := out.push (String.intercalate " " cells.toList)
    last := row.g
  return String.intercalate "|" out.toList

def propose (w : Layer) : String × String :=
  (writeRows w.ready,writeRows w.later)

end Smb.Bound.Sweep
