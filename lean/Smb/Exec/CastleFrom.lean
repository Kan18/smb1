import Smb.Exec.Castle

/-!
# The walk to the castle from given speed cells

`castleOkFrom push k xs goal K` is `castleOk` for the start states `xs` alone. `castleOk` takes any `$700`; with `$45` = 1 that costs half a pixel: if `$700` is below `$1C`
he gains at most 22352 in 77 movements (`castle_slow`), otherwise up to 22480.
-/
namespace Smb.Exec.Launch

def layersFrom (push : Bool) (k : Nat) (xs : List LX) (K : Nat) : Array CLayer := Id.run do
  let mut cur : CLayer := (xs.map fun x => ((x, k), 0)).toArray
  let mut out := #[cur]
  for _ in [0:K] do
    cur := castleNext push cur
    out := out.push cur
  return out

def castleOkFrom (push : Bool) (k : Nat) (xs : List LX) (goal K : Nat) : Bool :=
  let ls := layersFrom push k xs K
  let m := castleMap ls[0]!
  xs.all (fun x => (m[(x, k)]?).isSome) && (List.range K).all (fun i => castleStep push goal ls[i]! ls[i+1]!) && ls[K]!.all fun e => decide (e.2 ≤ goal)

/-- At rest, facing left, `$45` = 1, `$700` below `$1C`, any `$703`. -/
def slowStarts : List LX := (List.range 0x1C).flatMap fun xa => [0, 1].map fun rs => ⟨0, 0, 2, 1, xa.toUInt8, rs⟩

/-- `castleOk`'s own starts. -/
def anyStarts (mds : List UInt8) : List LX := mds.flatMap fun md => (List.range 256).flatMap fun xa => [0, 1].map fun rs => ⟨0, 0, 2, md, xa.toUInt8, rs⟩

theorem castle_slow : castleOkFrom false 3 slowStarts 22352 77 = true := by native_decide
/-- And no less than that. -/
theorem slow_sharp : castleOkFrom false 3 slowStarts 22351 77 = false := by native_decide

theorem from_ground : castleOkFrom false 3 (anyStarts [0, 1, 2]) castleGoal 76 = true := by native_decide
/-- One movement more is too many with `$45` = 1. -/
theorem ground_sharp : castleOkFrom false 3 (anyStarts [1]) castleGoal 77 = false := by native_decide
theorem from_left : castleOkFrom false 3 (anyStarts [2]) castleGoal 77 = true := by native_decide
theorem from_still : castleOkFrom false 3 (anyStarts [0, 1, 2]) 22480 77 = true := by native_decide

end Smb.Exec.Launch
