import Smb.Exec.Game.SweepScan

/-!
# Per-charge synthesis

Merge only after checking containment. A clearing handler may be deferred
one layer only when a verified clear marker is available on that *path*.
Different incoming handlers may execute the same PC with different charges.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

structure Layer where
  ready : List Node := []
  later : List Node := []
  deriving Inhabited

structure Policy where
  scan : Scan
  fuel : Nat
  checkEnd : Mark → Bool
  restart : Mark → Node
  keys : List UInt16

def sameKey (ks : List UInt16) (a b : Node) : Bool :=
  ks.all fun i => gAt a.g i == gAt b.g i

def insert (ks : List UInt16) (a : Node) : List Node → List Node
  | [] => [a]
  | b :: l => if sameKey ks a b then combine a b :: l else b :: insert ks a l

def reduce (ks : List UInt16) (l : List Node) : List Node :=
  let m := l.foldr (insert ks) []
  if l.all fun a => m.any (a.sub ·) then m else l

def Layer.executions (q : Policy) (w : Layer) : List Work :=
  w.ready.map (run q.scan q.fuel)

def Layer.result (q : Policy) (w : Layer) : Bool × Layer :=
  let runs := w.executions q
  let ms := runs.flatMap Work.ends
  let accepted := runs.all fun u => u.todo.isEmpty && u.ends.all q.checkEnd
  let now := (ms.filter (fun m => !m.seen)).map q.restart
  let later := (ms.filter Mark.seen).map q.restart
  (accepted,⟨reduce q.keys (w.later ++ now),reduce q.keys later⟩)

def Layer.cert (q : Policy) : Nat → Layer → Bool
  | 0, _ => true
  | n+1,w =>
    let r := w.result q
    r.1 && r.2.cert q n

def Layer.after (q : Policy) : Nat → Layer → Layer
  | 0,w => w
  | n+1,w => ((w.result q).2).after q n

end Smb.Bound.Sweep
