import Smb.Level.Surface.EightSome
import Smb.Level.Surface.HitPath
import Smb.Level.Surface.FairDeep

/-! # `Eight.next` with `Hits.half_path` and the check `runOk` -/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Level Smb.Level.Play Smb.Level.Surface

theorem Eight.tick {n k : Nat} (hk : k < 8) (hn : n ≤ 401) {c : Plan.Core} (h : Eight k n c) (f : Fit8 c.p.ram) (mp : Mapping c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ Next8 k n c c' :=
  h.next (fun hn h b H g => Hits.half_path hn hn h b H g) Falling.run_checked hk hn f mp

#print axioms Eight.tick
end Smb.Level.Surface.Steer
