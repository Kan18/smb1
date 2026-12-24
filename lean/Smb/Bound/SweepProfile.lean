import Smb.Bound.SweepSeal

/-!
# Change search order and memoization without changing device or event semantics

Only the order in which pending states are visited and merged and the
choice of memoization cutpoints or independently checked tickets may change. A merge is usable only with
a new checked covering row. Memoization also checks explicit containment.
-/
namespace Smb.Bound.Sweep

structure Order where
  pinch : UInt16 → Nat
  memo : UInt16 → Bool := keep
  relax : Node → Node := coarsen
  extra : UInt16 → List (Ticket cart) := titleScan.tickets

instance : Coe (UInt16 → Nat) Order := ⟨fun f => {pinch := f}⟩

def ordered (p : Order) : Scan :=
  { titleScan with pinch := p.pinch, memo := p.memo, relax := p.relax, tickets := p.extra }

def profile (p : Order) (fuel : Nat) (ks : Keys) : Policy :=
  { policy fuel ks with scan := ordered p }

/-- Synchronize both sprite-shuffling branches before the next sprite
if a downstream invariant does not depend on their exact relation. -/
def shuffled : Order := { pinch := fun pc =>
  if pc == 0x81E5 then 8 else if pc == 0x8150 then 9 else
  if pc == 0x8175 then 10 else pins pc }

/-- Keep competing pause and shuffle paths distinct after the
controller poll, so a Cartesian join cannot make up nonexistent sprite
coordinates. Useful when the next invariant contains tied sprite rows. -/
def phased : Order := { pinch := fun pc => if pc > 0x80EA then 0 else pins pc }

/-- At the random shift loop forget carry and all seven random bytes.
Keep the iteration counter (X and Y) and pause latch. This avoids
enumerating 128 carry paths while preserving different pause cases. -/
def randomFree : Order := { phased with
  memo := fun pc => pc == 0x8131 || keep pc
  relax := fun s => if s.reg.pc == 0x8131 then
    ⟨{ s.reg with p := regP }, paint s.g (forget [0x7A7,0x7A8,0x7A9,0x7AA,0x7AB,0x7AC,0x7AD])⟩
    else coarsen s }

def playKeys : Keys :=
  [0x770,0x772,0x73C,0x71E,0x7A0,0x77F,0x0E,0x77A,0x7A2,0x773,
   0x300,0x340,0x776,0x6D4,0x6E0]

example (fuel : Nat) (ks : Keys) : profile pins fuel ks = policy fuel ks := rfl

end Smb.Bound.Sweep
