import Smb.Bound.IntervalPhaseEntry
import Smb.Model.Game.EntryRel

/-! Handler-boundary projection of TitleToStartScript/TitleClose. InitializeArea
is one edge of cost two, with at most one timer tick. The lower envelope of the
old modulo rank is tight at the real boot phase. It permits a frozen timer on
any edge, including a demo wait or an accepted Start. -/
namespace Smb.Bound.Title
open Smb.Model.Play Smb.Model.Game

inductive Phase where
  | title | area | opening | wait (screen : Fin 7) | columns (sets : Fin 12)
  | finishScreen (index : Fin 4) | setup | entrance | walking | control
  deriving DecidableEq, Repr

/-- Project only cells present in the current phase mask. The first two modes
do not inspect the title character's engine byte. At screen 7, the encoded
timer is one less than its RAM value. -/
def phase (r : Ram) : Option Phase := do
  if r 0x770 = 0 then return .title
  if r 0x770 != 1 then none else
  match r 0x772 with
  | 0 => return .area
  | 1 =>
    let s := (r 0x73C).toNat
    if s < 7 then return .opening
    if s = 7 then
      let t := (r 0x7A0).toNat
      if h : 0 < t ∧ t ≤ 7 then return .wait ⟨t-1,by omega⟩ else none
    else if s = 8 then
      let n := (r 0x71E).toNat
      if h : n < 12 then return .columns ⟨n,h⟩ else none
    else if h : 9 ≤ s ∧ s ≤ 12 then return .finishScreen ⟨s-9,by omega⟩ else none
  | 2 => return .setup
  | 3 => match r 0x0E with
    | 0 => return .entrance
    | 7 => return .walking
    | 8 => return .control
    | _ => none
  | _ => none

def rank : Phase → Nat → Nat
  | .title, c | .area, c => 147 + c
  | .opening, c => 146 + c
  | .wait s, c => c + 21 * (s.val + 1) - 1
  | .columns n, _ => 8 + n.val
  | .finishScreen n, _ => 7 - n.val
  | .setup, _ => 3
  | .entrance, _ => 2
  | .walking, _ => 1
  | .control, _ => 0

def charge : Phase → Nat | .area => 2 | _ => 1

def clock (c : Fin 21) (tick : Bool) : Fin 21 :=
  if tick then if c = 0 then 20 else ⟨c.val-1,by omega⟩ else c

/-- One advance of the observed script. The opening groups the screen tasks
0 through 6. The clock wrap decrements ScreenTimer, and only (0,1) enters
the eleven-column loader. A separate stutter is allowed at every stage. -/
def advance (p : Phase) (c : Fin 21) (tick : Bool) : Phase :=
  match p with
  | .title => .area
  | .area => .opening
  | .opening => .wait 6
  | .wait s => if tick && c == 0 then
      if s = 0 then .columns 11 else .wait ⟨s.val-1,by omega⟩ else .wait s
  | .columns n => if n = 0 then .finishScreen 0 else .columns ⟨n.val-1,by omega⟩
  | .finishScreen n => if h : n.val + 1 < 4 then .finishScreen ⟨n.val+1,h⟩ else .setup
  | .setup => .entrance
  | .entrance => .walking
  | .walking => .control
  | .control => .control

structure Point where
  stage : Phase
  counter : Fin 21
  deriving DecidableEq, Repr

def point (r : Ram) : Option Point := do
  let stage ← phase r
  let c := (r 0x77F).toNat
  if h : c < 21 then return ⟨stage,⟨c,h⟩⟩ else none

def step (p : Point) (tick progress : Bool) : Point :=
  ⟨if progress then advance p.stage p.counter tick else p.stage, clock p.counter tick⟩

def edge (p q : Point) (cost : Nat) : Bool :=
  cost == charge p.stage && [false,true].any fun t => [false,true].any fun a => step p t a == q

private theorem localRank (p : Phase) : ∀ (c : Fin 21) (t a : Bool),
    let q := step ⟨p,c⟩ t a
    rank p c ≤ rank q.stage q.counter + charge p := by
  cases p
  all_goals first | native_decide | (rename_i n; revert n; native_decide)

theorem edge_rank {p q : Point} {n : Nat} (h : edge p q n = true) :
    rank p.stage p.counter ≤ rank q.stage q.counter + n := by
  simp only [edge,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at h
  obtain ⟨rfl,t,_,a,_,rfl⟩ := h
  exact localRank p.stage p.counter t a

inductive Path : Point → Nat → Point → Prop where
  | nil (p) : Path p 0 p
  | snoc {p q u n k} : Path p n q → edge q u k = true → Path p (n+k) u

theorem path_rank {p q : Point} {n : Nat} (h : Path p n q) :
    rank p.stage p.counter ≤ rank q.stage q.counter + n := by
  induction h with
  | nil => omega
  | snoc _ e ih => have := edge_rank e; omega

theorem boot_point : point (toRam g₀) = some ⟨.title,16⟩ := by native_decide

theorem initial_point {g : Game} (h : Init g) : point (toRam g) = some ⟨.title,16⟩ := h ▸ boot_point

theorem control_bound {n : Nat} {q : Point} (path : Path ⟨.title,16⟩ n q) (done_ : q.stage = .control) :
    163 ≤ n := by
  have h := path_rank path
  rw [done_] at h
  change 163 ≤ 0+n at h
  simpa using h

#print axioms control_bound
end Smb.Bound.Title
