import Smb.Abs.Fix

/-!
# A one-instruction checked frontier

A cell may have different global bounds before and after each instruction. The
checker sees only the necessary reads in the *source* box. It is allowed to
write only the reported cells, which the post-state first forgets before
applying the successor's evidence. Nothing in the frontier producer is trusted.

The I/O guards below are definitionally those of Smb.Mach.Abs. Keeping the
executable side independent of theorems keeps SAT certificates out of C.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

abbrev Cart := UInt16 → UInt8

/-- Register and full, flow-sensitive RAM bounds. Box.cells is ignored in this
representation: use 'view' to install a few chosen reads. -/
structure Node where
  reg : Box
  g : Global
  deriving Inhabited

def Node.view (s : Node) (rd : List UInt16) : Box :=
  { s.reg with cells := rd.map fun a => (a, gAt s.g a) }

def paint (g : Global) : Cells → Global
  | [] => g
  | (i,v) :: l => paint (g.setIfInBounds i.toNat v) l

def forget (wr : List UInt16) : Cells := wr.map fun i => (i,VS.top)

def Node.post (s : Node) (wr : List UInt16) (b : Box) : Node :=
  ⟨{ b with cells := [] }, paint (paint s.g (forget wr)) b.cells⟩

def protect (wr : List UInt16) (a : UInt16) := !wr.contains a

/-- Sparse read and write hints, with the candidate register/cell updates. -/
structure Patch where
  rd : List UInt16
  wr : List UInt16
  bs : List Box
  deriving Inhabited, Repr

/-- Avoid a separate frontier node per possible pushed byte. Rejoining
is merely a proposal; verify still checks every case. -/
def compact (bs : List Box) : List Box :=
  match bs with
  | [] => []
  | b :: l =>
    if l.length ≥ 6 && l.all (fun c => b.pc == c.pc && b.s == c.s)
    then [l.foldl Box.join b] else bs

def Node.guess (rom : Cart) (s : Node) : Patch :=
  let cfg : Cfg := {
    rom, exit := fun _ => false, prot := fun _ => false, g := s.g,
    track := fun _ => true, watch := fun _ => true,
    assumed := fun _ => true, nes := true, fastTop := true }
  let o := stepBox cfg (s.view [])
  let more := match decode (rom s.reg.pc) with
    | .load .a .indy => [(rom (s.reg.pc + 1) + 1).toUInt16]
    | _ => []
  ⟨more ++ o.reads, o.watched, compact (o.succ.toList.map Prod.snd)⟩

/-- A store of `v` at `a` trips none of `Mach`'s guards. -/
def storeOk (a : UInt16) (v : UInt8) : Bool := (a != 0x4015 || v &&& 0x10 == 0) && (a != 0x4014 || v != 0x40)

/-- The address of an indexed instruction's dummy read. -/
def dummyOf (bse a : UInt16) : UInt16 := (bse &&& 0xFF00) ||| (a &&& 0xFF)

/-- An indexed access from base `bse` with index `i` reads neither its target nor its dummy at `$4015`. -/
def idxOk (bse : UInt16) (i : UInt8) : Bool :=
  bse + i.toUInt16 != 0x4015 && dummyOf bse (bse + i.toUInt16) != 0x4015

/-- Every state of a hardware-store box trips no `Mach` guard. -/
def ioOkBox (rom : UInt16 → UInt8) (b : Box) : Bool :=
  let bse := base (rom (b.pc + 1)) (rom (b.pc + 2))
  match decode (rom b.pc) with
  | .store .a .abs => b.a.elems.all (storeOk bse)
  | .store .x .abs => b.x.elems.all (storeOk bse)
  | .store .y .abs => b.y.elems.all (storeOk bse)
  | .store .a .absx => b.x.elems.all fun x =>
      dummyOf bse (bse + x.toUInt16) != 0x4015 && b.a.elems.all (storeOk (bse + x.toUInt16))
  | _ => false

/-- Every state of an any-value load box reads nothing at `$4015`. For `lda (zp),Y`, a pointer whose high byte is
not `$3F` or `$40` cannot reach `$4015` whatever its low byte and `Y`. -/
def loadOkBox (rom : UInt16 → UInt8) (g : Global) (b : Box) : Bool :=
  let b1 := rom (b.pc + 1)
  let bse := base b1 (rom (b.pc + 2))
  match decode (rom b.pc) with
  | .load _ .abs => bse != 0x4015
  | .load _ .absx => b.x.elems.all (idxOk bse)
  | .load _ .absy => b.y.elems.all (idxOk bse)
  | .load .a .indy => (readVS rom g b (b1 + 1).toUInt16).elems.all fun hi => hi != 0x3F && hi != 0x40
  | _ => false

/-- A trivial table whose lookup is independent of the address. 'covers'
still compares the actual output PC to every candidate's PC. -/
def spread (bs : List Box) : Table := Array.replicate 0x8000 bs

def verify (rom : Cart) (s : Node) (h : Patch) : Bool :=
  let b := s.view h.rd
  let T := spread h.bs
  (loadBox rom #[] T b && loadOkBox rom #[] b) ||
    checkBox rom (protect h.wr) #[] T b || (ioBox rom #[] T b && ioOkBox rom b)


/- Specialize the table lookup away. These four definitions are the
corresponding parts of Smb.Abs.Check and CheckIO with a *constant* list in
place of a PC-indexed table. verify_eq_sparse below proves the optimization. -/
theorem lookup_spread (bs : List Box) (pc : UInt16) : (spread bs).at pc = bs := by
  have h : (pc &&& 0x7FFF).toNat < 0x8000 := by
    rw [UInt16.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [Table.at,spread,Array.getD_eq_getD_getElem?,Array.getElem?_replicate,ite_eq_left h]
  rfl

private def sparse_storeOk (rom : UInt16 → UInt8) (prot : UInt16 → Bool) (g : Global) (bs : List Box) (b : Box) : Bool :=
  let pc := b.pc
  let k := decode (rom pc)
  let b1 := rom (pc + 1)
  let b2 := rom (pc + 2)
  storeFast k &&
  (regList (readsX k) b.x).all fun x =>
  (regList (readsY k) b.y).all fun y =>
    let r : Regs := ⟨pc, 0, x, y, b.s, 0⟩
    let pa := ptrAddrs k b1 b2 r
    (regList (usesPtr k) (readVS rom g b pa.1)).all fun lo =>
    (regList (usesPtr k) (readVS rom g b pa.2)).all fun hi =>
      let i := operandAddr k b1 b2 r lo hi &&& 0x7FF
      let next := (eval k b1 b2 r lo hi 0).regs.pc
      accessOk k b1 b2 r lo hi && !prot i && (b.a.sub (gAt g i) || assumedCell i) &&
      bs.any (storeCovers g b next i)

private def sparse_checkBox (rom : UInt16 → UInt8) (prot : UInt16 → Bool) (g : Global) (bs : List Box) (b : Box) : Bool :=
  let pc := b.pc
  let k := decode (rom pc)
  let b1 := rom (pc + 1)
  let b2 := rom (pc + 2)
  0x8000 ≤ pc && pc ≤ 0xFFF0 && k != .unknown &&
  (aluFast k && accessOk k b1 b2 ⟨pc, 0, 0, 0, b.s, 0⟩ 0 0 &&
    bs.any
      (aluCovers g b k (eval k b1 b2 ⟨pc, 0, 0, 0, b.s, 0⟩ 0 0 0).regs.pc) ||
  sparse_storeOk rom prot g bs b ||
  (regList (readsA k) b.a).all fun a =>
  (regList (readsX k) b.x).all fun x =>
  (regList (readsY k) b.y).all fun y =>
  b.p.elems.all fun p =>
    let r : Regs := ⟨pc, a, x, y, b.s, p⟩
    let pa := ptrAddrs k b1 b2 r
    (regList (usesPtr k) (readVS rom g b pa.1)).all fun lo =>
    (regList (usesPtr k) (readVS rom g b pa.2)).all fun hi =>
    accessOk k b1 b2 r lo hi &&
    (regList (usesV k) (readVS rom g b (operandAddr k b1 b2 r lo hi))).all fun v =>
      let e := eval k b1 b2 r lo hi v
      e.regs.p &&& 4 != 0 &&
      e.wr.all (wrOk prot g) &&
      bs.any (covers g b k e (readCell k (operandAddr k b1 b2 r lo hi)) v))

private def sparse_loadBox (rom : UInt16 → UInt8) (g : Global) (bs : List Box) (b : Box) : Bool :=
  let k := decode (rom b.pc)
  let next := match k with
    | .load _ m => b.pc + m.size
    | _ => b.pc
  0x8000 ≤ b.pc && b.pc ≤ 0xFFF0 && anyLoad k &&
  b.p.elems.all (fun p => p &&& 4 != 0) &&
  bs.any (loadCovers g b k next)

private def sparse_ioBox (rom : UInt16 → UInt8) (g : Global) (bs : List Box) (b : Box) : Bool :=
  let pc := b.pc
  let k := decode (rom pc)
  let b1 := rom (pc + 1)
  let b2 := rom (pc + 2)
  0x8000 ≤ pc && pc ≤ 0xFFF0 && ioKind k &&
  (regList (readsA k) b.a).all fun a =>
  (regList (readsX k) b.x).all fun x =>
  (regList (readsY k) b.y).all fun y =>
  b.p.elems.all fun p =>
    let r : Regs := ⟨pc, a, x, y, b.s, p⟩
    let e := eval k b1 b2 r 0 0 0
    ioAddrOk k b1 b2 r && e.regs.p &&& 4 != 0 &&
    bs.any (covers g b k ⟨e.regs, []⟩ none 0)


def sparseVerify (rom : Cart) (s : Node) (h : Patch) : Bool :=
  let b := s.view h.rd
  (sparse_loadBox rom #[] h.bs b && loadOkBox rom #[] b) ||
    sparse_checkBox rom (protect h.wr) #[] h.bs b ||
    (sparse_ioBox rom #[] h.bs b && ioOkBox rom b)

@[csimp] theorem verify_eq_sparse : verify = sparseVerify := by
  funext rom s h
  simp only [verify, sparseVerify, loadBox, checkBox, Abs.storeOk, ioBox,
    sparse_loadBox, sparse_checkBox, sparse_storeOk, sparse_ioBox, lookup_spread] <;> rfl

def advance (rom : Cart) (s : Node) : Option (List Node) :=
  let h := s.guess rom
  if verify rom s h then some (h.bs.map (s.post h.wr)) else none

end Smb.Bound.Sweep
