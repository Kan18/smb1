import Smb.Hardware.Ppu.All
import Std.Tactic.BVDecide

/-!
# One bus cycle on the view, as a function

`Dot` is a relation only through the new frame length at event 3; `dotF c` picks it with `c`.
`cycF k c₁ c₂ c₃` is a whole bus cycle. Facts about a cycle of a given kind are then statements
about bit vectors and booleans, which `bv_decide` checks.
-/
namespace Smb.Hardware.FixTV
open Smb Ppu

def dotF (c : Bool) (v : TV) : TV :=
  if v.fpos + 1 = 342 then { v with fpos := v.fpos + 1, vbl := !v.suppressVbl, suppressVbl := false }
  else if v.fpos + 1 = 21 * 341 + 1 then { v with fpos := v.fpos + 1, vbl := false, dead := 0 }
  else if v.fpos + 1 = 21 * 341 + 339 then { v with fpos := v.fpos + 1, flen := if c then 89341 else 89342 }
  else if v.fpos + 1 = v.flen then { v with fpos := 0, frameDone := true, flen := 89342 }
  else { v with fpos := v.fpos + 1 }

theorem dot_eq {v v' : TV} (h : Dot v v') : ∃ c, v' = dotF c v := by
  unfold Dot at h; dsimp only at h
  unfold dotF
  split at h
  · exact ⟨true, by rw [if_pos (by assumption)]; exact h⟩
  split at h
  · exact ⟨true, by rw [if_neg (by assumption), if_pos (by assumption)]; exact h⟩
  split at h
  · rcases h with h | h
    · exact ⟨true, by rw [if_neg (by assumption), if_neg (by assumption), if_pos (by assumption)]; exact h⟩
    · exact ⟨false, by rw [if_neg (by assumption), if_neg (by assumption), if_pos (by assumption)]; exact h⟩
  split at h
  · exact ⟨true, by rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_pos (by assumption)]; exact h⟩
  · exact ⟨true, by rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption)]; exact h⟩

def cycF (k : Kind) (c1 c2 c3 : Bool) (v : TV) : TV :=
  dotF c3 (nmiSample (dotF c2 (acc k (dotF c1 { v with cyc := v.cyc + 1 }))))

theorem cyc_eq {k : Kind} {v v' : TV} (h : CycK k v v') : ∃ c1 c2 c3, v' = cycF k c1 c2 c3 v := by
  obtain ⟨v1, v2, d1, d2, d3⟩ := h
  obtain ⟨c1, e1⟩ := dot_eq d1
  obtain ⟨c2, e2⟩ := dot_eq d2
  obtain ⟨c3, e3⟩ := dot_eq d3
  subst e1 e2 e3
  exact ⟨c1, c2, c3, rfl⟩

/-! ## Invariants, one cycle at a time -/

/-- Not a read of PPU status. -/
def NotRd2 (a : UInt16) : Prop := ¬ (0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 2)
/-- Not a write to PPU register 0 nor to the sprite-DMA port. -/
def NotWr (a : UInt16) : Prop := ¬ (0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0) ∧ a ≠ 0x4014

/-- A cycle that touches neither `vbl` nor `ctrl` nor the DMA latch. -/
inductive Calm : Kind → Prop
  | read (a : UInt16) : NotRd2 a → Calm (.read a)
  | write (a : UInt16) (b : UInt8) : NotWr a → Calm (.write a b)
  | idle : Calm .idle

/-- Any cycle but a write to PPU register 0 or to the DMA port. -/
inductive NoCtrl : Kind → Prop
  | read (a : UInt16) : NoCtrl (.read a)
  | write (a : UInt16) (b : UInt8) : NotWr a → NoCtrl (.write a b)
  | idle : NoCtrl .idle

theorem calm_noCtrl {k : Kind} (h : Calm k) : NoCtrl k := by
  cases h with
  | read a _ => exact .read a
  | write a b hw => exact .write a b hw
  | idle => exact .idle

def FL (v : TV) : Prop := v.flen = 89341 ∨ v.flen = 89342

/-- The prologue (and the NMI sequence after its pending flag is cleared): early in vblank, NMIs
on and the line high, nothing pending. -/
def Pv (f : UInt32) (v : TV) : Prop :=
  v.vbl = true ∧ v.nmiLine = true ∧ v.ctrl &&& 0x80 ≠ 0 ∧ v.nmiPending = false ∧ v.dmaPending = false ∧
  v.dead = 0 ∧ v.frameDone = false ∧ 342 ≤ v.fpos ∧ v.fpos ≤ f ∧ v.suppressVbl = false ∧ FL v

/-- The tail's `lda $2002`: NMIs off, nothing pending. -/
def Rv (v : TV) : Prop :=
  v.ctrl &&& 0x80 = 0 ∧ v.nmiPending = false ∧ v.dead = 0 ∧ (v.suppressVbl = true → v.fpos = 341) ∧ FL v

/-- The wait before `sta $2000`. -/
def W0 (B : UInt32) (v : TV) : Prop :=
  v.dmaPending = false ∧ v.dead = 0 ∧ v.ctrl &&& 0x80 = 0 ∧ v.nmiPending = false ∧ v.nmiLine = false ∧
  v.nmiPolled = false ∧ (v.vbl = true → 342 ≤ v.fpos ∧ v.fpos ≤ B) ∧ (v.suppressVbl = true → v.fpos = 341) ∧ FL v

/-- The wait after `sta $2000`, up to an NMI's clearing of the pending flag. -/
def Wv (B : UInt32) (v : TV) : Prop :=
  v.dmaPending = false ∧ v.dead = 0 ∧ v.ctrl &&& 0x80 ≠ 0 ∧ (v.suppressVbl = true → v.fpos = 341) ∧ FL v ∧
  (v.vbl = true → 342 ≤ v.fpos) ∧ (v.nmiLine = true → v.nmiPending = true) ∧
  (v.nmiPolled = true → v.nmiPending = true) ∧ (v.vbl = true → v.nmiPending = false → v.fpos = 342) ∧
  (v.nmiPending = true → v.vbl = true ∧ v.nmiLine = true ∧ v.fpos ≤ B) ∧
  (v.nmiPending = true → v.nmiPolled = false → v.fpos ≤ 2400)

syntax "tv_tac" : tactic
macro_rules
  | `(tactic| tv_tac) => `(tactic| (
      intro c1 c2 c3
      simp only [cycF, dotF, acc, nmiSample, Pv, Rv, W0, Wv, FL, NotRd2, NotWr, bne, Bool.beq_eq_decide_eq] at *
      bv_decide (config := { enums := false })))

theorem pv_read (f : UInt32) (a : UInt16) (ha : NotRd2 a) (hf : f ≤ 7000) (v : TV) (h : Pv f v) :
    ∀ c1 c2 c3, Pv (f + 3) (cycF (.read a) c1 c2 c3 v) ∧ (cycF (.read a) c1 c2 c3 v).nmiPolled = false := by
  tv_tac

theorem pv_write (f : UInt32) (a : UInt16) (b : UInt8) (ha : NotWr a) (hf : f ≤ 7000) (v : TV) (h : Pv f v) :
    ∀ c1 c2 c3, Pv (f + 3) (cycF (.write a b) c1 c2 c3 v) ∧ (cycF (.write a b) c1 c2 c3 v).nmiPolled = false := by
  tv_tac

theorem pv_idle (f : UInt32) (hf : f ≤ 7000) (v : TV) (h : Pv f v) :
    ∀ c1 c2 c3, Pv (f + 3) (cycF .idle c1 c2 c3 v) ∧ (cycF .idle c1 c2 c3 v).nmiPolled = false := by
  tv_tac

/-- The prologue's `sta $2000` of a value with bit 7 clear. -/
theorem pv_ctrl (f : UInt32) (b : UInt8) (hb : b &&& 0x80 = 0) (hf : f ≤ 7000) (v : TV) (h : Pv f v) :
    ∀ c1 c2 c3, let v' := cycF (.write 0x2000 b) c1 c2 c3 v
      v'.ctrl &&& 0x80 = 0 ∧ v'.nmiPending = false ∧ v'.nmiPolled = false ∧ v'.dead = 0 ∧
      v'.dmaPending = false ∧ v'.frameDone = false := by
  tv_tac

theorem rv_read (a : UInt16) (v : TV) (h : Rv v) :
    ∀ c1 c2 c3, Rv (cycF (.read a) c1 c2 c3 v) ∧ (cycF (.read a) c1 c2 c3 v).nmiPolled = false ∧
      (cycF (.read a) c1 c2 c3 v).nmiLine = false := by
  tv_tac

theorem rv_write (a : UInt16) (b : UInt8) (ha : NotWr a) (v : TV) (h : Rv v) :
    ∀ c1 c2 c3, Rv (cycF (.write a b) c1 c2 c3 v) ∧ (cycF (.write a b) c1 c2 c3 v).nmiPolled = false ∧
      (cycF (.write a b) c1 c2 c3 v).nmiLine = false := by
  tv_tac

theorem rv_idle (v : TV) (h : Rv v) :
    ∀ c1 c2 c3, Rv (cycF .idle c1 c2 c3 v) ∧ (cycF .idle c1 c2 c3 v).nmiPolled = false ∧
      (cycF .idle c1 c2 c3 v).nmiLine = false := by
  tv_tac

/-- After a read of `$2002`, `vbl` is set only if it rose at the cycle's last dot. -/
theorem rv_2002 (v : TV) (h : Rv v) :
    ∀ c1 c2 c3, (cycF (.read 0x2002) c1 c2 c3 v).vbl = true → (cycF (.read 0x2002) c1 c2 c3 v).fpos = 342 := by
  tv_tac

theorem w0_read (B : UInt32) (a : UInt16) (ha : NotRd2 a) (hB : 342 ≤ B ∧ B ≤ 7000) (v : TV) (h : W0 B v) :
    ∀ c1 c2 c3, W0 (B + 3) (cycF (.read a) c1 c2 c3 v) := by
  tv_tac

theorem w0_write (B : UInt32) (a : UInt16) (b : UInt8) (ha : NotWr a) (hB : 342 ≤ B ∧ B ≤ 7000) (v : TV)
    (h : W0 B v) : ∀ c1 c2 c3, W0 (B + 3) (cycF (.write a b) c1 c2 c3 v) := by
  tv_tac

theorem w0_idle (B : UInt32) (hB : 342 ≤ B ∧ B ≤ 7000) (v : TV) (h : W0 B v) :
    ∀ c1 c2 c3, W0 (B + 3) (cycF .idle c1 c2 c3 v) := by
  tv_tac

/-- The wait's `sta $2000` of a value with bit 7 set. -/
theorem w0_ctrl (B : UInt32) (b : UInt8) (hb : b &&& 0x80 ≠ 0) (hB : 342 ≤ B ∧ B ≤ 2397) (v : TV)
    (h : W0 B v) : ∀ c1 c2 c3, Wv (B + 3) (cycF (.write 0x2000 b) c1 c2 c3 v) ∧
      (cycF (.write 0x2000 b) c1 c2 c3 v).nmiPolled = false := by
  tv_tac

theorem wv_read (B : UInt32) (a : UInt16) (ha : NotRd2 a) (hB : 2400 ≤ B ∧ B ≤ 7000) (v : TV) (h : Wv B v) :
    ∀ c1 c2 c3, Wv (B + 3) (cycF (.read a) c1 c2 c3 v) := by
  tv_tac

theorem wv_write (B : UInt32) (a : UInt16) (b : UInt8) (ha : NotWr a) (hB : 2400 ≤ B ∧ B ≤ 7000) (v : TV)
    (h : Wv B v) : ∀ c1 c2 c3, Wv (B + 3) (cycF (.write a b) c1 c2 c3 v) := by
  tv_tac

theorem wv_idle (B : UInt32) (hB : 2400 ≤ B ∧ B ≤ 7000) (v : TV) (h : Wv B v) :
    ∀ c1 c2 c3, Wv (B + 3) (cycF .idle c1 c2 c3 v) := by
  tv_tac

/-- An NMI clears the pending flag: the prologue's invariant starts. -/
theorem wv_clear (B : UInt32) (hB : B ≤ 7000) (v : TV) (h : Wv B v) (hp : v.nmiPending = true)
    (hd : v.frameDone = false) : Pv B { v with nmiPending := false } := by
  simp only [Pv, Wv, FL, bne, Bool.beq_eq_decide_eq] at *
  bv_decide (config := { enums := false })

/-! ## From cycles to chains -/

theorem lift {k : Kind} {v v' : TV} {Q : TV → Prop} (h : ∀ c1 c2 c3, Q (cycF k c1 c2 c3 v))
    (hc : CycK k v v') : Q v' := by
  obtain ⟨c1, c2, c3, e⟩ := cyc_eq hc
  rw [e]; exact h c1 c2 c3

theorem cons_inv {k : Kind} {l : List Kind} {v v' : TV} (h : Chain (k :: l) v v') :
    ∃ v1, CycK k v v1 ∧ Chain l v1 v' := by
  cases h with
  | cons h1 h2 => exact ⟨_, h1, h2⟩

theorem nil_inv {v v' : TV} (h : Chain [] v v') : v' = v := by
  cases h; rfl

theorem append_inv {l1 l2 : List Kind} {v v' : TV} (h : Chain (l1 ++ l2) v v') :
    ∃ vm, Chain l1 v vm ∧ Chain l2 vm v' := by
  induction l1 generalizing v with
  | nil => exact ⟨v, Chain.nil _, h⟩
  | cons k l ih =>
    obtain ⟨v1, c1, c2⟩ := cons_inv h
    obtain ⟨vm, d1, d2⟩ := ih c2
    exact ⟨vm, Chain.cons c1 d1, d2⟩

theorem snoc_inv {l : List Kind} {k : Kind} {v v' : TV} (h : Chain (l ++ [k]) v v') :
    ∃ vm, Chain l v vm ∧ CycK k vm v' := by
  obtain ⟨vm, d1, d2⟩ := append_inv h
  obtain ⟨v1, c1, c2⟩ := cons_inv d2
  have e := nil_inv c2
  subst e
  exact ⟨vm, d1, c1⟩

/-- An invariant indexed by a bound that grows by 3 dots a cycle, along a chain. -/
theorem chainI {K : Kind → Prop} {I : UInt32 → TV → Prop} (lim : UInt32) (hlim : lim.toNat ≤ 100000)
    (step : ∀ B k v v', K k → B ≤ lim → I B v → CycK k v v' → I (B + 3) v') :
    ∀ (l : List Kind) (B : UInt32) (v v' : TV), (∀ k ∈ l, K k) → Chain l v v' → I B v →
      B.toNat + 3 * l.length ≤ lim.toNat + 3 → ∃ B', B'.toNat = B.toNat + 3 * l.length ∧ I B' v' := by
  intro l
  induction l with
  | nil =>
    intro B v v' _ hc hI _
    rw [nil_inv hc]; exact ⟨B, by simp, hI⟩
  | cons k l ih =>
    intro B v v' hk hc hI hb
    obtain ⟨v1, c1, c2⟩ := cons_inv hc
    simp only [List.length_cons] at hb
    have hB : B ≤ lim := by rw [UInt32.le_iff_toNat_le]; omega
    have h1 := step B k v v1 (hk k (List.mem_cons_self ..)) hB hI c1
    have e : (B + 3).toNat = B.toNat + 3 := by rw [UInt32.toNat_add]; simp; omega
    obtain ⟨B', h2, h3⟩ := ih (B + 3) v1 v' (fun k h => hk k (List.mem_cons_of_mem _ h)) c2 h1 (by omega)
    exact ⟨B', by simp only [List.length_cons]; omega, h3⟩

theorem pv_step : ∀ B k v v', Calm k → B ≤ 7000 → Pv B v → CycK k v v' → Pv (B + 3) v' := by
  intro B k v v' hk hB h hc
  cases hk with
  | read a ha => exact lift (Q := Pv (B + 3)) (fun c1 c2 c3 => (pv_read B a ha hB v h c1 c2 c3).1) hc
  | write a b ha => exact lift (Q := Pv (B + 3)) (fun c1 c2 c3 => (pv_write B a b ha hB v h c1 c2 c3).1) hc
  | idle => exact lift (Q := Pv (B + 3)) (fun c1 c2 c3 => (pv_idle B hB v h c1 c2 c3).1) hc

theorem rv_step : ∀ (B : UInt32) k v v', NoCtrl k → B ≤ 7000 → Rv v → CycK k v v' → Rv v' := by
  intro B k v v' hk _ h hc
  cases hk with
  | read a => exact lift (Q := Rv) (fun c1 c2 c3 => (rv_read a v h c1 c2 c3).1) hc
  | write a b ha => exact lift (Q := Rv) (fun c1 c2 c3 => (rv_write a b ha v h c1 c2 c3).1) hc
  | idle => exact lift (Q := Rv) (fun c1 c2 c3 => (rv_idle v h c1 c2 c3).1) hc

theorem rv_end {k : Kind} {v v' : TV} (hk : NoCtrl k) (h : Rv v) (hc : CycK k v v') :
    Rv v' ∧ v'.nmiPolled = false ∧ v'.nmiLine = false := by
  cases hk with
  | read a => exact lift (Q := fun v' => Rv v' ∧ v'.nmiPolled = false ∧ v'.nmiLine = false) (rv_read a v h) hc
  | write a b ha => exact lift (Q := fun v' => Rv v' ∧ v'.nmiPolled = false ∧ v'.nmiLine = false) (rv_write a b ha v h) hc
  | idle => exact lift (Q := fun v' => Rv v' ∧ v'.nmiPolled = false ∧ v'.nmiLine = false) (rv_idle v h) hc

def W0' (B : UInt32) (v : TV) : Prop := 342 ≤ B ∧ W0 B v
def Wv' (B : UInt32) (v : TV) : Prop := 2400 ≤ B ∧ Wv B v

theorem w0_step : ∀ B k v v', Calm k → B ≤ 7000 → W0' B v → CycK k v v' → W0' (B + 3) v' := by
  intro B k v v' hk hB ⟨hl, h⟩ hc
  have hl' : 342 ≤ B + 3 := by
    rw [UInt32.le_iff_toNat_le] at *; rw [UInt32.toNat_add]; simp at *; omega
  refine ⟨hl', ?_⟩
  cases hk with
  | read a ha => exact lift (Q := W0 (B + 3)) (w0_read B a ha ⟨hl, hB⟩ v h) hc
  | write a b ha => exact lift (Q := W0 (B + 3)) (w0_write B a b ha ⟨hl, hB⟩ v h) hc
  | idle => exact lift (Q := W0 (B + 3)) (w0_idle B ⟨hl, hB⟩ v h) hc

theorem wv_step : ∀ B k v v', Calm k → B ≤ 7000 → Wv' B v → CycK k v v' → Wv' (B + 3) v' := by
  intro B k v v' hk hB ⟨hl, h⟩ hc
  have hl' : 2400 ≤ B + 3 := by
    rw [UInt32.le_iff_toNat_le] at *; rw [UInt32.toNat_add]; simp at *; omega
  refine ⟨hl', ?_⟩
  cases hk with
  | read a ha => exact lift (Q := Wv (B + 3)) (wv_read B a ha ⟨hl, hB⟩ v h) hc
  | write a b ha => exact lift (Q := Wv (B + 3)) (wv_write B a b ha ⟨hl, hB⟩ v h) hc
  | idle => exact lift (Q := Wv (B + 3)) (wv_idle B ⟨hl, hB⟩ v h) hc

/-- An invariant with no bound, along a chain. -/
theorem chainK {K : Kind → Prop} {I : TV → Prop} (step : ∀ k v v', K k → I v → CycK k v v' → I v') :
    ∀ (l : List Kind) (v v' : TV), (∀ k ∈ l, K k) → Chain l v v' → I v → I v' := by
  intro l
  induction l with
  | nil => intro v v' _ hc hI; rw [nil_inv hc]; exact hI
  | cons k l ih =>
    intro v v' hk hc hI
    obtain ⟨v1, c1, c2⟩ := cons_inv hc
    exact ih v1 v' (fun k h => hk k (List.mem_cons_of_mem _ h)) c2 (step k v v1 (hk k (List.mem_cons_self ..)) hI c1)

theorem calm_nil : ∀ k ∈ ([] : List Kind), Calm k := fun _ h => absurd h (List.not_mem_nil)
theorem calm_cons {k : Kind} {l : List Kind} (h1 : Calm k) (h2 : ∀ k ∈ l, Calm k) : ∀ k' ∈ k :: l, Calm k' := by
  intro k' hk
  rcases List.mem_cons.mp hk with e | e
  · rw [e]; exact h1
  · exact h2 k' e

theorem stack_rd (x : UInt8) : NotRd2 (256 ||| x.toUInt16) := by
  unfold NotRd2; bv_decide (config := { enums := false })
theorem stack_wr (x : UInt8) : NotWr (256 ||| x.toUInt16) := by
  unfold NotWr; bv_decide (config := { enums := false })

theorem dma_noCtrl {a : UInt16} {pg : UInt8} {k : Kind} (h : DmaKind a pg k) : NoCtrl k := by
  rcases h with e | ⟨i, _, e⟩ | ⟨b, e⟩ <;> subst e
  · exact .read _
  · exact .read _
  · exact .write _ _ (by unfold NotWr; decide)

/-- A cycle that is not an NMI's never clears the pending flag. -/
theorem pend_keep (k : Kind) (v : TV) (h : v.nmiPending = true) :
    ∀ c1 c2 c3, (cycF k c1 c2 c3 v).nmiPending = true := by
  intro c1 c2 c3
  cases k <;> simp only [cycF, dotF, acc, nmiSample, bne, Bool.beq_eq_decide_eq] at * <;>
    bv_decide (config := { enums := false })

/-- The prologue's `sta $2000`, of any value: nothing is polled, the frame goes on. -/
theorem pv_ctrl_any (f : UInt32) (b : UInt8) (hf : f ≤ 7000) (v : TV) (h : Pv f v) :
    ∀ c1 c2 c3, (cycF (.write 0x2000 b) c1 c2 c3 v).nmiPolled = false ∧
      (cycF (.write 0x2000 b) c1 c2 c3 v).frameDone = false := by
  tv_tac

/-- The prologue's invariant, with nothing polled. -/
def Pp (f : UInt32) (v : TV) : Prop := Pv f v ∧ v.nmiPolled = false

theorem pp_step : ∀ B k v v', Calm k → B ≤ 7000 → Pp B v → CycK k v v' → Pp (B + 3) v' := by
  intro B k v v' hk hB h hc
  cases hk with
  | read a ha => exact lift (Q := Pp (B + 3)) (pv_read B a ha hB v h.1) hc
  | write a b ha => exact lift (Q := Pp (B + 3)) (pv_write B a b ha hB v h.1) hc
  | idle => exact lift (Q := Pp (B + 3)) (pv_idle B hB v h.1) hc

/-- The wait after the store with something pending. -/
def Wp (B : UInt32) (v : TV) : Prop := Wv' B v ∧ v.nmiPending = true

theorem wp_step : ∀ B k v v', Calm k → B ≤ 7000 → Wp B v → CycK k v v' → Wp (B + 3) v' :=
  fun B k v v' hk hB h hc => ⟨wv_step B k v v' hk hB h.1 hc, lift (Q := fun v => v.nmiPending = true) (pend_keep k v h.2) hc⟩

end Smb.Hardware.FixTV
