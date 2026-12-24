import Smb.Level.LeafUse
import Smb.Sim.ShellBuf
import Smb.Sim.RunC

/-!
# What is known of RAM between two routines

Between the routines of a handler run a proof is in a `Smb.Sim.Stage`: at a program counter, RAM equal
to a reference `r` on the model's cells, and an invariant `Inv ks` on RAM.

* The **reference** carries exact values. A theorem about a routine changes `r`; every other routine
  keeps it.
* The **rows** `ks` carry sets of values. Where values go together (the sprite shuffle's tables, a
  page and its loaded objects) there are several alternatives, one of which holds.
* The **upload buffers** hold well-formed records (`Smb.Committed`), which is what the upload needs.

`leafOk` decides that a leaf may run from given rows and ends in given rows; `Thru.leaf` is the
segment. For a routine proved another way, `Thru.staged` takes the theorem, whatever its form, and a
small table that shows the run is sound. Nothing here mentions a level: a level supplies the rows.
-/
namespace Smb.Level
open Smb.Model.Play Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sim.Leaf Smb.Committed

abbrev Rows := List (UInt16 × VS)

def Rows.Holds (k : Rows) (r : Ram) : Prop := ∀ d ∈ k, d.2.mem (r d.1) = true

/-- One of the alternatives holds. -/
def Alts (ks : List Rows) (r : Ram) : Prop := ∃ k ∈ ks, Rows.Holds k r

/-- `k` gives `d`. -/
def Rows.gives (k : Rows) (d : UInt16 × VS) : Bool := k.any fun e => e.1 == d.1 && e.2.sub d.2

theorem Rows.gives_sound {k : Rows} {d : UInt16 × VS} {r : Ram} (h : k.gives d = true) (hk : k.Holds r) :
    d.2.mem (r d.1) = true := by
  simp only [Rows.gives, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, ha, hs⟩ := h
  rw [← ha]; exact VS.sub_sound hs (hk e he)

/-- The alternatives `ks` give one of `ks'`. -/
def altsLe (ks ks' : List Rows) : Bool := ks.all fun k => ks'.any fun k' => k'.all k.gives

theorem Alts.mono {ks ks' : List Rows} {r : Ram} (h : altsLe ks ks' = true) (hk : Alts ks r) : Alts ks' r := by
  obtain ⟨k, hk, hr⟩ := hk
  have := List.all_eq_true.mp h k hk
  simp only [List.any_eq_true, List.all_eq_true] at this
  obtain ⟨k', hk', hall⟩ := this
  exact ⟨k', hk', fun d hd => Rows.gives_sound (hall d hd) hr⟩

/-- The cells an event may read: the world, the level, the mode, the mode's task and the player's engine routine (`$0E`,
for events such as a pipe entry). No segment proved with rows writes any of them. -/
def Seen4 : List UInt16 := [0x75C, 0x75F, 0x770, 0x772, 0x0E]

/-- A level's event reads only the cells of `Seen4`. -/
def Watch (S : Spec) : Prop := ∀ r r' : Ram, (∀ a ∈ Seen4, r' a = r a) → S.out r' = S.out r

/-- Rows and well-formed buffers. -/
def Inv (ks : List Rows) (x : Ram) : Prop := Alts ks x ∧ Committed 52 33 x

/-! ## The buffers -/

/-- All that records within 1-1's limits occupy. -/
def inBuf (a : UInt16) : Bool := (0x300 ≤ a && a ≤ 0x335) || (0x340 ≤ a && a ≤ 0x362)

theorem committed_same {x y : Ram} (h : ∀ a, inBuf a = true → y a = x a) (hx : Committed 52 33 x) : Committed 52 33 y := by
  have h1 : ∀ a : UInt16, 0x300 ≤ a → a ≤ 0x335 → y a = x a := fun a h1 h2 => h a (by simp [inBuf, h1, h2])
  have h2 : ∀ a : UInt16, 0x340 ≤ a → a ≤ 0x362 → y a = x a := fun a h1 h2 => h a (by simp [inBuf, h1, h2])
  have le {j m : Nat} (hm : m < 65536) (hj : j ≤ m) : j.toUInt16 ≤ m.toUInt16 := by
    rw [UInt16.le_iff_toNat_le]; simp; omega
  obtain ⟨⟨c1, l1⟩, n, c2, l2, o⟩ := hx
  refine ⟨?_, n, Reader.chain_congr c2 fun j _ hj => ?_, l2, by rw [h2 0x340 (by decide) (by decide)]; exact o⟩
  · rw [Buf1, h1 0x300 (by decide) (by decide)]
    refine ⟨Reader.chain_congr c1 fun j _ hj => ?_, l1⟩
    have := le (m := 52) (by decide) (by omega : j ≤ 52)
    revert this; generalize j.toUInt16 = u; intro hu
    change u ≤ 52 at hu
    exact h1 _ (by bv_decide) (by bv_decide)
  · have := le (m := 33) (by decide) (by omega : j ≤ 33)
    revert this; generalize j.toUInt16 = u; intro hu
    change u ≤ 33 at hu
    exact h2 _ (by bv_decide) (by bv_decide)


/-- A property of every cell of RAM, checked. -/
def every (f : UInt16 → Bool) : Bool := (List.range 0x800).all fun n => f n.toUInt16

theorem every_sound {f : UInt16 → Bool} (h : every f = true) {a : UInt16} (ha : a < 0x800) : f a = true := by
  have := List.all_eq_true.mp h a.toNat (List.mem_range.mpr (by simpa using UInt16.lt_iff_toNat_lt.mp ha))
  rwa [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this

theorem inBuf_lt {a : UInt16} (h : inBuf a = true) : a < 0x800 := by revert h; simp only [inBuf]; bv_decide

/-! ## Leaves -/

/-- The leaf leaves the cell alone. -/
def kept (L : Leaf.Spec) (a : UInt16) : Bool := a < 0x800 && !L.F a && !stackB L.s (L.depth + 2) a

/-- The rows before the leaf allow it to run. -/
def preOk (L : Leaf.Spec) (ks : List Rows) : Bool :=
  ks.all fun k => L.alts.any fun cs => (L.pre ++ cs).all k.gives

/-- The rows after it: kept ones, and the leaf's own. -/
def postOk (L : Leaf.Spec) (ks ks' : List Rows) : Bool :=
  ks.all fun k => L.qalts.all fun cs => ks'.any fun k' => k'.all fun d =>
    (kept L d.1 && k.gives d) || Rows.gives (L.pre ++ cs) d

/-- The leaf protects what the event reads. -/
def quietOk (L : Leaf.Spec) : Bool := Seen4.all L.cfg.protFn

theorem leafPre_of {L : Leaf.Spec} {ks : List Rows} (h : preOk L ks = true) : LeafPre (Inv ks) L := by
  rintro x ⟨⟨k, hk, hr⟩, _⟩
  have := List.all_eq_true.mp h k hk
  simp only [List.any_eq_true, List.all_eq_true] at this
  obtain ⟨cs, hcs, hall⟩ := this
  exact ⟨cs, hcs, fun d hd => Rows.gives_sound (hall d hd) hr⟩

theorem kept_frame {L : Leaf.Spec} {x y : Ram}
    (hfr : ∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a) {a : UInt16}
    (ha : kept L a = true) : y a = x a := by
  simp only [kept, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha
  refine hfr a ha.1.1 ha.1.2 fun hs => ?_
  rw [(stackB_iff _ _ _).mpr hs] at ha; cases ha.2

/-- The rows survive a leaf; the buffers are a separate matter. -/
theorem clear_keeps {L : Leaf.Spec} {ks ks' : List Rows} (h : postOk L ks ks' = true)
    (hb : ∀ x y, Committed 52 33 x → L.Q x y →
      (∀ a, a < 0x800 → L.F a = false → ¬ stackArea L.s (L.depth + 2) a → y a = x a) → Committed 52 33 y) :
    LeafKeeps2 (Inv ks) (Inv ks') L := by
  rintro x y ⟨⟨k, hk, hr⟩, hc⟩ hQ hfr
  refine ⟨?_, hb x y hc hQ hfr⟩
  obtain ⟨cs, hcs, hq⟩ := hQ
  have := List.all_eq_true.mp (List.all_eq_true.mp h k hk) cs hcs
  simp only [List.any_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at this
  obtain ⟨k', hk', hall⟩ := this
  refine ⟨k', hk', fun d hd => ?_⟩
  rcases hall d hd with ⟨a, b⟩ | b
  · rw [kept_frame hfr a]; exact Rows.gives_sound b hr
  · exact Rows.gives_sound b hq

theorem leafKeeps_of {L : Leaf.Spec} {ks ks' : List Rows} (h : postOk L ks ks' = true)
    (hb : every (fun a => !inBuf a || kept L a) = true) : LeafKeeps2 (Inv ks) (Inv ks') L :=
  clear_keeps h fun x y hc _ hfr => committed_same (fun a ha => kept_frame hfr (by
    have := every_sound hb (inBuf_lt ha)
    simpa [ha] using this)) hc

/-- The facts about a leaf itself that make it usable between stages. -/
def leafFit (V : List UInt16) (L : Leaf.Spec) : Bool :=
  leafAway V L && L.mcellOk && L.frameOut && L.domOut && L.regsTop && quietOk L

/-- **One leaf between two states.** -/
def leafOk (V : List UInt16) (L : Leaf.Spec) (ks ks' : List Rows) : Bool :=
  leafFit V L && preOk L ks && postOk L ks ks' && every fun a => !inBuf a || kept L a

section Step
variable {S : Spec} {V : List UInt16} {r : Ram} {c : Plan.Core} {ks ks' : List Rows}

theorem quiet_of_stage (watch : Watch S) (out : S.out r = false) {I : Ram → Prop} {pc : UInt16} {s : UInt8}
    (h : Stage I r pc s c) : S.out c.p.ram = false := by
  rw [watch r c.p.ram fun a ha => h.agree a ?_]; exact out
  simp only [Seen4, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide

theorem quiet_of {prot : UInt16 → Bool} (watch : Watch S) (hq : Seen4.all prot = true) (out : S.out c.p.ram = false) :
    ∀ r : Ram, (∀ i, prot i = true → r i = c.p.ram i) → S.out r = false := fun r hr => by
  rw [watch c.p.ram r fun a ha => hr a (List.all_eq_true.mp hq a ha)]; exact out

/-- A checked leaf between any two invariants. -/
theorem Thru.leafWith {L : Leaf.Spec} {I I' : Ram → Prop} (check : L.check = true) (fit : leafFit V L = true)
    (pre : LeafPre I L) (keeps : LeafKeeps2 I I' L) (watch : Watch S)
    (out : S.out r = false) (h : Stage I r L.site L.s c) (hso : L.sOut = L.s := by rfl) :
    Thru S V c (Stage I' r L.stop L.s) := by
  simp only [leafFit, Bool.and_eq_true] at fit
  obtain ⟨⟨⟨⟨⟨away, o1⟩, o2⟩, o3⟩, o4⟩, hq⟩ := fit
  exact (Thru.of_leaf (S := S) (V := V) check away h.here (L.R_of_top o4 _) (pre _ h.inv)
    (quiet_of watch hq (quiet_of_stage watch out h))).first (fun c' x => x.here.pc)
    (stage_of_spec2 L check o1 o2 o3 o4 pre keeps r hso) h

/-- **A routine with a checked leaf.** -/
theorem Thru.leaf {L : Leaf.Spec} (check : L.check = true) (ok : leafOk V L ks ks' = true) (watch : Watch S)
    (out : S.out r = false) (h : Stage (Inv ks) r L.site L.s c) (hso : L.sOut = L.s := by rfl) :
    Thru S V c (Stage (Inv ks') r L.stop L.s) := by
  simp only [leafOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨fit, o5⟩, o6⟩, o7⟩ := ok
  exact Thru.leafWith check fit (leafPre_of o5) (leafKeeps_of o6 o7) watch out h hso

/-- The same for a leaf that ends with another stack pointer. -/
theorem Thru.leafS {L : Leaf.Spec} (s' : UInt8) (check : L.checkS s' = true) (ok : leafOk V L ks ks' = true)
    (hsub : ((frameS s').all fun e => (frameS L.s).contains e) = true) (watch : Watch S)
    (out : S.out r = false) (h : Stage (Inv ks) r L.site L.s c) : Thru S V c (Stage (Inv ks') r L.stop s') := by
  simp only [leafOk, leafFit, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨away, o1⟩, o2⟩, o3⟩, o4⟩, hq⟩, o5⟩, o6⟩, o7⟩ := ok
  have run := Thru.of_leafS (S := S) (V := V) check away h.here (L.R_of_top o4 _) (leafPre_of o5 _ h.inv)
    (quiet_of watch hq (quiet_of_stage watch out h))
  exact run.first (fun c' x => x.here.pc) (stage_of_specS L s' check o1 o2 o3 o4 hsub (leafPre_of o5) (leafKeeps_of o6 o7) r) h

/-! ## Facts about the reference -/

/-- The rows with facts about the game's cells added. -/
def know (mk : Rows) (ks : List Rows) : List Rows := ks.map (mk ++ ·)

/-- What is known of the reference is known of RAM, on the game's cells. -/
theorem stage_know {mk : Rows} {pc : UInt16} {s : UInt8} (hm : (mk.all fun d => Mcell d.1) = true) (hr : mk.Holds r)
    (h : Stage (Inv ks) r pc s c) : Stage (Inv (know mk ks)) r pc s c := by
  obtain ⟨⟨k, hk, hk'⟩, hc⟩ := h.inv
  refine ⟨h.here, h.agree, ⟨⟨_, List.mem_map_of_mem hk, fun d hd => ?_⟩, hc⟩, h.frm⟩
  rcases List.mem_append.1 hd with hd | hd
  · rw [h.agree d.1 (List.all_eq_true.mp hm d hd)]; exact hr d hd
  · exact hk' d hd

theorem stage_mono {pc : UInt16} {s : UInt8} (le : altsLe ks ks' = true) (h : Stage (Inv ks) r pc s c) :
    Stage (Inv ks') r pc s c := ⟨h.here, h.agree, ⟨h.inv.1.mono le, h.inv.2⟩, h.frm⟩

/-! ## Routines proved another way -/

/-- The rows and the callers' return addresses. -/
def withFrame (s : UInt8) (k : Rows) : Rows := k ++ (frameS s).map fun e => (e.1, VS.set [e.2])

/-- A small table that shows a routine from `a` (`S = s`) to `b` is sound from the rows `ks`. -/
def tabOk (V : List UInt16) (cfg : Config.C) (a : UInt16) (s : UInt8) (b : UInt16) (ks : List Rows) : Bool :=
  let T := cfg.tableWith Slice.G0 Smb.prg
  regionOk (b :: V) cfg.exitFn cfg.protFn Slice.G0 T && cfg.exit == [b] && Seen4.all cfg.protFn &&
  ks.all fun k => cfg.entries.any fun e => entryIn Slice.G0 T e && e.pc == a && e.s == s && topB e.a && topB e.x &&
    topB e.y && pI.sub e.p && e.cells.all (withFrame s k).gives

/-- The run through a routine is sound. -/
theorem Thru.table {cfg : Config.C} {a b : UInt16} {s : UInt8} {C : Ram → Prop} (ok : tabOk V cfg a s b ks = true)
    (watch : Watch S) (out : S.out r = false) (h : Stage (fun x => Alts ks x ∧ C x) r a s c) :
    Thru S (b :: V) c fun c' => c'.p.regs.pc = b := by
  simp only [tabOk, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨hreg, hex⟩, hq⟩, hent⟩ := ok
  obtain ⟨⟨k, hk, hr⟩, _⟩ := h.inv
  have := List.all_eq_true.mp hent k hk
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
  obtain ⟨e, he, ⟨⟨⟨⟨⟨⟨hin, hpc⟩, hs⟩, ha⟩, hx⟩, hy⟩, hp⟩, hcells⟩ := this
  have hf : (withFrame s k).Holds c.p.ram := by
    intro d hd
    simp only [withFrame, List.mem_append, List.mem_map] at hd
    rcases hd with hd | ⟨e, he, rfl⟩
    · exact hr d hd
    · simp [VS.mem, h.frm e he]
  have hold : Holds cfg.protFn Slice.G0 c.p.ram e c.p :=
    { pc := h.here.pc.trans hpc.symm, sp := h.here.sp.trans hs.symm, a := by rw [eq_top_of_topB ha]; rfl
      x := by rw [eq_top_of_topB hx]; rfl, y := by rw [eq_top_of_topB hy]; rfl
      p := VS.sub_sound hp (pI_mem _ h.here.i), i := h.here.i, bad := h.here.bad
      cells := fun d hd => Rows.gives_sound (hcells d hd) hf, glob := fun _ => rfl, frame := fun _ _ => rfl }
  exact (Thru.of_table hreg hin h.here.code h.here.nmiOff hold (fun _ _ _ => assumedOk_of_top rfl rfl _)
    (quiet_of watch hq (quiet_of_stage watch out h))).mono fun c' x => by simpa [Config.C.exitFn, hex] using x.pc

/-- **A routine with a staged theorem** and a small table. The table may use the facts `mk` about the
reference. -/
theorem Thru.staged {cfg : Config.C} {a b : UInt16} {s : UInt8} {W : List UInt16} {Z : Plan.Core → Prop}
    (mk : Rows) (hr : mk.Holds r) (ok : tabOk V cfg a s b (know mk ks) = true)
    (piece : Run (Stage (Inv ks) r a s) W b Z) (watch : Watch S) (out : S.out r = false) (h : Stage (Inv ks) r a s c)
    (hm : (mk.all fun d => Mcell d.1) = true := by decide) : Thru S V c Z :=
  (Thru.table ok watch out (stage_know hm hr h)).first (fun _ e => e) piece h

theorem Thru.stagedC {cfg : Config.C} {a b : UInt16} {s : UInt8} {W : List UInt16} {Z : Plan.Core → Prop}
    (mk : Rows) (hr : mk.Holds r) (ok : tabOk V cfg a s b (know mk ks) = true)
    (piece : RunC (Stage (Inv ks) r a s) W b Z) (watch : Watch S)
    (lim : ∀ x, S.ok x = true → cleanRam x = true) (out : S.out r = false) (h : Stage (Inv ks) r a s c)
    (hm : (mk.all fun d => Mcell d.1) = true := by decide) : Thru S V c Z :=
  (Thru.table ok watch out (stage_know hm hr h)).firstC (fun _ e => e) piece h lim

/-- The same when the table uses only facts about the reference: one check for every level. -/
theorem Thru.freeRun {cfg : Config.C} {a b : UInt16} {s : UInt8} {I : Ram → Prop} (mk : Rows) (hr : mk.Holds r)
    (ok : tabOk V cfg a s b [mk] = true) (watch : Watch S) (out : S.out r = false) (h : Stage I r a s c)
    (hm : (mk.all fun d => Mcell d.1) = true := by decide) : Thru S (b :: V) c fun c' => c'.p.regs.pc = b :=
  Thru.table (C := fun _ => True) ok watch out ⟨h.here, h.agree, ⟨⟨mk, List.mem_singleton.2 rfl, fun d hd => by
    rw [h.agree d.1 (List.all_eq_true.mp hm d hd)]; exact hr d hd⟩, trivial⟩, h.frm⟩

theorem Thru.free {cfg : Config.C} {a b : UInt16} {s : UInt8} {W : List UInt16} {I : Ram → Prop} {Z : Plan.Core → Prop}
    (mk : Rows) (hr : mk.Holds r) (ok : tabOk V cfg a s b [mk] = true) (piece : Run (Stage I r a s) W b Z) (watch : Watch S)
    (out : S.out r = false) (h : Stage I r a s c) (hm : (mk.all fun d => Mcell d.1) = true := by decide) : Thru S V c Z :=
  (Thru.freeRun mk hr ok watch out h hm).first (fun _ e => e) piece h

/-- A routine whose contract is a `SegOk`, with the watched cells followed separately. -/
theorem Thru.of_seg {P : Plan.Core → Prop} {D : UInt16 → Bool} {b : UInt16} {Z : Plan.Core → Plan.Core → Prop}
    (seg : SegOk P D b Z) (away : ∀ a, D a = true → a ≠ 0x8178 ∧ a ≠ Plan.idlePC ∧ a ≠ b ∧ a ∉ V) (hp : P c)
    (quiet : ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), t.core = c → ∀ k, (∀ j, j < k → pcAt t j ≠ b) →
      S.out (Plan.Mach.run k t).p.ram = false) : Thru S V c (Z c) := by
  intro δ _ t e k _
  subst e
  have sound : ∀ m, (∀ j, j < m → pcAt t j ≠ b) → Sound S V t m := fun m first =>
    ⟨fun j hj => (seg δ t hp j fun i hi => first i (by omega)).1, fun j hj => quiet δ t rfl j fun i hi => first i (by omega),
      fun j hj => ((seg δ t hp m first).2.1 j hj).1, fun j hj => by
        obtain ⟨a1, a2, _, a4⟩ := away _ ((seg δ t hp m first).2.1 j hj).2
        exact ⟨a1, a2, a4⟩⟩
  classical
  by_cases hit : ∃ m, m ≤ k ∧ pcAt t m = b
  · obtain ⟨m, hm, pc, first⟩ := Slice.first_hit k hit
    exact Or.inr ⟨m, hm, sound m first, (seg δ t hp m first).2.2 pc⟩
  · have none : ∀ j, j ≤ k → pcAt t j ≠ b := fun j hj e => hit ⟨j, hj, e⟩
    obtain ⟨a1, a2, _, _⟩ := away _ ((seg δ t hp (k + 1) fun j hj => none j (by omega)).2.1 k (by omega)).2
    exact Or.inl ⟨sound k fun j hj => none j (by omega), a1, a2⟩

/-! ## Functions of RAM -/

/-- A routine that computes `f` and writes at most `wr` takes the rows `ks` to `ks'`. `new` are rows it
establishes. -/
def fnOk (wr : UInt16 → Bool) (ks ks' : List Rows) (new : Rows) : Bool :=
  ks.all (fun k => ks'.any fun k' => k'.all fun d => d.1 < 0x800 && !junkB d.1 &&
    ((!wr d.1 && k.gives d) || new.gives d)) && every fun a => !inBuf a || (!wr a && !junkB a)

/-- `FnKeeps` between two invariants. -/
theorem fnKeeps_of {f : Ram → Ram} {wr : UInt16 → Bool} {new : Rows} (ok : fnOk wr ks ks' new = true)
    (frame : ∀ x i, wr i = false → f x i = x i) (hnew : ∀ x, Alts ks x → new.Holds (f x)) :
    ∀ x y, Inv ks x → Agree Junk y (f x) → Inv ks' y := by
  rintro x y ⟨hx, hc⟩ hy
  simp only [fnOk, Bool.and_eq_true] at ok
  have hh := hnew x hx
  obtain ⟨k, hk, hr⟩ := hx
  have := List.all_eq_true.mp ok.1 k hk
  simp only [List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  obtain ⟨k', hk', hall⟩ := this
  refine ⟨⟨k', hk', fun d hd => ?_⟩, committed_same (fun a ha => ?_) hc⟩
  · obtain ⟨⟨_, j⟩, h⟩ := hall d hd
    rw [hy _ (not_junk j)]
    rcases h with ⟨w, g⟩ | g
    · rw [frame _ _ w]; exact Rows.gives_sound g hr
    · exact Rows.gives_sound g hh
  · have := every_sound ok.2 (inBuf_lt ha)
    simp only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [hy _ (not_junk this.2), frame _ _ this.1]

/-- **A routine that computes a function of RAM.** -/
theorem Thru.fn {cfg : Config.C} {a b : UInt16} {s s' : UInt8} {C : Ram → Prop} {D : UInt16 → Bool} {f : Ram → Ram}
    {wr : UInt16 → Bool} {new : Rows} (ok : tabOk V cfg a s b ks = true) (keeps : fnOk wr ks ks' new = true)
    (seg : SegOk (fun c => At a s c ∧ C c.p.ram) D b
      (fun c c' => At b s' c' ∧ Agree Junk c'.p.ram (f c.p.ram) ∧ Above s' c.p.ram c'.p.ram))
    (resp : RespM f) (frame : ∀ x i, wr i = false → f x i = x i) (hnew : ∀ x, Alts ks x → new.Holds (f x))
    (hC : ∀ x, Inv ks x → AgreeM x r → FrameOk s x → C x)
    (watch : Watch S) (out : S.out r = false) (h : Stage (Inv ks) r a s c)
    (hsub : ∀ e ∈ frameS s', e ∈ frameS s := by decide) : Thru S V c (Stage (Inv ks') (f r) b s') := by
  have t := (Thru.table ok watch out h).segOk seg ⟨h.here, hC _ h.inv h.agree h.frm⟩ List.mem_cons_self fun _ e => e
  refine (t.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun c' ⟨_, hat, hag, hab⟩ =>
    ⟨hat, (agreeM_of_agree hag).trans (resp _ _ h.agree), fnKeeps_of keeps frame hnew _ _ h.inv hag, fun e he => ?_⟩
  obtain ⟨h1, h2, -⟩ := frameS_above s' e he
  rw [hab _ h1 h2]; exact h.frm e (hsub e he)
end Step

#print axioms Thru.leaf
end Smb.Level
