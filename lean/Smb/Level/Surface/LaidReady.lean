import Smb.Level.Surface.LaidHurt

/-!
# `Laid.hurts` for whoever may have been hit on the floor

`Laid.hurts` asks for `Upright`, so for `Grounded`. A Mario who was hit while he stood is not `Grounded` for some frames (`Stuck`, `Primed` in `PerchState.lean`). All that is needed of his height is where it is behind his
routine: `Readied`. The proofs are those of `LaidHurt.lean`, with `Readied` in place of `Upright` (`Upright.ready`).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Level.Stride (pace q32)
open Smb.Bound.SpeedLink (HC hc)

variable {c c' : Plan.Core}

/-- **His height behind his routine**: above the screen, above the floor, or at most 4 pixels in it. -/
def Readied (r : Ram) : Prop := (r 0x70B = 0 → Awaits Play.Stepped Bed.heights r) ∧ (r 0x70B = 1 → Awaits Sizing Rest.stands r)
theorem Upright.ready {r : Ram} (u : Upright r) (g : Hale r) (n : r 0x0E ≠ 0x0B ∧ r 0x0E ≠ 7) (land : r 0x74E ≠ 0) : Readied r := ⟨fun z => u.ahead g n z land, fun _ => u.stays g⟩

/-- **The frame in one area.** -/
theorem Rest.readied {A : Area} {s0 top b l : Nat} {k : A.Kit s0 top} (K : A.Smarts k Bed.heights Rest.stands) (lane : k.lane = 3155) (sp : A.spec = oneOne) (fl : (gAt A.G 0x74E).sub (.set [1]) = true)
    (he : Entry A.Between c) (h : Hurts c.p.ram) (hB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1) (g : Hale c.p.ram) (u : Readied c.p.ram) (short : pace c.p.ram < 806912)
    (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) (q : Keel 0 c.p.ram) (n : c.p.ram 0x72C ≠ A.listEnd ∧ c.p.ram 0x72C ≠ 0xFF)
    (o : ∀ x, A.Mem x → x 0x72C = 0x62 → 202 ≤ Smb.Sum.column x) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧
      Entry (fun r => A.Between r ∧ HurtWent c.p.ram r ∧ HurtStill c.p.ram r ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r ∧ Keel 0 r) c' := by
  rw [← sp]
  rcases hB with z | z
  · have x := K.frame_of K.moves (fun _ => trivial) he h z g (fine_step (b := b) g z (by rw [h.1]; decide) T q hl) (by rw [lane]; omega) T hb hl
      (u.1 z) q n o
    exact ⟨x.1, fun m c' t => have ⟨one, e⟩ := x.2 m c' t; ⟨one, { e with ram := ⟨e.ram.1, .inl ⟨z, e.ram.2.went⟩, e.ram.2.alive, e.ram.2.truck, e.ram.2.keel⟩ }⟩⟩
  · have x := K.frame_of K.sizes (fun _ => trivial) he h z g (fine_stay (b := b) g T q hl) (by rw [lane]; omega) T hb hl (u.2 z) q n o
    exact ⟨x.1, fun m c' t => have ⟨one, e⟩ := x.2 m c' t; ⟨one, { e with ram := ⟨e.ram.1, .inr ⟨z, e.ram.2.went⟩, e.ram.2.alive, e.ram.2.truck, e.ram.2.keel⟩ }⟩⟩

open Rest Bed in
/-- **`Laid.hurts` from `Readied`**. -/
theorem Laid.readied (h : Laid c) (H : Hurts c.p.ram) (hB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1) (u : Readied c.p.ram) (short : pace c.p.ram < 806912) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧ HurtWent c.p.ram c'.p.ram ∧
      (c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ c'.p.ram 0x0E = 0xA ∧ pace c'.p.ram ≤ pace c.p.ram + 768) := by
  have g := h.timely.keel
  have gap := g.gap
  have few := keel_few g
  have fin := h.opened.fin
  -- behind the frame the screen's edge is left of the lane
  have left {r : Ram} (p : pace r ≤ pace c.p.ram + 768) : Scroll.screen r ≤ 3155 := by have := screen_pace r; omega
  rcases h.ride with ⟨w, ld, le⟩ | w
  · have E := Due.dried_entry Due.dried_walk w.entry h.timely.dry
    have B : bareSheet.Holds c.p.ram := by
      have far := ld.2
      rcases h.opened with ⟨e, i, hi, k⟩ | ⟨e, i, hi, k⟩
      · have q := (placed_end (List.all_eq_true.1 Open.soon_placed i hi) k).1
        have hi : 0 ≤ i ∧ i ≤ 84 := Sheet.mem_calls.1 hi
        have := (end_facts (i := i) (by omega)).2.2.2.1
        exact turned (List.all_eq_true.1 to_bare i (List.mem_range.2 (by omega))) E.ram.mem.glob e k
      · have q := (placed_end (List.all_eq_true.1 Open.last_placed i hi) k).1
        have hi : 73 ≤ i ∧ i ≤ 156 := Sheet.mem_calls.1 hi
        have := (end_facts (i := i) (by omega)).2.2.2.2.2
        omega
    have ld' : Play.Behind lullWalk.listEnd 3066 c.p.ram := by rw [Rest.walk_end.1]; exact Smb.Level.Surface.walk_end ▸ ld
    have x := Rest.readied (k := Rest.walkKit) (b := 3066) (l := 3155) walk_smart rfl Rest.walk_spec lands.1 (sheet_entry lull_walk E B) H hB h.hale u short
      ⟨fun _ => ld', fun _ => le, w.low, w.high⟩ (fun _ => by decide) (by decide) g ⟨ld'.1, fin⟩ fun x m => (sheet_mem lull_walk).1 m |>.2 |> over_of bare_placed (by decide)
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, e⟩ := x.2 m c' t
    obtain ⟨M, e', i, hi, k⟩ := (sheet_mem lull_walk).1 e.ram.1.mem
    have hi : 0 ≤ i ∧ i ≤ 32 := Sheet.mem_calls.1 hi
    have O : Opened c'.p.ram := .inl (turned (List.all_eq_true.1 of_bare i (List.mem_range.2 (by omega))) (fun _ => rfl) e' k)
    obtain ⟨W, D⟩ := (Due.dried Due.dried_walk).1 M
    obtain ⟨went, al, T, K⟩ := e.ram.2
    refine ⟨m1, O.mapping ⟨K, D⟩, O, went, al.imp id fun ⟨hale, p, does⟩ => ⟨⟨?_, ⟨K, D⟩, O⟩, does, p⟩⟩
    have a : Riding walk Hale 0 3155 c' := ⟨{ e with ram := ⟨W, e.ram.1.two, e.ram.1.decimal⟩ }, Entry.aligned x.1 t e (flags_a5 walk_flags W), hale, T.low, left p⟩
    have ld2 : Play.Behind lullWalk.listEnd 3069 c'.p.ram := T.load trivial
    rw [Rest.walk_end.1] at ld2
    have le2 : Lead 384 c'.p.ram := T.lead trivial
    by_cases h8 : ahead c'.p.ram ≤ 3066
    · exact .first a (Smb.Level.Surface.walk_end ▸ ⟨ld2.1, h8⟩) le2
    · exact .second ⟨a.entry.widen walk_near, a.aligned, hale, by unfold Lead at le2; omega, a.high⟩
  · have E := Due.dried_entry Due.dried_near w.entry h.timely.dry
    have done {A : Area} {S : Sheet} {s0 : Nat} {m : Nat} {c' : Plan.Core} {T : Ram → Prop} (ok : sheetOk Due.dryNear A S = true) (x : Safe oneOne c) (t : Tick oneOne c m c')
        (e : Entry (fun r => A.Between r ∧ T r) c') (O : Opened c'.p.ram) (K : Keel 0 c'.p.ram) (low : 2683 ≤ Scroll.screen c'.p.ram) (al : HurtStill c.p.ram c'.p.ram) :
        Mapping c'.p.ram ∧ (c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ c'.p.ram 0x0E = 0xA ∧ pace c'.p.ram ≤ pace c.p.ram + 768) := by
      obtain ⟨W, D⟩ := (Due.dried Due.dried_near).1 ((sheet_mem ok).1 e.ram.1.mem).1
      exact ⟨O.mapping ⟨K, D⟩, al.imp id fun ⟨hale, p, does⟩ => ⟨⟨.second ⟨{ e with ram := ⟨W, e.ram.1.two, e.ram.1.decimal⟩ },
        Entry.aligned x t e (flags_a5 near_flags W), hale, low, left p⟩, ⟨K, D⟩, O⟩, does, p⟩⟩
    rcases h.opened.sort few with ⟨s, far⟩ | ⟨s, far⟩
    · have x := Rest.readied (k := soonKit) (b := 3263) (l := 3155) soon_smart rfl Rest.soon_spec lands.2.1 (sheet_entry lull_soon E s) H hB h.hale u short
        ⟨fun _ => ⟨by rw [Rest.soon_end.1]; exact fin, far⟩, fun _ => Nat.le_of_eq gap, w.low, w.high⟩ (fun _ => by decide) (by decide) g ⟨by rw [Rest.soon_end.1]; exact fin, fin⟩
        fun x m => Opened.over (.inl ((sheet_mem lull_soon).1 m).2)
      refine ⟨x.1, fun m c' t => ?_⟩
      obtain ⟨m1, e⟩ := x.2 m c' t
      have O : Opened c'.p.ram := .inl ((sheet_mem lull_soon).1 e.ram.1.mem).2
      obtain ⟨went, al, T, K⟩ := e.ram.2
      have d := done (s0 := 0) lull_soon x.1 t e O K T.low al
      exact ⟨m1, d.1, O, went, d.2⟩
    · have x := Rest.readied (k := lastKit) (b := 3539) (l := 3155) last_smart rfl Rest.last_spec lands.2.2 (sheet_entry lull_last E s) H hB h.hale u short
        ⟨fun _ => ⟨by rw [Rest.last_end.1]; exact fin, by have := w.high; omega⟩, fun _ => Nat.le_of_eq gap, by omega, w.high⟩ (fun _ => by decide) (by decide) g
        ⟨by rw [Rest.last_end.1]; exact fin, fin⟩ fun x m => Opened.over (.inr ((sheet_mem lull_last).1 m).2)
      refine ⟨x.1, fun m c' t => ?_⟩
      obtain ⟨m1, e⟩ := x.2 m c' t
      have O : Opened c'.p.ram := .inr ((sheet_mem lull_last).1 e.ram.1.mem).2
      obtain ⟨went, al, T, K⟩ := e.ram.2
      have low : 2880 ≤ Scroll.screen c'.p.ram := T.low
      have d := done (s0 := 0) lull_last x.1 t e O K (by omega) al
      exact ⟨m1, d.1, O, went, d.2⟩

#print axioms Laid.readied
end Smb.Level.Surface
