import Smb.Level.Room.WideFrame
import Smb.Level.Room.Brought

/-!
# The bonus room with either player and any size: one frame at least, two ways out

`room_leg_two`: from the first control in the room every handler run is safe until he is in the mouth of the side pipe (`Siding`) or has fallen
out of the picture (`$0E = 6`), one frame later at the earliest. The game timer does not run out before the deadline.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc pos16)

/-! ## `roomWide` between the other areas -/
private theorem wide_in_kept : ((List.range 0x800).all fun a => (gAt roomWide.G a.toUInt16).sub (gAt keptRoom.G a.toUInt16)) = true := by native_decide
private theorem kept_size : keptRoom.G.size ≤ 0x800 := by native_decide
private theorem wide_sets : (tenCells ++ [((0x759 : UInt16), VS.set [0]), (0x752, .set [0]), (0x75B, .set [0]), (0x30, slotSet), (0x31, slotSet), (0x32, slotSet)]).all
    (fun d => (gAt roomWide.G d.1).sub d.2) = true := by native_decide
private theorem coin_row : (roomWide.rels[8]!.vals == [[coinSet, coinSet, coinSet]] && roomWide.rels[8]!.cs == [0x30, 0x31, 0x32]) = true ∧
    8 < roomWide.rels.size := by native_decide

section
attribute [local irreducible] paint openRoom

theorem rel_below {R : Array Tie} {t u : Tie} {n : Nat} (hn : n < R.size) : ((R.push t).push u)[n]! = R[n]! := by
  have s1 : (R.push t).size = R.size + 1 := Array.size_push ..
  have s2 : ((R.push t).push u).size = R.size + 1 + 1 := by rw [Array.size_push, s1]
  rw [getElem!_pos _ n (by omega), Array.getElem_push_lt (by omega), Array.getElem_push_lt hn, ← getElem!_pos R n hn]

/-- An area with fewer relations. -/
theorem without_rows {A : Area} {s : String} {g g' : Global} {t u : Tie} {r : Ram}
    (m : Area.Mem { A with text := s, G := g, rels := (A.rels.push t).push u } r) (h : ∀ a, (gAt g' a).mem (r a) = true) :
    Area.Mem { A with G := g' } r := by
  refine ⟨m.base, h, fun n hn => ?_⟩
  have hn : n < A.rels.size := hn
  have k := m.rel n (by
    show n < ((A.rels.push t).push u).size
    rw [Array.size_push, Array.size_push]; omega)
  have k : RelOk ((A.rels.push t).push u)[n]! r := k
  rw [rel_below hn] at k
  exact k

theorem wide_glob {r : Ram} (g : ∀ a, (gAt roomWide.G a).mem (r a) = true) (a : UInt16) : (gAt keptRoom.G a).mem (r a) = true := by
  by_cases h : a < 0x800
  · have k := List.all_eq_true.1 wide_in_kept a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 h))
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
    exact VS.sub_sound k (g a)
  · rw [gAt_out kept_size h]; rfl

theorem wide_kept {r : Ram} (m : roomWide.Mem r) : keptRoom.Mem r := without_rows (A := openRoom) m (wide_glob m.glob)

theorem wide_kept_entry {c : Plan.Core} (e : Entry roomWide.Between c) : Entry keptRoom.Between c :=
  { e with ram := ⟨wide_kept e.ram.mem, e.ram.two, e.ram.decimal⟩ }
end

section
attribute [local irreducible] roomWide

theorem wide_digits {r : Ram} (m : roomWide.Mem r) : Decimal r := by
  have k {a : UInt16} (h : (a, tenSet) ∈ tenCells) : r a ≤ 9 :=
    ten_mem.1 (VS.sub_sound (List.all_eq_true.1 wide_sets (a, tenSet) (List.mem_append_left _ h)) (m.glob a))
  exact ⟨k (by simp [tenCells, digitSets]), k (by simp [tenCells, digitSets]), k (by simp [tenCells, digitSets])⟩

theorem wide_up {r : Ram} (m : roomWide.Mem r) : r 0x759 = 0 := by
  simpa [VS.mem] using VS.sub_sound (List.all_eq_true.1 wide_sets (0x759, .set [0]) (by simp)) (m.glob 0x759)
end

theorem wide_coins {r : Ram} (m : roomWide.Mem r) : coinSet.mem (r 0x30) = true ∧ coinSet.mem (r 0x31) = true ∧ coinSet.mem (r 0x32) = true := by
  have h : RelOk coinTie r := by
    have k := m.rel 8 coin_row.2
    have e : roomWide.rels[8]! = coinTie := by
      show ((openRoom.rels.push clearRow).push coinTie)[8]! = coinTie
      have s : (openRoom.rels.push clearRow).size = 8 := by native_decide
      rw [getElem!_pos _ _ (by rw [Array.size_push, s]; omega)]
      simp [Array.getElem_push, s]
    rwa [e] at k
  obtain ⟨⟨row, hr, hd⟩, _⟩ := h
  have hr : row ∈ ([[(0x30, coinSet), (0x31, coinSet), (0x32, coinSet)]] : List Cells) := hr
  rw [List.mem_singleton] at hr
  subst hr
  have hd : ∀ d ∈ [((0x30 : UInt16), coinSet), (0x31, coinSet), (0x32, coinSet)], d.2.mem (r d.1) = true := hd
  exact ⟨hd (0x30, coinSet) (by simp), hd (0x31, coinSet) (by simp), hd (0x32, coinSet) (by simp)⟩

/-- He has fallen out of the picture. -/
structure Dropped (c : Plan.Core) : Prop where
  entry : Entry keptRoom.Between c
  six : c.p.ram 0x0E = 6
  up : c.p.ram 0x759 = 0
  alt : c.p.ram 0x752 = 0
  page : c.p.ram 0x75B = 0

theorem dropped_of {c : Plan.Core} (e : Entry roomWide.Between c) (six : c.p.ram 0x0E = 6) : Dropped c := by
  have z {a : UInt16} (ha : (a, VS.set [0]) ∈ [((0x759 : UInt16), VS.set [0]), (0x752, .set [0]), (0x75B, .set [0])]) : c.p.ram a = 0 := by
    have k := VS.sub_sound (List.all_eq_true.1 wide_sets (a, .set [0]) (List.mem_append_right _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with h | h | h <;> simp [h]))) (e.ram.mem.glob a)
    simpa [VS.mem] using k
  exact ⟨wide_kept_entry e, six, z (by simp), z (by simp), z (by simp)⟩

/-! ## The start -/
private theorem slots_small : ([0x30, 0x31, 0x32] : List UInt16).all (fun a => slotSet.mem 0 && coinSet.mem 0 && a == a) = true := by native_decide

section
attribute [local irreducible] paint tidy calm mouthCells carried
/-- **The first control in the room fits `roomWide`.** -/
theorem RoomStart.entry_wide {c : Plan.Core} (h : RoomStart c) (d : Decimal c.p.ram) (car : ∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) :
    Entry roomWide.Between c := by
  have e := h.entry_calm d.tens
  have z := calm_zero e.ram.mem
  have z30 : c.p.ram 0x30 = 0 := z (0x30, .set [0]) (by simp [calmCells])
  have z31 : c.p.ram 0x31 = 0 := z (0x31, .set [0]) (by simp [calmCells])
  have z32 : c.p.ram 0x32 = 0 := z (0x32, .set [0]) (by simp [calmCells])
  have s0 : slotSet.mem 0 = true := by native_decide
  have c0 : coinSet.mem 0 = true := by native_decide
  have m : roomWide.Mem c.p.ram := by
    refine with_row (painted (calm_tidy e.ram.mem) fun d hd => ?_) ⟨⟨_, List.mem_singleton.2 rfl, fun d hd => ?_⟩, fun h => (by cases h)⟩
    · simp only [wideCells, roomKept, List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hd
      have at_ {x : UInt16 × VS} (hx : x ∈ ((0x759, VS.set [0]) :: (0x6DE, .set [0]) :: (0x752, .set [0]) :: (0x75B, .set [0]) :: [(0x1FD, VS.set [0xA5]), (0x750, .set [0xA5]), (0x751, .set [0x0A])] ++ mouthCells)) :
          x.2.mem (c.p.ram x.1) = true := VS.sub_sound (List.all_eq_true.1 mouth_start x hx) (h.fits.glob x.1)
      rcases hd with rfl | rfl | rfl | rfl | rfl | ((hd | hd) | rfl | rfl | rfl) | rfl | rfl
      · exact at_ (by simp)
      · have : c.p.ram 0x6DE = 0 := by simpa [VS.mem] using at_ (x := (0x6DE, .set [0])) (by simp)
        simp [VS.mem, this]
      · exact at_ (by simp)
      · exact at_ (by simp)
      · exact at_ (by simp)
      · exact car d hd
      · exact at_ (by simp [hd])
      · show slotSet.mem (c.p.ram 0x30) = true; rw [z30]; exact s0
      · show slotSet.mem (c.p.ram 0x31) = true; rw [z31]; exact s0
      · show slotSet.mem (c.p.ram 0x32) = true; rw [z32]; exact s0
      · exact at_ (by simp)
      · exact at_ (by simp)
    · have hd : d ∈ [((0x30 : UInt16), coinSet), (0x31, coinSet), (0x32, coinSet)] := hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · show coinSet.mem (c.p.ram 0x30) = true; rw [z30]; exact c0
      · show coinSet.mem (c.p.ram 0x31) = true; rw [z31]; exact c0
      · show coinSet.mem (c.p.ram 0x32) = true; rw [z32]; exact c0
  exact { e with ram := ⟨m, e.ram.two, e.ram.decimal⟩ }
end

theorem RoomStart.roams {c : Plan.Core} (h : RoomStart c) : Roams c.p.ram ∧ c.p.ram 0x787 ≤ 0x18 := by
  have b {a : UInt16} {v : UInt8} (e : (gAt RoomLoad.arrival.g a).sub (.set [v]) = true) : c.p.ram a = v := by
    simpa [VS.mem] using VS.sub_sound e (h.fits.glob a)
  have e6D : c.p.ram 0x6D = 0 := b (by native_decide)
  have e86 : c.p.ram 0x86 = 24 := b (by native_decide)
  have eLp : c.p.ram 0x71A = 0 := b (by native_decide)
  have eLx : c.p.ram 0x71C = 0 := b (by native_decide)
  have eRp : c.p.ram 0x71B = 0 := b (by native_decide)
  have eRx : c.p.ram 0x71D = 255 := b (by native_decide)
  have ePl : c.p.ram 0x3A1 = 0 := b (by native_decide)
  have e57 : c.p.ram 0x57 = 0 := b (by native_decide)
  have e9F : c.p.ram 0x9F = 2 := b (by native_decide)
  have e43 : c.p.ram 0x433 = 88 := b (by native_decide)
  have e70 : c.p.ram 0x70A = 40 := b (by native_decide)
  have e1D : c.p.ram 0x1D = 2 := b (by native_decide)
  have e6F : c.p.ram 0x6FF = 0 := b (by native_decide)
  have e78 : c.p.ram 0x787 = 24 := b (by native_decide)
  refine ⟨⟨b (by native_decide), b (by native_decide), b (by native_decide), b (by native_decide), ⟨⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩, ?_⟩⟩, ?_⟩
  · simp only [Stride.edge, HC.R, HC.L, hc, eLp, eLx, eRp, eRx, ePl]; decide
  · simp only [Stride.shown, HC.D, HC.P, HC.L, hc, eLp, eLx, e6D, e86]; decide
  · rw [e57]; decide
  · rw [e9F, e43, e70]; decide
  · rw [e1D]; exact .inr (.inr rfl)
  · unfold stale; rw [e6F]; exact .inl (by decide)
  · rw [e78]; decide

/-! ## The timer -/
theorem hundreds_of {r : Ram} (d : Decimal r) (s : r 0x787 ≤ 0x18) (l : 4824 ≤ Play.left r) : 2 ≤ (r 0x7F8).toNat ∧ (r 0x7F8).toNat ≤ 9 := by
  have h1 := UInt8.le_iff_toNat_le.1 d.hundreds
  have h2 := UInt8.le_iff_toNat_le.1 d.tens
  have h3 := UInt8.le_iff_toNat_le.1 d.ones
  have h4 := UInt8.le_iff_toNat_le.1 s
  simp only [UInt8.reduceToNat] at h1 h2 h3 h4
  unfold Play.left count at l
  omega

/-! ## The leg -/

/-- Play in the room, `q` frames in. -/
structure Playing (L start q : Nat) (c : Plan.Core) : Prop where
  late : start ≤ q
  entry : Entry roomWide.Between c
  roams : Roams c.p.ram
  clock : c.p.ram 0x787 ≤ 0x18
  left : L ≤ Play.left c.p.ram + q

theorem Playing.nine {c : Plan.Core} (p : Playing L start q c) (hL : T + 4824 ≤ L) (hq : q < T) : nine.mem (c.p.ram 0x7F8) = true := by
  have l := p.left
  obtain ⟨h1, _⟩ := hundreds_of (wide_digits p.entry.ram.mem) p.clock (by omega)
  exact nine_mem (wide_digits p.entry.ram.mem).hundreds fun e => by rw [e] at h1; exact absurd h1 (by decide)

section
attribute [local irreducible] roomWide keptRoom
/-- The mouth of the pipe. -/
theorem siding_of {c : Plan.Core} (e : Entry roomWide.Between c) (two : c.p.ram 0x0E = 2) (stands : c.p.ram 0x1D = 0) (high : c.p.ram 0xB5 = 1)
    (way : c.p.ram 0x6DE = 0xA0 ∨ c.p.ram 0x6DE = 0) (s : c.p.ram 0x787 ≤ 0x18) (l : 4824 ≤ Play.left c.p.ram) : Siding c := by
  have d := wide_digits e.ram.mem
  obtain ⟨c1, c2, c3⟩ := wide_coins e.ram.mem
  have u := wide_up e.ram.mem
  obtain ⟨h1, h2⟩ := hundreds_of d s l
  refine Siding.of_room (wide_kept_entry e) ?_ way
  simp only [sideStart, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨by simp [VS.mem, two], by simp [VS.mem, stands], by simp [VS.mem, high], by simp [VS.mem, u], ?_, ?_, c1, c2, c3⟩
  · have : ∀ n, n < 10 → 2 ≤ n → (VS.set [2, 3, 4, 5, 6, 7, 8, 9]).mem n.toUInt8 = true := by decide
    have k := this _ (by omega) h1
    rwa [show (c.p.ram 0x7F8).toNat.toUInt8 = c.p.ram 0x7F8 from UInt8.ofNat_toNat] at k
  · have k := UInt8.le_iff_toNat_le.1 d.tens
    simp only [UInt8.reduceToNat] at k
    simp only [below, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
    exact ⟨_, by omega, UInt8.ofNat_toNat⟩

/-- **The bonus room, any Mario**, with two ways out. -/
theorem room_leg_two (L T start : Nat) (hL : T + 4824 ≤ L) :
    Leg oneOne T
      (fun q c => start ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L ≤ Play.left c.p.ram + q)
      (fun q c => start + 1 ≤ q ∧ c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧ (Siding c ∨ Dropped c)) := by
  refine Leg.of_inv (Playing L start) ?_ ?_ ?_
  · rintro q c ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2.entry_wide h4 h3, h2.roams.1, h2.roams.2, h5⟩
  · intro q c hq p
    exact (wide_frame p.entry p.roams (p.nine hL hq)).1
  · intro q c n c' hq p k hn
    obtain ⟨rfl, e, w, t⟩ := (wide_frame p.entry p.roams (p.nine hL hq)).2 n c' k
    have s := t.small p.clock
    have l : L ≤ Play.left c'.p.ram + (q + 1) := by have := t.left; have := p.left; omega
    have late := p.late
    cases w with
    | roams h _ => exact .inl ⟨by omega, e, h, s, l⟩
    | pipe two stands high way _ _ _ => exact .inr ⟨by omega, s, l, .inl (siding_of e two stands high way s (by omega))⟩
    | fell six => exact .inr ⟨by omega, s, l, .inr (dropped_of e six)⟩
end

#print axioms room_leg_two
end Smb.Level.Room
