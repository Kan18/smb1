import Smb.Sim.Leaf.PausedOkRequests

namespace Smb.Sim.Leaf.Ok
open Smb.Sim Smb.Sim.Leaf Smb.Sim.OkInv Smb.Plan

/-- These are the ground-counter and loaded-header conjuncts of b_sound_ok. -/
private def groundB (r : Ram) : Bool :=
  decide (rd r 0x7C7 ≤ 49) && (decide (16 ≤ rd r 0x7C7) ||
    (rd r 0x7C7 == 0 && rd r 0xF4 == 0 && (rd r 0x7B1 != 0x40 || rd r 0x7C5 == 0)))

private def headerFits (r : Ram) (i : Nat) : Bool :=
  let h := band (0xF90D + romI (0xF90C + band ((i : Int) + 1) 0xFF)) 0xFFFF
  let mp := bor (romI (h + 1)) (bshl (romI (h+2)) 8)
  bor (rd r 0xF5) (bshl (rd r 0xF6) 8) == mp &&
    (band (rd r 0xF4) 0xF3 == 0 || rd r 0x7C1 == 0 || romI (band (mp + rd r 0x7C1) 0xFFFF) != 0)

private theorem ground_of_Q {x y : Ram} (post : spec_sound.Q x y) : groundB y = true := by
  obtain ⟨cs,hcs,vals⟩ := post
  have actual (p : UInt16 × Abs.VS) (hp : p ∈ cs) := vals p (List.mem_append_right _ hp)
  change cs ∈ spec_sound.cases at hcs
  simp only [sound_shape.2,List.mem_cons,List.not_mem_nil,or_false] at hcs
  rcases hcs with rfl|rfl|rfl
  · have h := actual (0x7C7,s7C7) (by simp)
    have test (v : UInt8) : s7C7.mem v = true → 16 ≤ v.toNat ∧ v.toNat ≤ 49 :=
      OkInv.u8_all (P := fun v => s7C7.mem v = true → 16 ≤ v.toNat ∧ v.toNat ≤ 49) (by native_decide) v
    obtain ⟨lo,hi⟩ := test _ h
    have l : 16 ≤ rd y 0x7C7 := by change 16 ≤ ((y 0x7C7).toNat : Int); exact_mod_cast lo
    have u : rd y 0x7C7 ≤ 49 := by change ((y 0x7C7).toNat : Int) ≤ 49; exact_mod_cast hi
    simp [groundB,l,u]
  · have c := mem_set1.mp (actual (0x7C7,.set [0]) (by simp))
    have f := mem_set1.mp (actual (0xF4,.set [0]) (by simp))
    have b := actual (0x7B1,pw') (by simp)
    have test (v : UInt8) : pw'.mem v = true → v ≠ 0x40 :=
      OkInv.u8_all (P := fun v => pw'.mem v = true → v ≠ 0x40) (by native_decide) v
    have ne : y 0x7B1 ≠ 0x40 := test _ b
    have neq : rd y 0x7B1 ≠ 64 := by change ((y 0x7B1).toNat : Int) ≠ 64; intro eq; apply ne; apply UInt8.toNat_inj.mp; change (y 0x7B1).toNat = 64; exact_mod_cast eq
    have z : rd y 0x7C7 = 0 := by change ((y 0x7C7).toNat : Int) = 0; rw [c]; decide
    have zz : rd y 0xF4 = 0 := by change ((y 0xF4).toNat : Int) = 0; rw [f]; decide
    simp [groundB,z,zz,neq]
  · have c := mem_set1.mp (actual (0x7C7,.set [0]) (by simp))
    have f := mem_set1.mp (actual (0xF4,.set [0]) (by simp))
    have b := mem_set1.mp (actual (0x7C5,.set [0]) (by simp))
    have z : rd y 0x7C7 = 0 := by change ((y 0x7C7).toNat : Int) = 0; rw [c]; decide
    have zz : rd y 0xF4 = 0 := by change ((y 0xF4).toNat : Int) = 0; rw [f]; decide
    have zzz : rd y 0x7C5 = 0 := by change ((y 0x7C5).toNat : Int) = 0; rw [b]; decide
    simp [groundB,z,zz,zzz]

private theorem valid_header_sound {r : Ram} (g : groundB r = true) (f : r 0xF3 = 0)
    {i : Nat} (hi : i < 49) (fits : headerFits r i = true) : c_sound r = true := by
  have flame : rd r 0xF3 = 0 := by change ((r 0xF3).toNat : Int) = 0; rw [f]; decide
  have song : (List.range 49).any (headerFits r) = true := List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,fits⟩
  unfold groundB at g
  unfold headerFits at song
  simp only [c_sound,b_sound_ok,g,flame,show (band 0 3 != 2) = true by decide,song,
    Bool.true_or, Bool.or_true, Bool.and_true]

/-- All 16 one-hot requests. Event priority leaves the area queue unrestricted. -/
def FreshMusic (r : Ram) : Prop :=
  r 0x770 = 1 ∧ r 0xFA = 0 ∧ r 0x7C6 = 0 ∧ r 0xFD = 0 ∧ r 0xF3 = 0 ∧
  ∃ event : Bool, ∃ k : Fin 8, if event then r 0xFC = requestByte k else r 0xFC = 0 ∧ r 0xFB = requestByte k

private def outputRam (event : Bool) (k : Nat) (flag : UInt8) (a : UInt16) : UInt8 :=
  ((requestReturn event k).find? fun p => p.1 == a).map Prod.snd |>.getD (if a = 0xF4 then flag else 0)

private theorem requestFits : [false,true].all (fun event => (List.range 8).all fun k =>
    requestHeader event k - 1 < 49 &&
    [0xF3,0xF5,0xF6,0x7C1].all (fun a => (requestReturn event k).any fun p => p.1 == a) &&
    (List.range 256).all fun f => headerFits (outputRam event k f.toUInt8) (requestHeader event k - 1)) = true := by
  native_decide

private theorem output_sound {event : Bool} {k : Fin 8} {r : Ram}
    (g : groundB r = true) (vals : ∀ p ∈ requestReturn event k, r p.1 = p.2) : c_sound r = true := by
  have w := List.all_eq_true.mp (List.all_eq_true.mp requestFits event (by cases event <;> simp)) k (List.mem_range.mpr k.isLt)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at w
  let m := outputRam event k (r 0xF4)
  have byteEq (a : UInt16) (ha : ((requestReturn event k).any fun p => p.1 == a) = true) : r a = m a := by
    obtain ⟨p, found⟩ := Option.isSome_iff_exists.mp (by simpa using ha : ((requestReturn event k).find? fun p => p.1 == a).isSome = true)
    have ad : p.1 = a := beq_iff_eq.mp (show (p.1 == a) = true from List.find?_some (p := fun z : UInt16 × UInt8 => z.1 == a) found)
    have eq := vals _ (List.mem_of_find?_eq_some found)
    simp only [m,outputRam,found,Option.map_some,Option.getD_some]; exact ad ▸ eq
  have eq (a : UInt16) (ha : a ∈ ([0xF5,0xF6,0x7C1,0xF4] : List UInt16)) : r a = m a := by
    by_cases found : ((requestReturn event k).any fun p => p.1 == a) = true
    · exact byteEq a found
    · have none : ((requestReturn event k).find? fun p => p.1 == a) = none := by
        cases he : (requestReturn event k).find? (fun p => p.1 == a) with
        | none => rfl
        | some p => exact False.elim (found (List.any_eq_true.mpr
            ⟨p,List.mem_of_find?_eq_some he,List.find?_some (p := fun z : UInt16 × UInt8 => z.1 == a) he⟩))
      have addr : a = 0xF4 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl | rfl | h
        all_goals first | exact h | exact (found (List.all_eq_true.mp w.1.2 _ (by decide))).elim
      subst a; simp [m,outputRam,none]
  have fits : headerFits m (requestHeader event k - 1) = true := by
    simpa [m] using List.all_eq_true.mp w.2 (r 0xF4).toNat (List.mem_range.mpr (r 0xF4).toNat_lt)
  have zero : r 0xF3 = 0 := vals (0xF3,0) List.mem_cons_self
  apply valid_header_sound g zero w.1.1
  simp (disch := decide) only [headerFits,rd_congr eq]
  exact fits

theorem fresh_sound_seg :
    SegOk (fun c => At 0x80E4 0xFC c ∧ FreshMusic c.p.ram ∧ spec_sound.P c.p.ram) spec_sound.Dom 0x80E7
      (fun _ e => At 0x80E7 0xFC e ∧ c_sound e.p.ram = true) := by
  intro δ _ t ht n hn
  obtain ⟨atStart,⟨mode,fa,latch,fd,f3,event,k,queue⟩,sound⟩ := ht
  have pre : (queuedSpec event k).P t.p.ram := by
    refine ⟨_,List.mem_cons_self,?_⟩
    change ∀ av ∈ ([(0x770,1),(0xFA,0),(0x7C6,0),(0xFD,0),(0xF3,0)] ++
      (if event then [(0xFC,requestByte k)] else [(0xFC,0),(0xFB,requestByte k)] ) : List (UInt16 × UInt8)).map
      (fun p => (p.1, Abs.VS.set [p.2])), av.2.mem (t.p.ram av.1) = true
    cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.forall_mem_map,
      List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      mem_set1] at queue ⊢ <;> exact ⟨mode,fa,latch,fd,f3,queue⟩
  have chk := List.all_eq_true.mp (List.all_eq_true.mp queuedChecks event (by cases event <;> simp)) k (List.mem_range.mpr k.isLt)
  obtain ⟨hb,hg,q⟩ := segOk_of_check _ chk δ t ⟨atStart,⟨rfl,rfl,rfl⟩,pre⟩ n hn
  have orig := (segOk_of_check spec_sound check_sound δ t ⟨atStart,⟨rfl,rfl,rfl⟩,sound⟩ n hn).2.2
  refine ⟨hb,hg,fun hit => ?_⟩
  obtain ⟨atEnd,⟨cs,mem,vs⟩,_⟩ := q hit
  change cs ∈ [(requestReturn event k).map (fun p => (p.1, Abs.VS.set [p.2]))] at mem
  obtain rfl := List.mem_singleton.mp mem
  apply And.intro atEnd
  apply output_sound (ground_of_Q (orig hit).2.1) (k := k) (event := event)
  intro p hp
  exact mem_set1.mp (vs (p.1,Abs.VS.set [p.2]) (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))

#print axioms fresh_sound_seg
end Smb.Sim.Leaf.Ok
