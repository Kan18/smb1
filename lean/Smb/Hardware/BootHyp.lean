import Smb.Hardware.Hyp
import Smb.Boot.Proof

/-!
# `HBoot`, from the boot proof's representatives

The boot proof (`Smb.Boot.boot`, part 2) runs a tainted machine from each frame-32
representative to the handler entry (`Boot.entryRun`) and checks `Start` there. Its `Agree`
keeps every field of the concrete state except RAM and the controller bytes, so the PPU and
interrupt fields at the entry are those of the representative. `entry_pro_check` checks
`ProOk 0` on them by `native_decide`, on the same runs.
-/
namespace Smb.Hardware.BootHyp
open Smb Smb.Goal Smb.Plan Smb.Boot Smb.Boot.Taint Smb.Routine.TaintNes

/-- `ProOk 0` on a representative's NES state. -/
def proOkT (u : TN) : Bool :=
  u.n.pc == 0x8082 && u.n.vbl && u.n.nmiLine && (u.n.ctrl &&& 0x80 != 0) && !u.n.nmiPending &&
  !u.n.nmiPolled && decide (342 ≤ u.n.fpos.toNat) && decide (u.n.fpos.toNat ≤ 2500) &&
  !u.n.dmaPending && u.n.dead == 0 && decide (u.n.prg.data = prg.data) && !u.n.frameDone

def entryPro (t : TN) : Bool :=
  match entryRun 41 (prepT t) with
  | some (_, u) => proOkT u
  | none => false

theorem entry_pro_check : (bootLs.getD 25 []).all entryPro = true := by native_decide

/-- The first entry is unique. -/
theorem entry_unique {s : NES} {n n' : Nat} (h1 : ∀ j, j < n → (stepN j s).pc ≠ entryPC)
    (h2 : (stepN n s).pc = entryPC) (h1' : ∀ j, j < n' → (stepN j s).pc ≠ entryPC)
    (h2' : (stepN n' s).pc = entryPC) : n = n' := by
  rcases Nat.lt_trichotomy n n' with h | h | h
  · exact absurd h2 (h1' n h)
  · exact h
  · exact absurd h2' (h1 n' h)

theorem proOk_of {u : TN} {c : NES} (h : Agree u c) (ok : proOkT u = true) : ProOk 0 c := by
  have e : c = graft u.n c := h.gr.symm
  simp only [proOkT, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
    bne_iff_ne, ne_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, hv⟩, hl⟩, hc⟩, hpe⟩, hpo⟩, hf1⟩, hf2⟩, hdma⟩, hdead⟩, hprg⟩, hfd⟩ := ok
  rw [e]
  refine ⟨hpc, hv, hl, ?_, hpe, hpo, hf1, hf2, hdma, hdead, ?_, hfd, fun h => absurd h (by decide)⟩
  · show (u.n.ctrl &&& 0x80 != 0) = true; simpa using hc
  · show u.n.prg = prg
    cases hp : u.n.prg; cases hq : prg
    rw [hp, hq] at hprg; simp only at hprg; rw [hprg]

/-- **`HBoot`.** -/
theorem hBoot : HBoot := by
  intro pre hl b n hE
  have hsplit : pre = pre.take 7 ++ pre.drop 7 := (List.take_append_drop 7 pre).symm
  have hl7 : (pre.take 7).length = 7 := by simp; omega
  have hd : (pre.drop 7).length = 25 := by simp; omega
  obtain ⟨t, ht, hat⟩ := boot_agree _ hl7 25 _ hd (by omega) (by omega)
  rw [← hsplit] at hat
  have ok := List.all_eq_true.mp entry_pro_check t ht
  unfold entryPro at ok
  split at ok
  · rename_i n' u hr
    obtain ⟨_, a2, a3, a4⟩ := entryRun_sound 41 _ _ n' u (agree_prep hat b) hr
    have hn : n = n' := entry_unique hE.2.1 hE.2.2.1 a2 a3
    subst hn
    exact ⟨proOk_of a4 ok, a4.csize⟩
  · cases ok

end Smb.Hardware.BootHyp
