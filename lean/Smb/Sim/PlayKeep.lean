import Smb.Sim.HandlerRun
import Smb.Sim.ExecEq

/-!
# The proved model functions keep the mode and the task

`KeepsMT f`: `f` leaves `$770` (`OperMode`) and `$772` (`OperMode_Task`) unchanged, for every RAM. One lemma per
proved function that `Fns0W.full` puts between `$8175` and the last play-only site (`$AF38`), named as `Fns0.full`
names them (`Smb.Exec.Play`'s copies for scroll, bgc, jumpSwim, falling and flag). The proof of
`PlayKeepsW (Fns0W.full G) inPlay` uses these for the proved pieces; the open pieces are `PlayKeepsG`'s hypotheses.
-/
namespace Smb.Sim
open Smb.Model.Play

/-- `f` keeps `$770` and `$772`. -/
def KeepsMT (f : Ram → Ram) : Prop := ∀ r, f r 0x770 = r 0x770 ∧ f r 0x772 = r 0x772

theorem KeepsMT.inPlay {f : Ram → Ram} (h : KeepsMT f) (r : Ram) : inPlay (f r) = inPlay r := by
  simp only [Smb.Sim.inPlay, (h r).1, (h r).2]

theorem KeepsMT.comp {f g : Ram → Ram} (hf : KeepsMT f) (hg : KeepsMT g) : KeepsMT (fun r => f (g r)) :=
  fun r => ⟨(hf (g r)).1.trans (hg r).1, (hf (g r)).2.trans (hg r).2⟩

theorem keepsMT_id : KeepsMT id := fun _ => ⟨rfl, rfl⟩

/-- `movePart`'s `$789` store. -/
theorem keepsMT_set789 : KeepsMT (fun r => r.set 0x789 0x18) := fun r => by
  constructor <;> simp [Ram.set]

/-! ## `$8175` → `$B15A` (`core`, `PlayerCtrlRoutine`'s prefix), `bgc`, `hole` -/

theorem keepsMT_core : KeepsMT coreApply := fun r => by constructor <;> simp [coreApply]

theorem keepsMT_ctrlIn : KeepsMT ctrlInApply := fun r => by constructor <;> simp [ctrlInApply]

theorem keepsMT_msPre : KeepsMT msPreApply := fun r =>
  ⟨msPreApply_keep r _ (by decide), msPreApply_keep r _ (by decide)⟩

theorem keepsMT_onGround : KeepsMT onGroundApply := fun r =>
  ⟨onGroundApply_keep r _ (by decide), onGroundApply_keep r _ (by decide)⟩

theorem keepsMT_jumpSwim : KeepsMT Smb.Exec.Play.jumpSwimApply := fun r => by
  rw [Smb.Exec.Play.jumpSwimApply_eq]; exact ⟨jumpSwim_keep r _ (by decide), jumpSwim_keep r _ (by decide)⟩

theorem keepsMT_falling : KeepsMT Smb.Exec.Play.fallingApply := fun r => by
  rw [Smb.Exec.Play.fallingApply_eq]; exact ⟨falling_keep r _ (by decide), falling_keep r _ (by decide)⟩

theorem keepsMT_ctrl2 : KeepsMT ctrl2Apply := fun r => by
  constructor <;> simp only [ctrl2Apply] <;> rfl

theorem keepsMT_scroll : KeepsMT Smb.Exec.Play.scrollApply := fun r => by
  constructor <;> simp [Smb.Exec.Play.scrollApply, Smb.Exec.Routine.scrollRam, Smb.Exec.Routine.gxoRam,
    Smb.Exec.Routine.scrMid]

theorem keepsMT_rel : KeepsMT relApply := fun r => by constructor <;> simp [relApply]

theorem keepsMT_bgc : KeepsMT Smb.Exec.Play.bgcApply := fun r => by
  rw [Smb.Exec.Play.bgcApply_eq]; exact ⟨bgcApply_keep r (by decide), bgcApply_keep r (by decide)⟩

theorem keepsMT_hole : KeepsMT holeApply := fun r => by constructor <;> simp [holeApply]

/-! ## The engine: `gfx`, `flag`, `gameTimer`, and the empty loop's outcomes -/

theorem keepsMT_gfx : KeepsMT gfxApply := fun r =>
  ⟨gfxApply_keep r (by decide), gfxApply_keep r (by decide)⟩

theorem keepsMT_gameTimer : KeepsMT gameTimerApply := fun r => by
  constructor <;> simp [gameTimerApply]

/-- `c + y` with `y` a byte does not wrap. -/
private theorem add_byte_toNat (c : UInt16) (y : UInt8) (hc : c.toNat + 255 < 65536) :
    (c + y.toUInt16).toNat = c.toNat + y.toNat := by
  rw [UInt16.toNat_add, UInt8.toNat_toUInt16]
  have := y.toNat_lt
  exact Nat.mod_eq_of_lt (by omega)

/-- The cells `$770`/`$772` (between the score digits' `$133`–`$139`/`$134 + byte` and `$7D7 + byte`). -/
private def MT (i : UInt16) : Prop := i = 0x770 ∨ i = 0x772

private theorem mt_range {i : UInt16} (h : MT i) : 0x233 < i.toNat ∧ i.toNat < 0x7D7 := by
  rcases h with h | h <;> subst h <;> decide

private theorem ne_byte {i c : UInt16} (y : UInt8) (hc : c.toNat + 255 < 65536)
    (h : i.toNat < c.toNat ∨ c.toNat + 255 < i.toNat) : i ≠ c + y.toUInt16 := by
  intro e
  have h' := congrArg UInt16.toNat e
  rw [add_byte_toNat c y hc] at h'
  have := y.toNat_lt
  omega

private theorem setR_keep {r : Ram} {a i : UInt16} {v : UInt8} (h : i ≠ a) :
    Smb.Exec.Play.setR r a v i = r i := by
  simp [Smb.Exec.Play.setR, h]

private theorem dmPass_keep (q : Ram) (x y : UInt8) {i : UInt16} (hi : MT i) :
    Smb.Exec.Play.dmPass q x y i = q i := by
  have r := mt_range hi
  have h1 : i ≠ 0x7D7 + y.toUInt16 := ne_byte y (by decide) (Or.inl (by simp; omega))
  have h2 : i ≠ 0x133 + x.toUInt16 := ne_byte x (by decide) (Or.inr (by simp; omega))
  simp [Smb.Exec.Play.dmPass, h1, h2]

private theorem digitsMath_keep (q : Ram) (y : UInt8) {i : UInt16} (hi : MT i) :
    Smb.Exec.Play.digitsMath q y i = q i := by
  have r := mt_range hi
  have hn : ¬ (0x133 ≤ i ∧ i ≤ 0x139) := by
    intro ⟨_, h⟩; have : i.toNat ≤ 0x139 := by simpa [UInt16.le_iff_toNat_le] using h
    omega
  simp only [Smb.Exec.Play.digitsMath, hn, ↓reduceIte]
  split
  · rfl
  · simp only [dmPass_keep _ _ _ hi]

private theorem flagApply_keep (r : Ram) {i : UInt16} (hi : MT i) : Smb.Exec.Play.flagApply r i = r i := by
  have rg := mt_range hi
  have h8 : i ≠ 0x08 := by intro e; subst e; simp at rg
  have hE : i ≠ 0x0E := by intro e; subst e; simp at rg
  have hs : ∀ q : Ram, Smb.Exec.Play.setR q 0x08 5 i = q i := fun q => by simp [Smb.Exec.Play.setR, h8]
  simp only [Smb.Exec.Play.flagApply]
  split
  · split
    · simp only [Smb.Exec.Play.flagScore]
      rw [setR_keep hE, digitsMath_keep _ _ hi, setR_keep (ne_byte _ (by decide) (Or.inr (by simp; omega))), hs]
    · rcases hi with e | e <;> subst e <;> simp [Smb.Exec.Play.flagStep, Smb.Exec.Play.setR]
  · exact hs r

theorem keepsMT_flag : KeepsMT Smb.Exec.Play.flagApply := fun r =>
  ⟨flagApply_keep r (Or.inl rfl), flagApply_keep r (Or.inr rfl)⟩

/-- **The empty enemy loop's outcomes** (`loopOuts`: the entry RAM, or it with the cursor-0 pair at `$750`/`$751`,
by `withPair`'s definition) keep both cells. -/
theorem keepsMT_loopOuts {E : Type} (e : E) (r : Ram) :
    ∀ o ∈ loopOuts e r, o.1 0x770 = r 0x770 ∧ o.1 0x772 = r 0x772 := by
  intro o ho
  simp only [loopOuts, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · constructor <;> simp [Smb.Exec.Play.withPair]

end Smb.Sim
