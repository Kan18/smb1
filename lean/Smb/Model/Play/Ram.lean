import Smb.Exec.Play.Ram
/-!
# RAM images and updates for the play-step functions

The model's play step is a composition of one function per ROM routine. Each routine's function
takes the bytes it reads and returns the bytes it writes (`Smb.Model.Play.Move` and later files);
`Ram.set` writes them into a RAM image. The functions are opaque to the composition: chaining two
routines uses only `set_get`, `set_ne` and the agreement lemmas below, never the functions' bodies.

`Agree J r r'`: the two images agree outside the "junk" set `J` (scratch bytes, the stack area):
cells the ROM writes but neither the model nor any later routine reads before writing them.
-/
namespace Smb.Model.Play

@[simp] theorem Ram.set_same (r : Ram) (a : UInt16) (v : UInt8) : r.set a v a = v := by simp [Ram.set]

theorem Ram.set_ne (r : Ram) {a i : UInt16} (v : UInt8) (h : i ≠ a) : r.set a v i = r i := by
  simp [Ram.set, h]

/-- Agreement outside a junk set. -/
def Agree (J : UInt16 → Prop) (r r' : Ram) : Prop := ∀ i, ¬ J i → r i = r' i

theorem Agree.refl (J : UInt16 → Prop) (r : Ram) : Agree J r r := fun _ _ => rfl

theorem Agree.symm {J : UInt16 → Prop} {r r' : Ram} (h : Agree J r r') : Agree J r' r :=
  fun i hi => (h i hi).symm

theorem Agree.trans {J : UInt16 → Prop} {r r' r'' : Ram} (h : Agree J r r') (h' : Agree J r' r'') :
    Agree J r r'' := fun i hi => (h i hi).trans (h' i hi)

theorem Agree.mono {J J' : UInt16 → Prop} {r r' : Ram} (h : Agree J r r') (hJ : ∀ i, J i → J' i) :
    Agree J' r r' := fun i hi => h i (fun hj => hi (hJ i hj))

theorem Agree.set {J : UInt16 → Prop} {r r' : Ram} (h : Agree J r r') (a : UInt16) (v : UInt8) :
    Agree J (r.set a v) (r'.set a v) := by
  intro i hi
  by_cases e : i = a
  · subst e; simp
  · rw [Ram.set_ne _ _ e, Ram.set_ne _ _ e]; exact h i hi

/-- A RAM-level step `f` *respects* `J` when its result, outside `J`, depends only on its argument
outside `J`. Each routine's `apply` has this, from its read list; composition needs nothing else. -/
def Respects (J : UInt16 → Prop) (f : Ram → Ram) : Prop := ∀ r r', Agree J r r' → Agree J (f r) (f r')

theorem Respects.comp {J : UInt16 → Prop} {f g : Ram → Ram} (hf : Respects J f) (hg : Respects J g) :
    Respects J (g ∘ f) := fun r r' h => hg _ _ (hf _ _ h)

/-- **The chaining step.** If a run's RAM after the first piece agrees with `f r`, and after the second
with `g` of the RAM between, then it agrees with `g (f r)`. -/
theorem agree_comp {J : UInt16 → Prop} {f g : Ram → Ram} (hg : Respects J g) {r r₁ r₂ : Ram}
    (h₁ : Agree J r₁ (f r)) (h₂ : Agree J r₂ (g r₁)) : Agree J r₂ (g (f r)) :=
  h₂.trans (hg _ _ h₁)

end Smb.Model.Play
