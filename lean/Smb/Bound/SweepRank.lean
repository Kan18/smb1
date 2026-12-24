import Smb.Bound.SweepLink
import Smb.Bound.TitleRank
import Smb.Level.Leg

/-! # Concrete startup transitions and their Title.rank projection -/
namespace Smb.Bound.Sweep
open Smb.Plan Smb.Level Smb.Level.Pipe
open Smb.Bound.Title

theorem To.safe {c : Plan.Core} {p : Mark → Bool} {b : Bool} (h : To c p b) :
    Safe pipeSpec c := by
  intro δ _ t eq k inside _
  obtain ⟨bad,quiet,regular⟩ := h.1 δ t eq k inside
  exact ⟨bad,regular,quiet⟩

theorem To.tick {c d : Plan.Core} {n : Nat} {p : Mark → Bool} {b : Bool}
    (h : To c p b) (tick : Tick pipeSpec c n d) :
    Received p d ∧ (b = true → n = 2) := by
  obtain ⟨δ,_,t,k,eq,done,_,rfl,cost⟩ := tick
  obtain ⟨clear,result⟩ := h.2 δ t eq k done
  refine ⟨result,?_⟩
  intro proof
  exact cost.elim (fun a => (a.2 (clear proof)).elim) And.left

theorem boot_clock {c : Plan.Core} (h : Boot.Start c) : point c.p.ram = some ⟨.title,16⟩ := by
  have mode := h.2.2.2.2 0x770 (by decide) (by decide)
  have clock := h.2.2.2.2 0x77F (by decide) (by decide)
  have values : Boot.entryRam 0x770 = 0 ∧ Boot.entryRam 0x77F = 16 := by native_decide
  rw [values.1] at mode
  rw [values.2] at clock
  simp [point,phase,mode,clock]

theorem startup_edges :
    edge ⟨.title,16⟩ ⟨.area,15⟩ 1 = true ∧
    edge ⟨.area,15⟩ ⟨.opening,14⟩ 2 = true ∧
    edge ⟨.opening,14⟩ ⟨.opening,13⟩ 1 = true := by native_decide

/-- No free initiation charge is assumed. The middle tick's second frame
is proved on the *same execution* as the screen state. -/
theorem cold_clock {c₀ c₁ c₂ c₃ : Plan.Core} {a b d : Nat}
    (boot : Boot.Start c₀) (selects : Tick pipeSpec c₀ a c₁) (accepted : c₁.p.ram 0x770 = 1)
    (init : Tick pipeSpec c₁ b c₂) (draw : Tick pipeSpec c₂ d c₃) :
    Safe pipeSpec c₀ ∧ Safe pipeSpec c₁ ∧ Safe pipeSpec c₂ ∧
    point c₀.p.ram = some ⟨.title,16⟩ ∧ point c₁.p.ram = some ⟨.area,15⟩ ∧
    point c₂.p.ram = some ⟨.opening,14⟩ ∧ point c₃.p.ram = some ⟨.opening,13⟩ ∧
    b = 2 ∧ 4 ≤ a+b+d ∧ Path ⟨.title,16⟩ 4 ⟨.opening,13⟩ ∧
    163 ≤ a+b+d + rank .opening 13 ∧ Received afterScreen c₃ := by
  have h₀ := first boot
  have h₁ := load (h₀.tick selects).1 accepted
  have h₂ := screen (h₁.2.tick init).1
  have end_ := (h₂.2.tick draw).1
  have h₃ := successor end_
  have price := (h₁.2.tick init).2 rfl
  have hclock : 4 ≤ a+b+d := by
    have := selects.pos
    have := draw.pos
    omega
  obtain ⟨e₁,e₂,e₃⟩ := startup_edges
  have path : Path ⟨.title,16⟩ 4 ⟨.opening,13⟩ :=
    .snoc (.snoc (.snoc (.nil _) e₁) e₂) e₃
  refine ⟨h₀.safe,h₁.2.safe,h₂.2.safe,boot_clock boot,?_,?_,?_,price,hclock,path,?_,end_⟩
  · simp [point,phase,h₁.1.mode,h₁.1.task_eq,h₁.1.clock_eq]
  · simp [point,phase,h₂.1.mode,h₂.1.task_eq,h₂.1.screen_eq,h₂.1.clock_eq]
  · simp [point,phase,h₃.mode,h₃.task_eq,h₃.screen_eq,h₃.clock_eq]
  · have mono : 163 ≤ rank .opening 13 + 4 := path_rank path
    omega

#print axioms cold_clock
end Smb.Bound.Sweep
