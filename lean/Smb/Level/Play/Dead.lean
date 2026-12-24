import Smb.Level.Play.Walk

/-!
# Instructions a frame must not get to

A **dead cut** is an instruction where the check stops each box, after checking that every box there knows some cells to
be in some sets. Its joint needs the RAM, if it meets the area's condition, *not* to have all of these values when the frame gets there; then the frame
does not get there, and there is nothing to prove behind it. Its effect is `False`, so the trails of a frame skip it.

What it is for: an event the leg's invariant rules out but the check alone cannot, such as Mario's feet on a pipe top
he cannot have reached yet. The invariant has to give the need at the cut: a state behind his routine (`Stepped`) and
still the same as far as the collision's mode holds (`colliding`).

`Area.walkDeadLeg` is the leg of an area in normal control with such cuts behind his routine, for any class of states
that gives what the frames need. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)

/-- What a frame must not find at `pc`: these cells in these sets. -/
abbrev Dead := UInt16 × List (UInt16 × VS)

/-- All of the cells are in their sets. -/
def Dead.Holds (d : Dead) (r : Ram) : Prop := ∀ e ∈ d.2, e.2.mem (r e.1) = true

def deadCut (g : Global) (d : Dead) : Cut where
  pc := d.1
  pre b := d.2.all fun e => (known g b e.1).sub e.2
  after _ := []

def deadJoint (A : Area) (d : Dead) : Joint A where
  cut := deadCut A.G d
  eff _ _ := False
  need r := A.Mem r → ¬ d.Holds r
  sound := by
    intro x c _ hpre f hn
    exfalso
    refine hn f.mem fun e he => ?_
    simp only [deadCut, List.all_eq_true] at hpre
    exact VS.sub_sound (hpre e he) (known_mem f.hold e.1)

/-- A trail of the collision's mode through dead cuts is a trail without them. -/
theorem Trail.skip_dead {es : List ((Ram → Ram → Prop) × Follow)} :
    ∀ (ds : List Dead) {r r' : Ram}, Trail colliding (ds.map (fun _ => ((fun _ _ => False : Ram → Ram → Prop), colliding)) ++ es) r r' →
      Trail colliding es r r'
  | [], _, _, t => t
  | _ :: ds, _, _, t => by
    rcases t with t | ⟨_, _, _, h, _⟩
    · exact Trail.skip_dead ds t
    · exact h.elim

section
variable {A : Area} {hints : String} {hm : A.moveOk hints = true} {hl : A.limitsOk = true} {hp : A.pushOk = true} {lim : UInt8}
  {hf : A.loadFits lim = true} {E : A.Loads} {hk : A.loadKeeps loadMore = true}

/-- The cuts of a frame in normal control, with dead cuts behind his routine. -/
def walkJointsDead (A : Area) {hints : String} (hm : A.moveOk hints = true) (hl : A.limitsOk = true) (hp : A.pushOk = true)
    {lim : UInt8} (hf : A.loadFits lim = true) (E : A.Loads) (hk : A.loadKeeps loadMore = true) (ds : List Dead) :
    List (Joint A × Follow) :=
  (moveJoint A hl hm, colliding) :: ds.map (fun d => (deadJoint A d, colliding)) ++
    [(pushJoint A hl hp, colliding), (markJoint A hl, afterMove), (loadJointKeep A hl hf E loadMore hk, afterMove)]

theorem effs_tail (L : List (Joint A × Follow)) : ∀ ds : List Dead,
    List.map (fun j : Joint A × Follow => (j.1.eff, j.2)) (ds.map (fun d => (deadJoint A d, colliding)) ++ L) =
      ds.map (fun _ => ((fun _ _ => False : Ram → Ram → Prop), colliding)) ++ L.map (fun j => (j.1.eff, j.2))
  | [] => rfl
  | d :: ds => by
    simp only [List.map_cons, List.cons_append]
    rw [effs_tail L ds]
    rfl

theorem effs_dead (ds : List Dead) {r r' : Ram} (t : Trail beforeMove (effsOf (walkJointsDead A hm hl hp hf E hk ds)) r r') :
    Trail beforeMove (walkEffs A.listEnd A.lastCol) r r' := by
  rcases t with t | ⟨a, b, h1, h2, h3⟩
  · exact .inl t
  · refine .inr ⟨a, b, h1, h2, Trail.skip_dead ds ?_⟩
    have h3' : Trail colliding (List.map (fun j : Joint A × Follow => (j.1.eff, j.2))
        (ds.map (fun d => (deadJoint A d, colliding)) ++
          [(pushJoint A hl hp, colliding), (markJoint A hl, afterMove), (loadJointKeep A hl hf E loadMore hk, afterMove)])) b r' := h3
    rw [effs_tail] at h3'
    exact h3'

/-- What the frame needs behind his routine, without the dead cuts: the loader's page. -/
theorem needs_rest {fin : UInt8} {b : Nat} {x : Ram} (p : Behind fin (b + 3) x) (hb : b + 3 < 256 * (lim.toNat + 1)) :
    Needs colliding ((walkJointsDead A hm hl hp hf E hk []).drop 1) x := by
  have load {m : Follow} (hm' : Behind.Mode m) {x : Ram} (p : Behind fin (b + 3) x) :
      Needs m ((walkJointsDead A hm hl hp hf E hk []).drop 3) x :=
    ⟨fun _ => trivial, fun a ha => ⟨UInt8.le_iff_toNat_le.2 ((p.congr (mode_coast hm' ha).2).page hb), fun _ _ => trivial⟩⟩
  have mark {m : Follow} (hm' : Behind.Mode m) {x : Ram} (p : Behind fin (b + 3) x) :
      Needs m ((walkJointsDead A hm hl hp hf E hk []).drop 2) x :=
    ⟨fun _ => load hm' p, fun a ha => ⟨trivial, fun y e => by
      have e : y = a := e
      subst e
      exact load (.inr rfl) (p.congr (mode_coast hm' ha).2)⟩⟩
  exact ⟨fun _ => mark (.inl rfl) p, fun y hy => ⟨trivial, fun z hz => mark (.inl rfl) ((p.congr (mode_coast (.inl rfl) hy).2).pushed hz)⟩⟩

theorem needs_dead {x : Ram} {rest : List (Joint A × Follow)} (hr : Needs colliding rest x) :
    ∀ (ds : List Dead), (∀ d ∈ ds, ∀ y, colliding.Still x y → A.Mem y → ¬ d.Holds y) →
      Needs colliding (ds.map (fun d => (deadJoint A d, colliding)) ++ rest) x
  | [], _ => hr
  | d :: ds, h => ⟨fun _ => needs_dead hr ds fun d' hd' => h d' (List.mem_cons_of_mem _ hd'),
      fun y hy => ⟨h d List.mem_cons_self y hy, fun _ e => e.elim⟩⟩

/-- **What a frame in normal control needs** with dead cuts: the loader's page, and that no state behind his routine has
what a dead cut must not find. -/
theorem walk_needs_dead (ds : List Dead) {fin : UInt8} {b : Nat} {r : Ram} (s : Steer r) (p : Behind fin b r)
    (hb : b + 3 < 256 * (lim.toNat + 1))
    (hd : ∀ a x y, beforeMove.Still r a → Stepped a x → colliding.Still x y → A.Mem y → ∀ d ∈ ds, ¬ d.Holds y) :
    Needs beforeMove (walkJointsDead A hm hl hp hf E hk ds) r := by
  refine ⟨fun (h : true = false) => Bool.noConfusion h, fun a ha => ⟨trivial, fun x st => ?_⟩⟩
  have sa : Steer a := Coast.steer (r := r) ⟨fun i hi => ha.1 i (by revert i; decide), .inl (ha.1 _ (by decide)), fun c hc => .inl (ha.1 _ (by
      have : ∀ c ∈ colliding.loose.map (·.1), c ∈ beforeMove.held := by decide
      exact this _ (List.mem_map.2 ⟨c, hc, rfl⟩)))⟩ s
  have px := (p.congr fun i hi => ha.1 i (by revert i; decide)).stepped sa st
  have rest := needs_rest (hm := hm) (hl := hl) (hp := hp) (hf := hf) (E := E) (hk := hk) px hb
  exact needs_dead rest ds fun d hd' y hy m => hd a x y ha st hy m d hd'

/-- **The leg of an area in normal control with dead cuts**, for a class `I` of states in normal control that gives the
loader's page and the dead cuts' needs, and that each frame keeps or leaves for `X`. -/
theorem Area.walkDeadLeg {fh : String} (ds : List Dead) (hs : A.startOk (watched normalStart beforeMove) = true)
    (hfr : A.frameOk fh normalStart beforeMove (cutsOf (walkJointsDead A hm hl hp hf E hk ds)) = true)
    (ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!) (none : A.leaves = [])
    {T : Nat} (I X : Cls) (fits : ∀ q c, I q c → Entry A.Between c)
    (engine : ∀ q c, I q c → c.p.ram 0x0E = 8) (steer : ∀ q c, I q c → Steer c.p.ram)
    (load : ∀ q c, q < T → I q c → ∃ b, Behind A.listEnd b c.p.ram ∧ b + 3 < 256 * (lim.toNat + 1))
    (dead : ∀ q c, q < T → I q c → ∀ a x y, beforeMove.Still c.p.ram a → Stepped a x → colliding.Still x y →
      A.Mem y → ∀ d ∈ ds, ¬ d.Holds y)
    (step : ∀ q c c', q + 1 < T → I q c → Tick A.spec c 1 c' → Entry A.Between c' →
      Trail beforeMove (walkEffs A.listEnd A.lastCol) c.p.ram c'.p.ram → I (q + 1) c' ∨ X (q + 1) c') :
    Leg A.spec T I fun q c => X q c ∨ Entry A.Off c := by
  refine Area.leg_to (js := walkJointsDead A hm hl hp hf E hk ds) hs hfr ext I X fits (fun _ c _ _ => Area.no_exit none c)
    (fun q c _ h d hd => ?_) (fun q c hq h => ?_) fun q c c' hq h ht e t => step q c c' hq h ht e (effs_dead ds t)
  · simp only [normalStart, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, engine q c h]
    · simp [VS.mem, (steer q c h).size]
  · obtain ⟨b, p, hb⟩ := load q c hq h
    exact walk_needs_dead ds (steer q c h) p hb (dead q c hq h)

end

end Smb.Level.Play
