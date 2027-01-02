import NR15.Frost.Fall
import NR15.Ridge.Come
import NR53.UncutThin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

theorem ascent (w : Look A z P) :
    Adjust (deck n z) (crest w) (Recording.newFrame w.guide) := by
  refine ⟨?_,fun i j => Ridge.common w,fun _ e => (rise w e).1,fun _ e => (stay w e).1⟩
  intro i j e
  rw [start_pin w] at e
  exact w.guide.together ((home_iff A i j).mp e)

theorem descent (w : Look A z P) :
    Adjust (deck n (hopBack z)) (crest w) (Ridge.release w) := by
  refine ⟨?_,?_,fun _ e => (open_yes w e).1,fun _ e => (open_no w e).1⟩
  · intro i j h
    rw [end_pin w] at h
    have e : w.parts.ofAxis i = w.parts.ofAxis j :=
      (w.peel.parent i).symm.trans ((congrArg w.parts.ofAxis h).trans (w.peel.parent j))
    exact congrArg Subtype.val e
  intro i j h
  have m : w.parts.ofAxis i = w.parts.ofAxis j := Subtype.ext h
  rw [Ridge.release,Ridge.release,m]

theorem exposed {act : Fin n → Prop} (r : Adjust a c act)
    (e : Frozen b c.pole c.pin ρ v) (t : Apply b c act ρ v ρ' v')
    (f : act i) (g : ρ i = high c i)
    (l : c.pin j = c.pin i) (q : i.val < b) :
    Front.edge (Pile.top (c.pole i)).2.2.2 i.val j.val =
      if link c.pole i = link c.pole j then 0 else v' i.val j.val := by
  have y := t i
  rw [ite_eq_left ⟨f,g⟩] at y
  have m := e i
  have j₀ := (r.up i f).pos
  unfold Ridge.high at g j₀
  generalize hh : c.pole = poles at m g j₀
  cases m with
  | leaf h => exact False.elim ((Nat.ne_of_gt j₀) (h i rfl).1)
  | warm h => exact False.elim ((Nat.ne_of_lt (h i rfl)) g)
  | cold _ u =>
    subst poles
    rw [u.entry i rfl q j l,u.next i rfl q j l,y.2 q j l]


end NR15.Frost
