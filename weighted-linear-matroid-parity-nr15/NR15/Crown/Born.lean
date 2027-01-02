import NR15.Crown.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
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

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}

def EqualAt (a : Deck F n) (π : Fin n → ℤ) (χ : Fin n → Bool) (i : Fin n) (d : ℕ) :=
  coeff a d i ≠ 0 →
    base a π d (tip a d i) = base a π d i ∧ χ (tip a d i) = χ i

def Uniform (q : Fin n → Y) (χ : Fin n → Bool) (γ : Fin n → ℤ) :=
  ∀ i j, q i = q j → χ i = χ j → γ i = γ j

structure Join (r : Stroke F n) (π ρ : Fin n → ℤ) (χ : Fin n → Bool) : Prop where
  both : r.Valid
  cells : Stable r
  fixed : ∀ i, 0 < high r.left i → ρ i = π i
  born : ∀ i, 0 < r.rise i → EqualAt r.right ρ χ i 0

theorem changed (w : Look A z P) (t : Recording.newFrame w.guide i) :
    (deck n (hopBack z)).pin i = w.guide.stage.pin i ∧
      coeff (deck n (hopBack z)) 0 i = w.guide.coeff i := by
  have b : ¬Ridge.release w i := fun e =>
    (by have y := ((StepView.marked w i).mp e).1;have x := t.1;omega)
  obtain ⟨⟨v,y⟩,_⟩ := open_no w b
  exact ⟨v.symm,by have k := (rise w t).2; simp only [Ridge.coeff,Ridge.cell,y] at k;exact k⟩

theorem joined (w : Look A z P) (s₀ : Partitioned q A) (h : Uniform q (shade n z) γ)
    (u : Sums (deck n z)) (v : ∀ i, TrueDepth (piles n z i)) :
    Join (stroke w) (quoted z γ) (quoted (hopBack z) γ) (shade n z) := by
  refine ⟨both w v,stable w,fun _ l => fixed_leaf w v l,?_⟩
  intro i l c
  have t : Recording.newFrame w.guide i := by
    by_contra y
    exact l.ne' (ite_eq_right y)
  change coeff (deck n (hopBack z)) 0 i ≠ 0 at c
  rw [(changed w t).2] at c
  obtain ⟨v₁,v₂⟩ := Save.homogeneous w.guide B.form w.state.root.priced w.state.root.one_color i c
  have a : shade n z (w.guide.stage.pin i) = shade n z i := side_shade z v₂
  have b := w.guide.stage.fixed i
  have t' : Recording.newFrame w.guide (w.guide.stage.pin i) := (common w b).mpr t
  have y := h _ _ (s₀.clustered w _ _ (Subtype.ext b)) a
  change base (deck n (hopBack z)) (quoted (hopBack z) γ) 0 ((deck n (hopBack z)).pin i) =
      base (deck n (hopBack z)) (quoted (hopBack z) γ) 0 i ∧
      shade n z ((deck n (hopBack z)).pin i) = shade n z i
  rw [(changed w t).1,home w t' u,home w t u,y]
  exact ⟨congrArg (fun m => m-γ i) v₁,a⟩


end NR15.Crown
