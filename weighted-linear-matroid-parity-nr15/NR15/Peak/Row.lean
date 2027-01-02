import NR15.Bank.Stamp
import NR15.Sameness.Vertex
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Peak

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
open NR15.Crown NR15.Handoff
variable {goal : Target F X n} {a₀ a₁ a₂ : Bank.Old F n} {b₀ b₁ b₂ : Bank.New F n}
  {P₁ : Bank.Page} {m₁ m₂ : Mem ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}
local notation "cost" => fun (y : Cabinet F) => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst y))))

theorem same_index (s : IsUnit G)
    (h : ∀ k, G j k = (1 : Matrix (Fin n) (Fin n) F) j k)
    (v : G⁻¹ j i ≠ 0) : j = i := by
  have e : (G*G⁻¹) j i = ((1 : Matrix (Fin n) (Fin n) F)*G⁻¹) j i := by
    simp only [Matrix.mul_apply,h]
  rw [one_mul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp s),Matrix.one_apply] at e
  exact of_not_not fun m => v (e.symm.trans (ite_eq_right m))

theorem first (h : j = r.top j ∨ r.hours j = 0)
    (v : r.change⁻¹ j i ≠ 0) : j = i := by
  have l : r.scalar j = 0 := by
    rcases h with t|t
    · exact (congrArg r.scalar t).trans (r.zero _)
    exact of_not_not fun m => (r.allowed _ m).2.2.ne' t
  refine same_index r.unit (fun k => ?_) v
  simp [Middle.Layer.change,l,axis,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem revert_row (h : G⁻¹ j i ≠ 0) (m : Bank.Outcome goal r a₁ a₀ b₀ P₁ K M N G z v' v l₀ L₁) :
    r.sign j = r.sign i ∧ r.delta P₁.2.1 j = r.delta P₁.2.1 i := by
  have w := internal_inverse (show Internal r.side G from m.settled.sides) j i h
  exact ⟨by rw [Middle.Layer.sign,Branched.signs,Branched.signs,w],
    (r.constant _ (internal_inverse m.settled.localG j i h)).2⟩


end NR15.Peak
