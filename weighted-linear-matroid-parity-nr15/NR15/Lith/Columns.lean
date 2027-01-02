import NR15.Lith.Press
import NR53.RefillForest
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset Matrix NR53.Phys
open NR53.Front NR53.Phys.Reader NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {n o m k : ℕ}
  {x : Refill.File F} {r : Bool} {i j : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root g : Fin n → Fin n} {h : Fin n → Pile F}
  {C N : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
variable {G : Fin n → FamilyOut F (Fin n)} {f d : Ext F (Fin n → F) →ₗ[F] F}
  {X Y Z : List (Fin n)} {a b : Fin n → F}


theorem Measures.columns (h : Measures f C X)
    (l : Within L a) (m : Within L b) (e : ∀ i ∈ L, i ∉ X) :
    f (gen F a * gen F b) = a ⬝ᵥ C *ᵥ b := by
  conv_lhs => rw [← Phys.columns a,← Phys.columns b,map_sum,map_sum,Finset.sum_mul,map_sum]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_mul_assoc,map_smul,smul_eq_mul]
  by_cases h₁ : a i = 0
  · rw [h₁,zero_mul,zero_mul]
  congr 1
  rw [Finset.mul_sum,map_sum]
  change _ = ∑ j, C i j * b j
  apply sum_congr rfl
  intro j _
  rw [map_smul,mul_smul_comm,map_smul,smul_eq_mul,mul_comm]
  by_cases h₂ : b j = 0
  · rw [h₂,mul_zero,mul_zero]
  rw [← h.side i (e i (l i h₁)) j (e j (m j h₂))]

theorem Reading.agrees (h : Reading f d C N X Z) (l : Within L a) (m : Within L b)
    (o : ∀ i ∈ L, i ∉ X++Z) (r : (d-f) (gen F a * gen F b) = 0) :
    a ⬝ᵥ C *ᵥ b = a ⬝ᵥ N *ᵥ b := by
  rw [← h.left.columns l m (fun _ _ => List.not_mem_nil),← h.right.columns l m o]
  exact (sub_eq_zero.mp r).symm

end NR15.Lith
