import NR53.PeelFactors

/-! A two-coefficient row update realizes the inverse shear on both arguments of the form. The shared endpoint case uses opposite colors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {m : I} {f₀ : I → F}
variable {R S : Four F}
variable {a₀ b₀ : I}
variable {μ : I → I} {χ : I → Bool} {K₀ : Matrix I I F} {r₀ : I → F × F}

theorem mix_step (h : a.values a.center = 1) (z : Graded K₀ χ Bool.not)
    (y : ∀ i, χ (μ i) = χ i) (v : a.domain = {a.center,μ a.center}) (b : a.center ≠ μ a.center)
    (d : μ (μ a.center) = a.center) (u : ∀ k ∉ a.domain, a.values k = 0)
    (q : I → F × F) :
    pairsAt μ K₀ (mix μ a q) = cutEntry a (pairsAt μ K₀ q) := by
  ext i j
  have t : offset a.center a.values (μ a.center) = a.values (μ a.center) := by
    simp [offset,axis,b]
  by_cases l : i = μ a.center
  · subst i
    by_cases r : j = μ a.center
    · subst j
      have w : Graded (pairsAt μ K₀ q) χ Bool.not := pairs_grade z y
      rw [same_zero (pairs_grade z y) rfl,cutEntry,Matrix.of_apply,same_zero w rfl,
        same_zero w (y _).symm,same_zero w (y _)]
      simp
    simp only [cutEntry,Matrix.of_apply,t,offset_else h v u r,pairsAt,mix,↓reduceIte,
      ite_eq_right r,termTwo,changed,d]
    ring
  by_cases r : j = μ a.center
  · subst j
    simp only [cutEntry,Matrix.of_apply,t,offset_else h v u l,pairsAt,mix,↓reduceIte,
      ite_eq_right l,termTwo,changed,d]
    ring
  simp only [cutEntry,Matrix.of_apply,offset_else h v u l,offset_else h v u r,
    zero_mul,sub_zero,pairsAt,mix,ite_eq_right l,ite_eq_right r]

theorem PairProduct.expansion (g : PairProduct xs A₀) (p : Partners μ xs)
    (z : Graded K₀ χ Bool.not) (y : ∀ i, χ (μ i) = χ i) :
    pairsAt μ K₀ (totalMix μ xs) = cutMatrix xs K₀ := by
  induction g with
  | nil =>
    ext i j
    simp [totalMix,pairsAt,termTwo,cutMatrix]
  | @step a xs A B g h e t u z₀ ih =>
    obtain ⟨r,b,d⟩ := p a (List.mem_cons_self ..)
    change pairsAt μ K₀ (mix μ a (totalMix μ xs)) = cutEntry a (cutMatrix xs K₀)
    rw [mix_step h z y r b d u,ih (fun a t => p a (List.mem_cons_of_mem _ t))]

end Fold
end Spin
end NR53.Wedge
