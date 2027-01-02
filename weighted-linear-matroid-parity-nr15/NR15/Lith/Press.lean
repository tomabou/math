import NR15.Lith.Reads

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

open NR15.Height
variable {f : Ext F (I → F) →ₗ[F] F} {w' b' : ℤ} {y' : Ext F (I → F)}
variable {d : Ext F (I → F) →ₗ[F] F} {Q : FamilyOut F I}

theorem pivot {N : Matrix I I F} (e : physical A = K) (w : Height.Feasible K X)
    (z : Principal X K N) :
    ∃ c : F, Measures (c • run A X) N X := by
  subst K
  obtain ⟨G,k,p,b,r⟩ := Spin.root (A:=A) w.1 w.2
  refine ⟨k⁻¹,measure (b.unique z) ?_⟩
  intro L q x t
  rw [LinearMap.smul_apply,smul_eq_mul,expressed w.1 r q t,inv_mul_cancel_left₀ p]

structure Reading (f d : D →ₗ[F] F) (K N : Matrix I I F) (X Z : List I) : Prop where
  left : Measures f K []
  right : Measures d N (X++Z)

theorem pressing {N : Matrix I I F} (e : Built b₀ α π p s P B)
    (t : Legal p s H) (r : physical (forestForm H B) = K)
    (w : Height.Feasible K (X++Z)) (z : Principal (X++Z) K N)
    (a : Away α Z) (b : weight π X + weight p Z ≤ 0) :
    ∃ f d : D →ₗ[F] F, Reading f d K N X Z ∧ Quiet f α π p s B [] ∧ Quiet d α π p s B X := by
  obtain ⟨l,u⟩ := pivot r w z
  exact ⟨_,_,⟨oldMeasure r,u⟩,old e t,(Quiet.root e t a b).scale l⟩


end NR15.Lith
