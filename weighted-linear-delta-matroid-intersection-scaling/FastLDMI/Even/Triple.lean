import FastLDMI.Even.Cauchy

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Even
open Star
noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Field K]
    [Fintype V] [DecidableEq V] {A : Mat I K} {S T U : Finset I}
    {x y h i : I} {d t u : Finset V} {p j : V} {l m n : ℕ}

open MvPolynomial
variable {a b z : MvPolynomial V K} {c : K}

open Sum
variable {D : Mat (Axes I V) K} {R : Finset (Axes I V)} {s : Finset V}

variable {r u₁ v w : Finset (Axes I V)} {x y h i : Axes I V}
    {b₁ b₂ b₃ a₁ a₂ a₃ : MvPolynomial V K}


open Pf

theorem poly_term (v : poly D d R a) (g : poly D d r b)
    (S T : Finset (Axes I V)) (j : Axes I V) :
    Generic.embed V K (C (factor K S T j) * a * b) =
    factor (Generic.Fn V K) S T j * pf (expanded D d) (R ∪ pool I d) *
        pf (expanded D d) (r ∪ pool I d) := by
  rw [map_mul,map_mul,v.1,g.1,←factor_map (Generic.incl V K)]
  rfl

theorem triple (g : Alt D) (f : Fresh (pool I d) x y h i)
    (z : pf (expanded D d) (pair (pool I d) h i) = 0)
    (e₁ : poly D d ∅ a₁) (g₁ : poly D d (four ∅ x y h i) b₁)
    (e₂ : poly D d (pair ∅ y i) a₂) (g₂ : poly D d (pair ∅ x h) b₂)
    (e₃ : poly D d (pair ∅ y h) a₃) (g₃ : poly D d (pair ∅ x i) b₃)
    (l : ℕ) :
    Ring (flux (low D d ∅) (low D d (four ∅ x y h i)) l)
      (flux (low D d (pair ∅ y i)) (low D d (pair ∅ x h)) l)
      (flux (low D d (pair ∅ y h)) (low D d (pair ∅ x i)) l) := by
  let L := insert x (pool I d)
  let U := insert y (pair (pool I d) h i)
  rw [←e₁.product_iff g₁ (factor_ne K L U x),←e₂.product_iff g₂ (factor_ne K U L h),
    ←e₃.product_iff g₃ (factor_ne K U L i)]
  apply triangle
  apply Generic.inject
  rw [map_add,map_add,poly_term e₁ g₁,poly_term e₂ g₂,poly_term e₃ g₃,map_zero]
  simp only [four,pair,insert_union,empty_union]
  exact four_term (expanded_alt g d) f z

theorem base_flux :
    flux (low D d ∅) (low D d R) l ↔ low D d R l := by
  constructor
  · rintro ⟨i,j,u,_,g⟩
    exact low_mono g (by omega)
  intro e
  exact ⟨0,l,by omega,low_zero.mpr (reg_empty D),e⟩

theorem swap (a b : Profile) (l : ℕ) : flux a b l ↔ flux b a l := by
  constructor <;> rintro ⟨i,j,u,s,t⟩ <;> exact ⟨j,i,by omega,t,s⟩


end
end FastLDMI.Even
