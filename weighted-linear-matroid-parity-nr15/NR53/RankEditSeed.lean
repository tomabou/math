import NR53.RankEditTrace

/-! Complete a partial live order without changing any existing relative order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
variable {T₀ : I → ℝ} {x₀ : I → X} {t₀ : X → Book} {q₀ : X → Anchor}
  {e₀ : X → Edit} {h₀ : X → ℕ}

def recordAdd (σ : Fin n → Bool) (x : Fin n) (q : Anchor) : Edit :=
  ((true,x.val),σ x,q)

end NR53.OrderTree.Log
