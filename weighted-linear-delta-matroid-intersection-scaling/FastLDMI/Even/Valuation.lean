import FastLDMI.Even.Triple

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


/-- A support statement for Pfaffian elimination with an arbitrary
finite set of optional pairs. The five predicates record actual
regular principal submatrices and count the auxiliary choices. -/
theorem valuation (g : Alt D) (f : Fresh (pool I d) x y h i)
    (n : ¬low D d (pair ∅ h i) d.card) (l : ℕ) :
    Ring (low D d (four ∅ x y h i) l)
      (flux (low D d (pair ∅ x h)) (low D d (pair ∅ y i)) l)
      (flux (low D d (pair ∅ x i)) (low D d (pair ∅ y h)) l) := by
  have q₁ := f.x₀; have q₂ := f.y₀; have q₃ := f.h₀; have q₄ := f.i₀
  obtain ⟨_,e₁⟩ := poly_exists g (d:=d) (R:=∅) (by simp)
  obtain ⟨_,g₁⟩ := poly_exists g (d:=d) (R:=four ∅ x y h i)
    (by simp [four,pair,disjoint_insert_left,q₁,q₂,q₃,q₄])
  obtain ⟨_,e₂⟩ := poly_exists g (d:=d) (R:=pair ∅ y i)
    (by simp [pair,disjoint_insert_left,q₂,q₄])
  obtain ⟨_,g₂⟩ := poly_exists g (d:=d) (R:=pair ∅ x h)
    (by simp [pair,disjoint_insert_left,q₁,q₃])
  obtain ⟨_,e₃⟩ := poly_exists g (d:=d) (R:=pair ∅ y h)
    (by simp [pair,disjoint_insert_left,q₂,q₃])
  obtain ⟨_,g₃⟩ := poly_exists g (d:=d) (R:=pair ∅ x i)
    (by simp [pair,disjoint_insert_left,q₁,q₄])
  obtain ⟨_,u⟩ := poly_exists g (d:=d) (R:=pair ∅ h i)
    (by simp [pair,disjoint_insert_left,q₃,q₄])
  have z : Pf.pf (expanded D d) (pair (pool I d) h i) = 0 := by
    simpa only [pair,insert_union,empty_union] using u.nil n
  have t := triple g f z e₁ g₁ e₂ g₂ e₃ g₃ l
  rw [base_flux,swap,swap (low D d (pair ∅ y h))] at t
  exact t


end
end FastLDMI.Even
