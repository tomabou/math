import PfaffianRecognition.Answer

/-!
# Matching monomials and the test for a prescribed orientation

Equation (2) of the paper uses a product over edges. The determinant
calculation uses a product over vertices. The listing permutation from
the sign proof identifies these conventions at every evaluation point.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank

variable {n m g L : ℕ} {G : Graph n m} {σ : Perm n} {F : Type} [Field F]

def monomial (G : Graph n m) (σ : Perm n) (x : Point m F) : F :=
  ∏ e : Chosen G σ, x e.val

theorem weight_square (h : Simple G) (p : Perfect G σ) (x : Point m F) :
    weight G σ x = monomial G σ x ^ 2 := by
  calc
    weight G σ x = ∏ u : Chosen G σ × Fin 2, x u.1.val := by
      symm
      apply Fintype.prod_equiv (toLex.trans (listing h p))
      rintro ⟨e,k⟩
      change x e.val = tutte G x (endpoint G e.val k) (σ (endpoint G e.val k))
      have a : σ (G e.val).1 = (G e.val).2 := e.property
      have b := p.twice (G e.val).1
      rw [a] at b
      symm
      apply tutte_of_joins h
      fin_cases k
      · exact Or.inl (by simp [endpoint,a])
      · exact Or.inr (by simp [endpoint,b])
    _ = monomial G σ x ^ 2 := by
      rw [Fintype.prod_prod_type]
      simp [monomial,Finset.prod_pow]

variable [CharP F 2]

/-- Both expansions hold without any regularity hypothesis. -/
theorem matching_expansions (h : Simple G) (u : Bits m) (x : Point m F) :
    (tutte G x).det = ∑ σ ∈ matchings G, monomial G σ x ^ 2 ∧
    bad G u x = ∑ σ ∈ matchings G, embed F (residual G σ u) * monomial G σ x ^ 2 := by
  rw [det_tutte,bad_eq h]
  constructor
  · exact Finset.sum_congr rfl fun _ p => weight_square h (mem_matchings.mp p) x
  · apply Finset.sum_congr rfl
    intro σ p
    rw [weight_square h (mem_matchings.mp p),mul_comm]

omit [CharP F 2] in
/-- Given a complete grid, the two sign choices suffice to check b. -/
theorem prescribed_iff (h : Simple G) {grid : Fin g → F} {x : Point m F}
    (ok : Complete L grid G x) (b : Direction m) :
    EqualSigns h b ↔ search L grid G x (assignment b false) = none ∨
      search L grid G x (assignment b true) = none := by
  rw [← pfaffian_iff_signs,orientation_iff,ok,ok]
  constructor
  · rintro ⟨_ | _,q⟩
    · exact Or.inl q
    · exact Or.inr q
  · rintro (q | q)
    · exact ⟨false,q⟩
    · exact ⟨true,q⟩

end Pfaffian
