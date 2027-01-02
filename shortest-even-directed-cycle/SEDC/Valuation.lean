import SEDC.GraphWeight
import SEDC.Parity
import Mathlib.RingTheory.MvPolynomial.Basic
import WeightedEdmonds.Scaling.Polynomials

/-!
# The minimum weight is the shortest even directed cycle length

A term involving a Y variable costs at least the sentinel. We may therefore
put Y equal to zero when inspecting coefficients below the sentinel. The
remaining polynomial is the determinant times the sum over odd permutations.

A cheapest term of the odd sum, if it beats the sentinel, survives the
multiplication. In fact only the identity permutation in the determinant has
cost zero. With this choice fixed, the exponent vector identifies the odd
permutation uniquely.
-/

noncomputable section

namespace SEDC

set_option autoImplicit false

open Equiv Finset MvPolynomial WScaling WScaling.Polynomial

namespace Valuation

variable {n : ℕ} {k : Type} [Field k]

/-- Exponents of a single permutation monomial in the first block. -/
def permExp (σ : Perm (Fin n)) : Mon (n*n + n*n) :=
  ∑ i, Finsupp.single (xIdx i (σ i)) 1

theorem permExp_apply (σ : Perm (Fin n)) (i j : Fin n) :
    permExp σ (xIdx i j) = if σ i = j then 1 else 0 := by
  rw [permExp, Finsupp.finset_sum_apply, Fintype.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro u hu
    simp [hu]

theorem permExp_injective : Function.Injective (permExp (n := n)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have h1 : permExp τ (xIdx i (σ i)) = 1 := by rw [← h, permExp_apply, if_pos rfl]
  by_contra hn
  rw [permExp_apply, if_neg (Ne.symm hn)] at h1
  exact zero_ne_one h1

def permCost (G : Graph n) (σ : Perm (Fin n)) : ℤ :=
  ∑ i, graphWeight G (xIdx i (σ i))

theorem dot_permExp (G : Graph n) (σ : Perm (Fin n)) :
    dot (graphWeight G) (permExp σ) = permCost G σ := by
  rw [dot_sum, permExp, permCost]
  simp only [Finsupp.finset_sum_apply, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (xIdx i (σ i))]
  · simp
  · intro j hj
    rw [Finsupp.single_eq_of_ne hj, Nat.cast_zero, mul_zero]

theorem dot_pair (G : Graph n) (τ σ : Perm (Fin n)) :
    dot (graphWeight G) (permExp τ + permExp σ : Mon (n*n + n*n)) =
      permCost G τ + permCost G σ := by
  rw [← dot_permExp, ← dot_permExp]
  simp only [dot_sum, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

theorem permCost_nonneg (G : Graph n) (σ : Perm (Fin n)) : 0 ≤ permCost G σ :=
  Finset.sum_nonneg fun i _ => graphWeight_nonneg G (xIdx i (σ i))

theorem term_le_permCost (G : Graph n) (σ : Perm (Fin n)) (i : Fin n) :
    graphWeight G (xIdx i (σ i)) ≤ permCost G σ :=
  Finset.single_le_sum (f := fun j => graphWeight G (xIdx j (σ j)))
    (fun j _ => graphWeight_nonneg G (xIdx j (σ j))) (mem_univ i)

theorem permCost_pos (G : Graph n) {τ : Perm (Fin n)} (ht : τ ≠ 1) :
    0 < permCost G τ := by
  obtain ⟨i, hi⟩ := not_forall.mp (fun h => ht (Equiv.ext h))
  change τ i ≠ i at hi
  refine lt_of_lt_of_le ?_ (term_le_permCost G τ i)
  rw [w_x, if_neg hi.symm]
  split <;> omega

@[simp] theorem permCost_one (G : Graph n) : permCost G 1 = 0 := by
  simp [permCost]

theorem permCost_of_allowed {G : Graph n} {σ : Perm (Fin n)} (h : Allowed G σ) :
    permCost G σ = σ.support.card := by
  calc
    _ = ∑ i : Fin n, if i ∈ σ.support then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : σ i = i
      · simp [hi]
      · simp [hi, Ne.symm hi, h i hi]
    _ = _ := by
      rw [Finset.sum_boole, show univ.filter (· ∈ σ.support) = σ.support by ext; simp]

theorem shortest_le_permCost (G : Graph n) {σ : Perm (Fin n)} (hs : σ.sign = -1) :
    (shortestLength G : ℤ) ≤ permCost G σ := by
  by_cases h : Allowed G σ
  · rw [permCost_of_allowed h]
    exact Int.ofNat_le.mpr (shortestLength_le_oddTerm ⟨hs, h⟩)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨hi, he⟩ := Classical.not_imp.mp hi
    have hle := term_le_permCost G σ i
    rw [w_x, if_neg hi.symm, if_neg he] at hle
    have := shortestLength_le_sentinel G
    omega

/-- Keep the X variables and specialize the Y variables to zero. -/
def eraseY (n : ℕ) (k : Type) [Field k] :
    Poly (n*n + n*n) k →ₐ[k] Poly (n*n + n*n) k :=
  aeval (fun z : Fin (n*n + n*n) => if z.val < n*n then X z else 0)

private theorem small_support (G : Graph n) (d : Mon (n*n + n*n))
    (hd : dot (graphWeight G) d < (n : ℤ) + 1) :
    ∀ z ∈ d.support, z.val < n*n := by
  intro z hz
  by_contra h
  have hw : graphWeight G z = (n : ℤ) + 1 := by rw [graphWeight, dif_neg h]
  have hle : graphWeight G z * (d z : ℤ) ≤ dot (graphWeight G) d := by
    rw [dot_sum]
    exact Finset.single_le_sum (f := fun i => graphWeight G i * (d i : ℤ))
      (fun i _ => mul_nonneg (graphWeight_nonneg G i) (Int.natCast_nonneg _)) (mem_univ z)
  have hzpos : 1 ≤ (d z : ℤ) := by
    have := Finsupp.mem_support_iff.mp hz
    omega
  have := le_mul_of_one_le_right (graphWeight_nonneg G z) hzpos
  omega

/-- Specializing the second block does not change coefficients below the
sentinel, even if the polynomial is not multilinear. -/
theorem coeff_eraseY (G : Graph n) (d : Mon (n*n + n*n))
    (hd : dot (graphWeight G) d < (n : ℤ) + 1) (P : Poly (n*n + n*n) k) :
    coeff d (eraseY n k P) = coeff d P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add]
  | monomial e c =>
    by_cases he : ∀ z ∈ e.support, z.val < n*n
    · have hm : eraseY n k (monomial e c) = monomial e c := by
        rw [eraseY, aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod, Finsupp.prod]
        congr 1
        refine Finset.prod_congr rfl fun z hz => ?_
        rw [if_pos (he z hz)]
      rw [hm]
    · have hne : e ≠ d := fun h => he (h.symm ▸ small_support G d hd)
      obtain ⟨z, hz⟩ := not_forall.mp he
      obtain ⟨hz, hzy⟩ := Classical.not_imp.mp hz
      have hm : eraseY n k (monomial e c) = 0 := by
        rw [eraseY, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hz, mul_zero]
        rw [if_neg hzy, zero_pow (Finsupp.mem_support_iff.mp hz)]
      rw [hm, coeff_zero, coeff_monomial, if_neg hne]

variable [CharP k 2]

/-- After removing the second block, the exponent of a term records a
permutation from the determinant and an odd permutation from the marked sum. -/
theorem eraseY_F (n : ℕ) (k : Type) [Field k] [CharP k 2] :
    eraseY n k (F n k) = ∑ τ : Perm (Fin n),
      ∑ σ ∈ (Perm.ofSign (-1) : Finset (Perm (Fin n))),
        monomial (permExp τ + permExp σ) (1 : k) := by
  let v : Fin (n*n + n*n) → Poly (n*n + n*n) k :=
    fun z => if z.val < n*n then X z else 0
  have hom : eraseY n k (F n k) =
      (Xmat n v + Ymat n v).det * H (Xmat n v) (Xmat n v + Ymat n v) := by
    apply hom_F (eraseY n k).toRingHom
    intro z
    exact aeval_X v z
  have hx : Xmat n v = Xmat n X := by
    refine Matrix.ext fun i j => ?_
    have hi : (xIdx i j).val < n*n := (finProdFinEquiv (i, j)).isLt
    simp [v, hi]
  have hy : Ymat n v = 0 := by
    refine Matrix.ext fun i j => ?_
    have hi : n*n ≤ (yIdx i j).val := Nat.le_add_right _ _
    simp [v, not_lt.mpr hi]
  have hp (σ : Perm (Fin n)) :
      (∏ i, Xmat n (X (R := k)) i (σ i)) = monomial (permExp σ) (1 : k) := by
    rw [permExp, monomial_sum_one]
    rfl
  rw [hom, hx, hy, add_zero, H_self, det_eq_sum_perm, Matrix.detp, Finset.sum_mul_sum]
  simp only [hp, monomial_mul, one_mul]

theorem low_coeff (k : Type) [Field k] [CharP k 2] (G : Graph n) (d : Mon (n*n + n*n))
    (hd : dot (graphWeight G) d < (n : ℤ) + 1) :
    coeff d (F n k) = ∑ τ : Perm (Fin n),
      ∑ σ ∈ (Perm.ofSign (-1) : Finset (Perm (Fin n))),
        if permExp τ + permExp σ = d then (1 : k) else 0 := by
  rw [← coeff_eraseY G d hd, eraseY_F]
  simp only [coeff_sum, coeff_monomial]

/-- No supported exponent has cost smaller than the graph minimum. -/
theorem lower_bound (G : Graph n) {d : Mon (n*n + n*n)} (hd : d ∈ (F n k).support) :
    (shortestLength G : ℤ) ≤ dot (graphWeight G) d := by
  by_contra h
  have hb : dot (graphWeight G) d < (n : ℤ) + 1 := by
    have := shortestLength_le_sentinel G
    omega
  have hc := mem_support_iff.mp hd
  rw [low_coeff k G d hb] at hc
  obtain ⟨τ, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨σ, hs, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have hm : permExp τ + permExp σ = d := by
    by_contra hn
    exact he (if_neg hn)
  rw [← hm, dot_pair] at h
  have := shortest_le_permCost G (Perm.mem_ofSign.mp hs)
  have := permCost_nonneg G τ
  omega

/-- Each cheapest allowed odd permutation contributes coefficient one.
At this weight the determinant must have contributed its identity term. -/
theorem cheapest_coeff (k : Type) [Field k] [CharP k 2] {G : Graph n}
    {σ : Perm (Fin n)} (ho : OddTerm G σ) (hs : σ.support.card = shortestLength G) :
    coeff (permExp (1 : Perm (Fin n)) + permExp σ) (F n k) = 1 := by
  have hd : dot (graphWeight G)
      (permExp (1 : Perm (Fin n)) + permExp σ : Mon (n*n + n*n)) < (n : ℤ) + 1 := by
    rw [dot_pair, permCost_one, zero_add, permCost_of_allowed ho.2]
    have := support_card_le σ
    omega
  rw [low_coeff k G _ hd, Finset.sum_eq_single_of_mem (1 : Perm (Fin n)) (mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem σ (Perm.mem_ofSign.mpr ho.1)]
    · exact if_pos rfl
    · intro ρ _ hr
      exact if_neg (fun h => hr (permExp_injective (add_left_cancel h)))
  · intro τ _ ht
    refine Finset.sum_eq_zero fun ρ hr => if_neg ?_
    intro he
    have heq := congrArg (fun e : Mon (n*n + n*n) => dot (graphWeight G) e) he
    dsimp only at heq
    rw [dot_pair, dot_pair, permCost_one, permCost_of_allowed ho.2, hs] at heq
    have := permCost_pos G ht
    have := shortest_le_permCost G (Perm.mem_ofSign.mp hr)
    omega

/-- If the optimum is below the sentinel, it is attained in the support. -/
theorem witness (k : Type) [Field k] [CharP k 2] {G : Graph n}
    (h : shortestLength G < n + 1) :
    ∃ d ∈ (F n k).support, dot (graphWeight G) d = (shortestLength G : ℤ) := by
  obtain ⟨σ, hc, hs⟩ := exists_shortestCycle h
  refine ⟨permExp (1 : Perm (Fin n)) + permExp σ, mem_support_iff.mpr ?_, ?_⟩
  · rw [cheapest_coeff k hc.oddTerm hs]
    exact one_ne_zero
  · rw [dot_pair, permCost_one, zero_add, permCost_of_allowed hc.2.2, hs]

end Valuation

/-- The search polynomial is nonzero as soon as two vertices are available,
irrespective of which graph will supply the weight vector. -/
theorem F_ne (n : ℕ) (k : Type) [Field k] [CharP k 2] (h : 2 ≤ n) : F n k ≠ 0 := by
  let G : Graph n := fun _ _ => true
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have ho : OddTerm G (Equiv.swap i j) := ⟨Perm.sign_swap hij, fun _ _ => rfl⟩
  have hl : shortestLength G < n + 1 :=
    Nat.lt_succ_of_le ((shortestLength_le_oddTerm ho).trans (support_card_le _))
  obtain ⟨d, hd, _⟩ := Valuation.witness k hl
  intro hf
  exact mem_support_iff.mp hd (by rw [hf, coeff_zero])

/-- The weighted minimum, capped at the sentinel, is exactly the length of
a shortest even simple directed cycle, including the no-cycle case. -/
theorem min_eq_length {n : ℕ} {k : Type} [Field k] [CharP k 2] {G : Graph n} {μ : ℤ}
    (h : WScaling.IsMin (terms (F n k)) (graphWeight G) μ) :
    min (n + 1) μ.toNat = shortestLength G := by
  obtain ⟨a, ha, hμ⟩ := h.2
  obtain ⟨e, he, rfl⟩ := terms_mem.mp ha
  change dot (graphWeight G) e = μ at hμ
  have lower := Valuation.lower_bound G he
  have hb := shortestLength_le_sentinel G
  by_cases hl : shortestLength G < n + 1
  · obtain ⟨d, hd, hcost⟩ := Valuation.witness k hl
    have upper := h.1 _ (terms_mem.mpr ⟨d, hd, rfl⟩)
    change μ ≤ dot (graphWeight G) d at upper
    omega
  · omega

end SEDC

end
