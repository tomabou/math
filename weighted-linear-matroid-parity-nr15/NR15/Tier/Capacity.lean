import NR15.Tier.Leaf
import NR15.Tier.Partition
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Dimension bounds for the independent labels of the two colours. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active Incidence
variable {F R I : Type} [Field F] [DecidableEq I] [Fintype R] [Fintype I]
  (A : I × Bool → R → F) (key : Label I → ℤ)

theorem column_mem (s : Label I) :
    column A s ∈ LinearMap.ker (extend (F := F) A) := by
  apply LinearMap.mem_ker.mpr
  ext j
  change (∑ i : I × Bool, column A s i • A i) j = 0
  rw [Finset.sum_apply,Fintype.sum_prod_type,← column_full A s (coord F j)]
  apply sum_congr rfl
  intro i _
  simp [coord,mul_comm,add_comm]

theorem size (h : Price key) (full : Function.Surjective (extend (F := F) A))
    (s : Finset (Label I)) (hs : ∀ x ∈ s, x ∈ (standard A key).good) :
    s.card ≤ 2 * Fintype.card I := by
  let K := LinearMap.ker (extend (F := F) A)
  let v : ↥s → Dual F (R → F) × K :=
    fun x => (row A x, ⟨column A x, column_mem A x⟩)
  let f : Dual F (R → F) × K →ₗ[F] Space F R I := LinearMap.prodMap LinearMap.id K.subtype
  have good : LinearIndepOn F (vector A) s :=
    (greedy_indep F (vector A) h.strict).mono (fun x hx => hs x hx)
  have u : LinearIndependent F v := LinearIndependent.of_comp f good
  have t := u.fintype_card_le_finrank
  rw [Fintype.card_coe,finrank_prod,Subspace.dual_finrank_eq] at t
  have eq := (extend (F := F) A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr full,finrank_top,finrank_pi F (ι := I × Bool),
    Fintype.card_prod,Fintype.card_bool,mul_comm] at eq
  exact t.trans_eq eq

theorem rows_size (h : Price key)
    (s : Finset (Label I)) (hs : ∀ x ∈ s, x ∈ (standard A key).good) :
    (rows (standard A key).col s).card ≤ Fintype.card R := by
  let t := rows (standard A key).col s
  have good : LinearIndepOn F (vector A) t :=
    (greedy_indep F (vector A) h.strict).mono (fun x hx => hs x (mem_filter.mp hx).1)
  let f := LinearMap.inl F (Dual F (R → F)) (I × Bool → F)
  let v : ↥t → Dual F (R → F) := fun x => row A x
  have u : LinearIndependent F v := by
    apply LinearIndependent.of_comp f
    have eq : f ∘ v = vector A ∘ Subtype.val (p := fun x => x ∈ t) := by
      funext x
      refine Prod.ext ?_ ?_
      · rfl
      ext i
      change (0 : F) = column A x i
      by_contra n
      have q := column_role A key (Ne.symm n)
      exact Bool.noConfusion (q.symm.trans (mem_filter.mp x.property).2)
    rw [eq]
    exact good
  simpa [Subspace.dual_finrank_eq,finrank_pi] using u.fintype_card_le_finrank

theorem common [Nontrivial I] (price : Price key) (links : Linked A key)
    (full : Function.Surjective (extend (F := F) A)) :
    ∃ J : Finset I, 2*J.card ≤ 3*(Fintype.card R - 1) ∧
      ∀ x ∈ greedy F (vector A) key, (x \ J).card ≤ 1 :=
  (laws A key price links).cover (leaf A key price links)
    (size A key price full) (rows_size A key price)

end NR15.Tier.Exterior
