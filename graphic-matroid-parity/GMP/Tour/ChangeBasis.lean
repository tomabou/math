import GMP.Tour.Basis
import GMP.Graphic.Pivot

/-!
# Incidence dictionaries obtained by nonsingular exchanges

We are given only the old coordinates of each proposed edge and a
two-sided inverse for this coordinate matrix. This suffices to build
the new basis, prove the spanning property, and identify every entry
of its tour oracle. In the block case the resulting matrix is the
graphic pivot matrix.
-/

namespace GMP.Tour

open Module Matrix GMP.Graphic

variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem eval_columns (B : Basis I Bit (Greedy.Vector n)) (v : J → Greedy.Vector n)
    (U : Mat I J) (cols : ∀ i j, B.coord i (v j) = U i j) (x : Vec J) (i : I) :
    B.coord i (∑ j, x j • v j) = (U *ᵥ x) i := by
  simp only [map_sum,map_smul,smul_eq_mul,cols,mulVec,dotProduct]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem basis_of_inverse [DecidableEq I] [DecidableEq J]
    (B : Basis I Bit (Greedy.Vector n)) (v : J → Greedy.Vector n)
    (U : Mat I J) (X : Mat J I) (cols : ∀ i j, B.coord i (v j) = U i j)
    (ux : U * X = 1) (xu : X * U = 1) :
    ∃ B' : Basis J Bit (Greedy.Vector n), ∀ j, B' j = v j := by
  have independent : LinearIndependent Bit v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq j
    have zero : U *ᵥ c = 0 := by
      funext i
      rw [← eval_columns B v U cols,eq,map_zero]
      rfl
    have value := congrArg (X *ᵥ ·) zero
    rw [mulVec_mulVec,xu,one_mulVec,mulVec_zero] at value
    exact congrFun value j
  have span : ⊤ ≤ Submodule.span Bit (Set.range v) := by
    intro z _
    let c := fun i => B.coord i z
    have eq : ∑ j, (X *ᵥ c) j • v j = z := by
      apply B.ext_elem_iff.mpr
      intro i
      change B.coord i _ = c i
      rw [eval_columns B v U cols,mulVec_mulVec,ux,one_mulVec]
    rw [← eq]
    apply Submodule.sum_mem
    exact fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  exact ⟨Basis.mk independent span,fun j => Basis.mk_apply _ _ j⟩

variable {G : Instance (Fin n) (Fin m)} {old fresh : ℕ → Bool}
    {name : I → ℕ} {next : J → ℕ} {B : Basis I Bit (Greedy.Vector n)}

omit [Fintype I] [Fintype J] in
structure Names (n m : ℕ) (fresh : ℕ → Bool) (next : J → ℕ) : Prop where
  bound : ∀ j, next j < 2*m+n
  active : ∀ j, fresh (next j) = true
  unique : Function.Injective next
  onto : ∀ e < 2*m+n, fresh e = true → ∃ j, next j = e

theorem Names.dictionary [DecidableEq I] [DecidableEq J] (h : Names n m fresh next)
    (B : Basis I Bit (Greedy.Vector n)) (U : Mat I J) (X : Mat J I)
    (cols : ∀ i j, B.coord i (column G (next j)) = U i j)
    (ux : U * X = 1) (xu : X * U = 1) :
    ∃ B' : Basis J Bit (Greedy.Vector n), Dictionary G fresh next B' := by
  obtain ⟨B',eq⟩ := basis_of_inverse B (column G ∘ next) U X cols ux xu
  exact ⟨_,h.bound,h.active,h.unique,h.onto,eq⟩

theorem Names.spanning [DecidableEq I] [DecidableEq J] (h : Names n m fresh next)
    (B : Basis I Bit (Greedy.Vector n)) (U : Mat I J) (X : Mat J I)
    (cols : ∀ i j, B.coord i (column G (next j)) = U i j)
    (ux : U * X = 1) (xu : X * U = 1) :
    Spanning (n+1) (2*m+n) (home G) fresh := by
  obtain ⟨_,d⟩ := h.dictionary B U X cols ux xu
  exact d.spanning

def table (n : ℕ) (rank : ℕ → ℕ) {A C : Type} (rows : A → ℕ) (cols : C → ℕ) : Mat A C :=
  Matrix.of fun i j =>
    coord rank (arc (n+1) (rows i) false) (arc (n+1) (rows i) true)
      (arc (n+1) (cols j) false) (arc (n+1) (cols j) true)

omit [Fintype I] in
theorem Dictionary.coefficients {C : Type} {rot rank : ℕ → ℕ}
    {B' : Basis J Bit (Greedy.Vector n)} (h : Dictionary G fresh next B')
    (o : Realizes G fresh rot rank) (outside : C → ℕ) (bound : ∀ j, outside j < 2*m+n)
    (B : Basis I Bit (Greedy.Vector n)) (U : Mat I J)
    (cols : ∀ i j, B.coord i (column G (next j)) = U i j) (i : I) (k : C) :
    (U * table n rank next outside) i k = B.coord i (column G (outside k)) := by
  rw [Matrix.mul_apply]
  refine Eq.trans (b := ∑ j, B.repr (B' j) i * B'.repr (column G (outside k)) j) ?_
    (B.sum_repr_mul_repr B' _ _)
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [table,Matrix.of_apply,h.matrix o _ _ (bound k),← cols,h.entry]
  rfl

end GMP.Tour
