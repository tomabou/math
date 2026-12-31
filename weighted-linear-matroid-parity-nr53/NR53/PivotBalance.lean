import NR53.PivotColor
import NR53.BiForm

/-! A nonsingular bipartite principal block has equal numbers of coordinates of each side, including over fields of characteristic two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin
open Finset Matrix Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {K N B : Matrix I I F} {X : List I} {side : I → Bool} {i j : I}

theorem regular_perm {J : Type} [Fintype J] (e : J ≃ I) :
    Regular (K.submatrix e e) ↔ Regular K := by
  rw [range_regular,Set.range_eq_univ.mpr e.surjective,and_iff_right e.injective]
  exact ⟨fun t x h => t x (fun i s => (s trivial).elim) (fun i _ => congrFun h i),
    fun t x _ v => t x (funext fun i => v i trivial)⟩

theorem colors (c : Alt K) (q : Graded K side Bool.not) (v : Regular K) :
    Fintype.card I = 2 * Fintype.card {i // side i = true} := by
  let P := fun i => side i = true
  let e := Equiv.sumCompl P
  let B := K.submatrix (Subtype.val : {i // P i} → I)
    (Subtype.val : {i // ¬P i} → I)
  have z (i j) (h : side i = side j) : K i j = 0 := by
    by_contra t
    have p := q i j t
    rw [← h] at p
    cases u : side i <;> simp [u] at p
  have t : K.submatrix e e = biForm B := by
    ext (i|i) (j|j)
    · exact z _ _ (i.property.trans j.property.symm)
    · rfl
    · exact c.entry i.val j.val
    · exact z _ _ ((Bool.eq_false_iff.mpr i.property).trans
        (Bool.eq_false_iff.mpr j.property).symm)
  have u := (regular_perm (K:=K) e).mpr v
  rw [t,bi_regular] at u
  rw [← Fintype.card_congr e,Fintype.card_sum,← u.2,two_mul]

theorem block_size (e : Alt K) (q : Graded K side Bool.not) (r : Regular (corner K X)) :
    Fintype.card (Chosen X) ≤ 2 * Fintype.card {i // side i = true} := by
  have a : Alt (corner K X) := by
    have u : physical (matrixForm e) = K := by ext i j;exact matrix_at e i j
    rw [← u]
    exact (matrixForm e).table_alt (axis F ∘ (Subtype.val : Chosen X → I))
  rw [colors a (q.sub (Subtype.val : Chosen X → I)) r]
  apply Nat.mul_le_mul_left
  refine Fintype.card_le_of_injective
    (fun i : {i : Chosen X // side i.val = true} => (⟨i.val.val,i.property⟩ : {i // side i = true})) ?_
  intro i j e
  exact Subtype.ext (Subtype.ext (congrArg (fun k : {k // side k = true} => k.val) e))

theorem switched_size (q : Graded K side Bool.not) (e : Alt K) (r : Regular (corner K X)) :
    Fintype.card {i // switched side X i = true} ≤ 3 * Fintype.card {i // side i = true} := by
  let f : {i // switched side X i = true} → Chosen X ⊕ {i // side i = true} := fun i =>
    if h : i.val ∈ X then .inl ⟨i.val,h⟩
    else .inr ⟨i.val,by simpa [switched,h] using i.property⟩
  let g : Chosen X ⊕ {i // side i = true} → I := Sum.elim Subtype.val Subtype.val
  have a (i) : g (f i) = i.val := by unfold f;split <;> rfl
  have b : Function.Injective f := by
    intro i j e
    exact Subtype.ext ((a i).symm.trans ((congrArg g e).trans (a j)))
  have t := Fintype.card_le_of_injective _ b
  rw [Fintype.card_sum] at t
  have := block_size e q r
  omega

end NR53.Wedge.Spin
