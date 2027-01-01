import RankTwo

/-! # Base change, including finite coefficient fields

Formal rank is invariant under field extension. In particular the search
can always be run over the rational function field in one fresh variable.
-/

set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F L J K : Type*} [Field F] [Field L] [Fintype J] [Fintype K]

theorem rank_comparison {R : Type*} [CommRing R]
    (M : Matrix J K R) (f : R →+* F) (g : R →+* L) (hg : Function.Injective g) :
    (M.map f).rank ≤ (M.map g).rank := by
  obtain ⟨a,b,h⟩ := rankMinors M f _ rfl
  have ne : (M.submatrix a b).det ≠ 0 := fun e => h (by rw [e,map_zero])
  have hn : g (M.submatrix a b).det ≠ 0 :=
    fun u => ne (hg (u.trans (map_zero g).symm))
  rw [RingHom.map_det] at hn
  exact minorBound _ (a := a) (b := b) hn

theorem rank_map (M : Matrix J K F) (f : F →+* L) :
    (M.map f).rank = M.rank := by
  have a := rank_comparison M f (RingHom.id F) (RingHom.id F).injective
  have b := rank_comparison M (RingHom.id F) f f.injective
  exact le_antisymm a b

theorem comm_map (M : Matrix J K (Poly I F)) (f : F →+* L) :
    commRank (M.map (MvPolynomial.map f)) = commRank M := by
  let g := algebraMap (Poly I F) (RF I F)
  let h := (algebraMap (Poly I L) (RF I L)).comp
    (MvPolynomial.map f : Poly I F →+* Poly I L)
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have hh : Function.Injective h := (IsFractionRing.injective (Poly I L) (RF I L)).comp
    (MvPolynomial.map_injective f f.injective)
  exact le_antisymm (rank_comparison M h g hg) (rank_comparison M g h hh)

variable [Fintype I]

theorem comm_pencil (A : Matrix J K F) (B : I → Matrix J K F) (f : F →+* L) :
    commRank (pencilMatrix (A.map f) (fun i => (B i).map f)) =
      commRank (pencilMatrix A B) := by
  rw [← comm_map (pencilMatrix A B) f]
  congr 1
  ext i j
  simp [pencilMatrix,Matrix.sum_apply,Matrix.map_apply,smul_eq_mul]

variable [DecidableEq I] [DecidableEq K]

theorem search_extension [Infinite L] (f : F →+* L)
    {grid : Finset L} (big : Net.gridLimit I < grid.card)
    (A : Matrix J K F) (B : I → Matrix J K F) (r : ∀ i, (B i).rank ≤ 2) :
    (∃ x n, Run grid (A.map f) (fun i => (B i).map f) x n) ∧
    ∀ x n, Run grid (A.map f) (fun i => (B i).map f) x n →
      n ≤ Fintype.card K - A.rank ∧
      (value (A.map f) (fun i => (B i).map f) x).rank = commRank (pencilMatrix A B) := by
  have r' : ∀ i, ((B i).map f).rank ≤ 2 := by
    intro i
    rw [rank_map]
    exact r i
  have h := rank_two_search big (A.map f) (fun i => (B i).map f) r'
  rw [rank_map,comm_pencil] at h
  exact h

abbrev Aux (F : Type*) [Field F] := FractionRing (Polynomial F)

def constants (F : Type*) [Field F] : F →+* Aux F :=
  (algebraMap (Polynomial F) (Aux F)).comp Polynomial.C

theorem infiniteAux (F : Type*) [Field F] : Infinite (Aux F) :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) (Aux F))

/-- A finite grid in one extension works for all pencils of the given shape.
The original polynomial matrix and its commutative rank are over F. -/
theorem all_fields (F I J K : Type*) [Field F]
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] [DecidableEq K] :
    ∃ grid : Finset (Aux F), grid.card = Net.gridLimit I + 1 ∧
      ∀ (A : Matrix J K F) (B : I → Matrix J K F), (∀ i, (B i).rank ≤ 2) →
      (∃ x n, Run grid (A.map (constants F)) (fun i => (B i).map (constants F)) x n) ∧
      ∀ x n, Run grid (A.map (constants F)) (fun i => (B i).map (constants F)) x n →
        n ≤ Fintype.card K - A.rank ∧
        (value (A.map (constants F)) (fun i => (B i).map (constants F)) x).rank =
          commRank (pencilMatrix A B) := by
  letI := infiniteAux F
  obtain ⟨grid,sz⟩ := Infinite.exists_subset_card_eq (Aux F) (Net.gridLimit I + 1)
  exact ⟨grid,sz,search_extension (constants F) (by rw [sz]; omega)⟩

end SymbolicRank

#print axioms SymbolicRank.all_fields

