import BDFactor
import BDAux

/-! # Base change, including finite coefficient fields

Formal rank is invariant under field extension. In particular the search
can always be run over the rational function field in one fresh variable.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

variable {I F L J K : Type} [Field F] [Field L] [Fintype J] [Fintype K]

theorem rank_comparison {R : Type} [CommRing R]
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

theorem comm_map (M : Matrix J K (PencilRing I F)) (f : F →+* L) :
    commRank (M.map (MvPolynomial.map f)) = commRank M := by
  let g := algebraMap (PencilRing I F) (RF I F)
  let h := (algebraMap (PencilRing I L) (RF I L)).comp
    (MvPolynomial.map f : PencilRing I F →+* PencilRing I L)
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have hh : Function.Injective h := (IsFractionRing.injective (PencilRing I L) (RF I L)).comp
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

end BoundedRank
