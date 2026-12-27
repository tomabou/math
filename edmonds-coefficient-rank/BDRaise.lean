import BDPivot
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Rank augmentation and maximality

The output is a point attaining maximum numerical rank over the entire
infinite base field. Each oracle answer comes from a finite transfer
search with a bounded number of moves.
-/

open Polynomial
set_option autoImplicit false
noncomputable section
namespace BoundedRank

variable {d n : ℕ} {F Y Z : Type} [Field F]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    [FiniteDimensional F Y]

theorem unit_line (A B : Module.End F Y) {c : F} (ok : IsUnit (A+c • B)) :
    ExceptAtMost (Module.finrank F Y) (fun t : F => IsUnit (A+t • B)) := by
  classical
  let ι := Fin (Module.finrank F Y)
  let E : Module.End F Y ≃ₐ[F] Matrix ι ι F :=
    LinearMap.toMatrixAlgEquiv (Module.finBasis F Y)
  let P : Matrix ι ι F[X] :=
    Matrix.of (fun i j => C (E A i j) + X * C (E B i j))
  have evalP (t : F) : (evalRingHom t).mapMatrix P = E (A + t • B) := by
    ext i j
    simp [P, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
    exact mul_comm _ _
  have unitP (t : F) : IsUnit (A + t • B) ↔ P.det.eval t ≠ 0 := by
    rw [← isUnit_map_iff E, ← evalP, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det, coe_evalRingHom, isUnit_iff_ne_zero]
  have dp (i j : ι) : (P i j).natDegree ≤ 1 := by
    simp only [P, Matrix.of_apply]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · apply natDegree_mul_le.trans
      simp
  have dd : P.det.natDegree ≤ Module.finrank F Y := by
    simpa [ι] using detDegree P dp
  exact (poly_nonzero _ dd ((unitP c).mp ok)).mono fun t => (unitP t).mpr

/-- Rank at a point on a line is a lower bound on rank at all but
finitely many points. -/
theorem rank_line (A B : Y →ₗ[F] Z) (c : F) :
    ExceptAtMost (rk (A+c • B)) (fun t : F => rk (A+c • B) ≤ rk (A+t • B)) := by
  let M := A+c • B
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective M.rangeRestrict
    M.range_rangeRestrict
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective M.range.subtype
    (LinearMap.ker_eq_bot.mpr M.range.subtype_injective)
  let E := l ∘ₗ A ∘ₗ r
  let G := l ∘ₗ B ∘ₗ r
  have e (t : F) : E + t • G = l ∘ₗ (A+t • B) ∘ₗ r := by
    apply LinearMap.ext
    intro u
    simp [E,G]
  have ok : IsUnit (E+c • G) := by
    suffices eq : E+c • G = 1 from eq.symm ▸ isUnit_one
    rw [e]
    change (l ∘ₗ M ∘ₗ r) = 1
    have h : M ∘ₗ r = M.range.subtype := by
      apply LinearMap.ext
      intro y
      exact congrArg Subtype.val (LinearMap.congr_fun hr y)
    rw [h,hl]
    rfl
  apply (unit_line E G ok).mono
  intro t ht
  rw [e,LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot] at ht
  have inj : Function.Injective ((A+t • B) ∘ₗ r) :=
    fun _ _ eq => ht (congrArg l eq)
  change Module.finrank F M.range ≤ _
  rw [← LinearMap.finrank_range_of_inj inj]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

namespace Update
variable (s : Update d n F Y Z) {A : Y →ₗ[F] Z} {G : Z →ₗ[F] Y}
    {x z : Point n F} [Infinite F]

theorem regular_improvement (G : Z →ₗ[F] Y) (better : rk A < rk (s.pencil A x)) :
    ∃ u, Reg (s.core G) u ∧ rk A < rk (s.pencil A u) := by
  have reg := along_reg (s.core G) 0 x 0 (by simp)
  obtain ⟨t,ok,ne⟩ := (reg.and (rank_line A (s.delta x) 1)).exists_good
  refine ⟨t • x,by simpa using ok,lt_of_lt_of_le better ?_⟩
  rw [s.pencil_smul]
  simpa only [one_smul] using ne

variable {s} {grid : Finset F} {L : ℕ}

/-- Check ranks directly on the translated small grid. No choice of
a test functional is required by the algorithm. -/
theorem improve_iff (piv : Pivot A G) (hit : Hitter (s.core G) 1 L grid z) :
    (∃ x, rk A < rk (s.pencil A x)) ↔
      ∃ y, Small L grid y ∧ rk A < rk (s.pencil A (z+y)) := by
  constructor
  · rintro ⟨x,better⟩
    obtain ⟨u,ok,raise⟩ := s.regular_improvement G better
    have ne := (rank_test piv ok).mp raise
    obtain ⟨b,hb⟩ : ∃ b, s.schur A G u b ≠ 0 := by
      by_contra! bad
      exact ne (LinearMap.ext bad)
    obtain ⟨a,ha⟩ := Module.Projective.exists_dual_ne_zero F hb
    let g := fun M : Block d n F => a (s.outMap A G (Matrix.toLin' M (s.inMap A G b)))
    have fit : Fits 1 g := Fits.linear_entry (a ∘ₗ s.outMap A G) (s.inMap A G b)
    obtain ⟨y,ys,good,nz⟩ := (hit g fit).mp ⟨u,ok,ha⟩
    refine ⟨y,ys,(rank_test piv good).mpr ?_⟩
    intro eq
    apply nz
    change a (s.schur A G (z+y) b) = 0
    rw [eq,LinearMap.zero_apply,map_zero]
  · rintro ⟨y,_,hy⟩
    exact ⟨_,hy⟩

end Update
end BoundedRank
