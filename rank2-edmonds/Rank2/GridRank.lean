import Rank2.Projective
import Rank2.BaseChange
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision

/-! The grid rank is precisely the symbolic rank up to the compression
offset. A one-variable deformation justifies points at infinity. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Matrix

variable {K L : Type} [Field K] [Field L] {I J : Type} [Fintype I] [Fintype J]

theorem rank_map_le (M : Matrix I J K) (f : K →+* L) :
    (M.map f).rank ≤ M.rank := by
  obtain ⟨i,j,h⟩ := exists_minor (M.map f)
  apply minor_le (i := i) (j := j)
  intro hz
  apply h
  change (f.mapMatrix (M.submatrix i j)).det = 0
  rw [← f.map_det,hz,map_zero]

namespace Grid
open Pencil Compress
variable {n p m r : ℕ} {a : Data n p m K} {B : Basic m K}

theorem clear (B : Basic m K) (u v : Fin m → K) (hu : ∀ i, u i ≠ 0) :
    (hom B u v).rank ≤ (B.value (scales (fun i => v i/u i))).rank := by
  let D := fromBlocks (1 : Matrix (Line m) (Line m) K) 0 0 (scales u)
  have he : scales (fun i => v i / u i) * scales u = scales v := by
    unfold scales
    rw [Matrix.diagonal_mul_diagonal]
    simp [div_mul_cancel₀ _ (hu _)]
  have hh : hom B u v = B.value (scales (fun i => v i/u i)) * D := by
    rw [hom_eq]
    unfold Core.value D
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.add_mul, Matrix.mul_assoc, he]
  rw [hh]
  exact Matrix.rank_mul_le_left _ _

theorem upper_affine (h : Universal (base a) (Pencil.u a) (Pencil.v a) r B)
    (f : K →+* L) (s : Support m) (x : Fin m → L) :
    r + ((B.map f).value (scales (masked s x))).rank ≤ 2*m + Pencil.rank a s := by
  rw [← h L f]
  have hp := numeric_le (extend f a) s x
  rw [numeric,atPoint_formula,rank_extend] at hp
  rw [line_size,Nat.mul_comm m]
  exact Nat.add_le_add_left hp _

theorem hom_upper_nonzero (h : Universal (base a) (Pencil.u a) (Pencil.v a) r B)
    (f : K →+* L) (s : Support m) (u v : Fin m → L)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, s i = false → v i = 0) :
    r + (hom (B.map f) u v).rank ≤ 2*m + Pencil.rank a s := by
  have he : masked s (fun i => v i / u i) = fun i => v i / u i := by
    funext i
    cases hi : s i <;> simp [masked,hi,hv]
  have hh := upper_affine h f s (fun i => v i / u i)
  rw [he] at hh
  exact (Nat.add_le_add_left (clear _ _ _ hu) _).trans hh

section Deform
open Polynomial

def deform (B : Basic m K) (u v : Fin m → K) : Matrix (Box m) (Box m) K[X] :=
  hom (changeRing B C) (fun i => X + C (u i)) (fun i => C (v i))

theorem deform_zero (B : Basic m K) (u v : Fin m → K) :
    (deform B u v).map (evalRingHom 0) = hom B u v := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;>
    simp [deform,hom,changeRing,evalRingHom,apply_ite]

theorem hom_upper (h : Universal (base a) (Pencil.u a) (Pencil.v a) r B)
    (s : Support m) (u v : Fin m → K) (hv : ∀ i, s i = false → v i = 0) :
    r + (hom B u v).rank ≤ 2*m + Pencil.rank a s := by
  let F := FractionRing K[X]
  let l : K[X] →+* F := algebraMap K[X] F
  let f := l.comp (C : K →+* K[X])
  rw [← deform_zero]
  apply (Nat.add_le_add_left (specialization_le _ _) _).trans
  unfold fracRank deform
  rw [map_hom]
  apply hom_upper_nonzero h f
  · intro i
    change l (X + C (u i)) ≠ 0
    exact fun he => X_add_C_ne_zero _ ((IsFractionRing.injective K[X] F)
      (he.trans (map_zero l).symm))
  · intro i hi
    simp [hv i hi]

end Deform

theorem point_upper (h : Universal (base a) (Pencil.u a) (Pencil.v a) r B)
    (c : Word m) {s : Support m} (hc : active c ≤ s) :
    r + (point B c).rank ≤ 2*m + Pencil.rank a s := by
  apply hom_upper h
  intro i hi
  have h0 : c i = 0 := by
    by_contra hne
    have hon := Support.of_true hc (i := i) (by simp [active,hne])
    simp [hi] at hon
  simp [h0,second]

theorem maximum (h : Universal (base a) (Pencil.u a) (Pencil.v a) r B)
    (s : Support m) : ∃ c : Word m, active c ≤ s ∧
      r + (point B c).rank = 2*m + Pencil.rank a s := by
  let f := liftHom m K
  have hm : masked s (generic s K) = generic s K := by
    funext i
    cases hi : s i <;> simp [masked,generic,hi]
  obtain ⟨c,hc,hmax⟩ := hit (B.map f) s (generic s K)
  rw [hm] at hmax
  refine ⟨c,hc,Nat.le_antisymm (point_upper h c hc) ?_⟩
  rw [rank_reduction h s]
  apply Nat.add_le_add_left
  have hd := rank_map_le (point B c) f
  rw [map_point] at hd
  exact hmax.trans hd

end Grid
end Rank2
