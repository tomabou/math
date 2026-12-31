import Rank2.Internal.Degree
import Rank2.BaseChange
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A rank-two pencil over a field of any characteristic. Linearizing
each labelled minor gives two moving columns per variable, regardless of
the dimensions of the original matrix. Any three distinct elements give
a simultaneous rank witness in the ground field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Pencil
open Internal MvPolynomial

variable {n p m r : ℕ} {K : Type} [Field K]
    {a : Data n p m K} {s : Support m} {z : Fin 3 → K}

def augmented (a : Data n p m K) (s : Support m) (I : Fin r → Fin n) (J : Fin r → Fin p) :
    Matrix (Line m ⊕ Fin r) (Line m ⊕ Fin r) (Pol m K) :=
  Matrix.fromBlocks 1
    (-Matrix.of fun q j => C (a.2.2 q.1 q.2 (J j)))
    (Matrix.of fun i q => if s q.1 then X q.1 * C (a.2.1 q.1 (I i) q.2) else 0)
    (Matrix.of fun i j => C (a.1 (I i) (J j)))

theorem augmented_det (a : Data n p m K) (s : Support m) (I : Fin r → Fin n)
    (J : Fin r → Fin p) : (augmented a s I J).det = minor a s I J := by
  let _ : Invertible (1 : Matrix (Line m) (Line m) (Pol m K)) := invertibleOne
  unfold augmented minor
  rw [Matrix.det_fromBlocks₁₁,Matrix.det_one,one_mul,invOf_one,
    Matrix.mul_one,Matrix.mul_neg,sub_neg_eq_add]
  congr 1
  ext i j : 1
  simp only [symbolic,Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply,Matrix.submatrix_apply]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hk : s k <;> simp [hk,entry,mul_add,mul_assoc]

theorem minor_degree (a : Data n p m K) (s : Support m) (I : Fin r → Fin n)
    (J : Fin r → Fin p) (k : Fin m) : Bdeg k (minor a s I J) 2 := by
  let w := Sum.elim (weight k) (fun _ : Fin r => 0)
  have hw : ∑ j, w j = 2 := by simp [w,Fintype.sum_sum_type,sum_weight]
  rw [← augmented_det]
  refine (Bdeg.det (w := w) ?_).mono hw.le
  rintro (i|i) (j|j)
  · simp only [augmented,Matrix.fromBlocks_apply₁₁,Matrix.one_apply]
    split
    · exact Bdeg.one _
    · exact Bdeg.zero _
  · simp only [augmented,Matrix.fromBlocks_apply₁₂,Matrix.neg_apply,Matrix.of_apply,←map_neg]
    exact Bdeg.const _ _
  · simp only [augmented,Matrix.fromBlocks_apply₂₁,Matrix.of_apply]
    split
    · exact (Bdeg.coord _ _).mul (Bdeg.const (n := 0) _ _)
    exact Bdeg.zero _
  · exact Bdeg.const _ _

theorem minor_at (a : Data n p m K) (s : Support m) (I : Fin r → Fin n)
    (J : Fin r → Fin p) (x : Fin m → K) :
    eval x (minor a s I J) = ((atPoint a s x).submatrix I J).det := by
  rw [minor,RingHom.map_det,← symbolic_eval]
  rfl

theorem minor_on_three {I : Fin r → Fin n} {J : Fin r → Fin p}
    (hz : Function.Injective z) (hm : minor a s I J ≠ 0) :
    ∃ c : Fin m → Fin 3, ((atPoint a s (z ∘ c)).submatrix I J).det ≠ 0 := by
  obtain ⟨c,hc⟩ := grid_eval_ne _ hm hz (by decide : 2 < 3) (minor_degree a s I J)
  exact ⟨c,by rwa [← minor_at]⟩

theorem three_grid (a : Data n p m K) (s : Support m) (hz : Function.Injective z) :
    ∃ c : Fin m → Fin 3, numeric a s (z ∘ c) = rank a s := by
  obtain ⟨I,J,h⟩ := fracRank_minor (symbolic a s)
  obtain ⟨c,hc⟩ := minor_on_three (a := a) (s := s) (I := I) (J := J) hz h
  exact ⟨c,Nat.le_antisymm (numeric_le ..) (minor_le hc)⟩

theorem Optimal.three_grid (hs : Optimal a s) (hz : Function.Injective z) :
    ∃ c : Fin m → Fin 3, numeric a s (z ∘ c) = rank a (Support.all m) ∧
      ∀ i, s i = true → z (c i) ≠ 0 := by
  obtain ⟨c,hc⟩ := Pencil.three_grid a s hz
  refine ⟨c,hc.trans hs.1,?_⟩
  exact hs.nonzero (RingHom.id K) (z ∘ c) hc

theorem masked_all (a : Data n p m K) (s : Support m) (x : Fin m → K) :
    atPoint a (Support.all m) (masked s x) = atPoint a s x := by
  ext i j : 1
  simp [atPoint,masked,Support.all,ite_mul]

theorem Optimal.ground_point (hs : Optimal a s) (hz : Function.Injective z) :
    ∃ x : Fin m → K, numeric a (Support.all m) x = rank a (Support.all m) ∧
      (∀ i, x i ≠ 0 ↔ s i = true) ∧ (∀ i, s i = true → x i ∈ Set.range z) := by
  obtain ⟨c,hc,hn⟩ := hs.three_grid hz
  refine ⟨masked s (z ∘ c),?_,?_,?_⟩
  · rwa [numeric,masked_all]
  · intro i
    cases hi : s i
    · simp [masked,hi]
    · simp [masked,hi,hn i hi]
  intro i hi
  exact ⟨c i,by simp [masked,hi]⟩

/-- For a deletion-minimal support any two distinct nonzero values suffice
on that support, with zero placed on every omitted coordinate. -/
theorem Optimal.two_values (hs : Optimal a s) {u v : K} (hu : u ≠ 0)
    (hv : v ≠ 0) (hne : u ≠ v) :
    ∃ x : Fin m → K, numeric a (Support.all m) x = rank a (Support.all m) ∧
      (∀ i, s i = false → x i = 0) ∧ (∀ i, s i = true → x i = u ∨ x i = v) := by
  let y : Fin 3 → K := ![0,u,v]
  have hy : Function.Injective y := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [y,hu,hv,hne,Ne.symm hu,Ne.symm hv,Ne.symm hne]
  obtain ⟨x,hx,hn,ht⟩ := hs.ground_point hy
  refine ⟨x,hx,fun i hi => not_not.mp (fun h => by simpa [hi] using (hn i).mp h),?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := ht i hi
  have hm := (hn i).mpr hi
  rw [← hj] at hm ⊢
  fin_cases j <;> simp_all [y]

end Rank2.Pencil
