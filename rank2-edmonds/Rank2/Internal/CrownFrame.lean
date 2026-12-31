import Rank2.Internal.CrownContract
import Rank2.Prime.Four

/-! On a prime graph, a universal vertex and nonzero defects off the
graph permit direct use of the two colors. We retain the changes of
origin and the shears when relating a path to the four-point equation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Crown
open Rank2.Internal.Star
open Rank2.Prime (clean H P Q R Edge gap Far Full)

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K} {k i j p q : Fin m}

def leaf (W : Cells m K) (k : Fin m) := face (expand (table W k)) k
def E (W : Cells m K) (i j : Fin m) := W i j 1 0 ≠ 0

structure Chart (W : Cells m K) (k : Fin m) : Prop extends Center W k where
  offedge : Full (clean W)

namespace Chart

variable (hc : Chart W k)
include hc

theorem formula (hi : i ∈ leaves k) (hj : j ∈ leaves k) :
    W i j = fan W k i * leaf W k i j * (fan W k j).adjugate +
      Cut.src * f W k j + g W k i * Cut.snk := by
  rw [leaf,hc.spokes.hub.face hi hj,block_expand]
  exact hc.write hi hj

theorem raw (hi : i ∈ leaves k) (hj : j ∈ leaves k) :
    W i j 1 0 = W i k 1 0 * W j k 1 0 * leaf W k i j 1 0 := by
  have h := congrArg (fun A : Mat2 K => A 1 0) (hc.formula hi hj)
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] at h
  simp [fan,base,Matrix.adjugate_fin_two,
    Cut.src,Cut.snk] at h
  rw [h]; ring

theorem lhs (hi : i ∈ leaves k) (hj : j ∈ leaves k) :
    P (clean W) i j = W j k 1 1 + W j k 1 0 *
      (leaf W k i j 0 0 + W i k 0 0 * leaf W k i j 1 0) := by
  have h := congrArg (fun A : Mat2 K => A 0 0) (hc.formula hi hj)
  have ha := hc.down j
  change j ≠ k at hj
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] at h
  simp [fan,base,Matrix.adjugate_fin_two,
    Cut.src,Cut.snk,f,hj,Cut.line] at h
  unfold defect at ha
  rw [P,Rank2.Prime.clean_P,h]
  linear_combination -ha

theorem rhs (hi : i ∈ leaves k) (hj : j ∈ leaves k) :
    R (clean W) i j = W i k 1 1 + W i k 1 0 *
      (leaf W k i j 1 1 - W j k 0 0 * leaf W k i j 1 0) := by
  have h := congrArg (fun A : Mat2 K => A 1 1) (hc.formula hi hj)
  change i ≠ k at hi
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] at h
  simp [fan,base,Matrix.adjugate_fin_two,
    Cut.src,Cut.snk,g,hi,Cut.column] at h
  rw [R,Rank2.Prime.clean_K,h]; ring

theorem upper (hi : i ∈ leaves k) (hj : j ∈ leaves k) :
    Q (clean W) i j = (W i k 0 1 - W j k 0 1) +
      (leaf W k i j 0 1 + W i k 0 0 * leaf W k i j 1 1) -
       W j k 0 0 * (leaf W k i j 0 0 + W i k 0 0 * leaf W k i j 1 0) := by
  have h := congrArg (fun A : Mat2 K => A 0 1) (hc.formula hi hj)
  have ha := hc.off j
  change i ≠ k at hi
  change j ≠ k at hj
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] at h
  simp [fan,base,Matrix.adjugate_fin_two,
    Cut.src,Cut.snk,g,hi,Cut.column,f,hj,Cut.line] at h
  unfold skewDefect at ha
  rw [Q,Rank2.Prime.clean_Q,h]
  linear_combination ha

theorem red (hi : i ∈ leaves k) (hj : j ∈ leaves k) (e : E W i j) :
    Color (leaf W k) true i j := by
  intro he
  obtain ⟨x,hx⟩ := he.1
  apply e
  rw [hc.raw hi hj,hx]; simp

theorem blue (hi : i ∈ leaves k) (hj : j ∈ leaves k) (n : i ≠ j) (e : ¬E W i j) :
    Color (leaf W k) false i j := by
  have hf : Far (clean W) i j := ⟨n,by rw [H,Rank2.Prime.clean_H]; exact not_not.mp e⟩
  intro he
  change leaf W k j i = (leaf W k i j).adjugate at he
  apply hc.offedge hf
  rw [gap,hc.lhs hj hi,hc.rhs hi hj,he]
  simp [Matrix.adjugate_fin_two]; ring

theorem red_iff (h : Sound (leaf W k) (leaves k)) (hi : i ∈ leaves k) (hj : j ∈ leaves k) :
    Color (leaf W k) true i j ↔ E W i j := by
  refine ⟨fun e => ?_,hc.red hi hj⟩
  by_contra hn
  by_cases n : i = j
  · subst j
    exact e ⟨h.scalar i hi,h.scalar i hi⟩
  exact e.excludes (h.proper _ hi _ hj) (hc.blue hi hj n hn)

end Chart
end Rank2.Internal.Crown
