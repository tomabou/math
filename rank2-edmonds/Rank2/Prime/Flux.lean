import Rank2.Prime.Bilinear

/-! One scalar identity per inactive vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {v w y : Fin m → K} 

namespace Bilinear
open scoped Classical

def term (W : Cells m K) (v w : Fin m → K) (i j k : Fin m) :=
  first W i j k * w i * v j

theorem row (hv : Primal W x v) (hw : Dual W x w) (i k : Fin m) :
    H W i k * (w i * v k - v i * w k) = x k * (
      (∑ j, H W i k * (w i * P W k j * v j - w i * P W i j * v j)) +
      ∑ j, H W i k * (w j * R W j i * v i - w j * R W j k * v i)) := by
  have he := balance hv hw i
  have hm : ∑ j, w j * R W j k = ∑ j, R W j k * w j :=
    Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp_rw [mul_assoc (w i) (P W k _)]
  rw [←Finset.mul_sum,←Finset.sum_mul (f := fun j => w j * R W j k),hm]
  linear_combination H W i k * w i * hv k - H W i k * v i * hw k +
    H W i k * x k * he

theorem law (h : Standard W) (hv : Primal W x v) (hw : Dual W x w) (k : Fin m) :
    Flux W v w k = x k * ∑ i, ∑ j, term W v w i j k := by
  rw [Flux]
  simp_rw [row hv hw _ k]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_comm (f := fun i j => H W i k * (w j * R W j i * v i - w j * R W j k * v i)),
    ←Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term,first,h.swap j k]
  ring

theorem sum_flux (h : Standard W) (hs : Half W) (v w : Fin m → K) :
    ∑ i, ∑ j, w i * H W i j * v j =
      ∑ k, if Positive W k then 0 else Flux W v w k := by
  let t (i j : Fin m) := if Positive W j then 0 else w i * H W i j * v j
  let u (i j : Fin m) := if Positive W j then 0 else v i * H W i j * w j
  have he (i j) : w i * H W i j * v j = t i j - u j i := by
    by_cases e : Edge W i j
    · simp only [t,u,h.swap i j,hs.separated e]
      by_cases hj : Positive W j <;> simp [hj]
      ring
    · have hn : H W i j = 0 := not_not.mp e
      simp [t,u,hn,h.noEdge hn]
  simp_rw [he,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := t),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : Positive W k
  · simp [t,u,hk]
  rw [ite_eq_right hk,←Finset.sum_sub_distrib,Flux]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [t,u,ite_eq_right hk]
  ring

end Bilinear

end Rank2.Prime
