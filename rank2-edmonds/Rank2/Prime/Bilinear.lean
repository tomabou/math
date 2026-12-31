import Rank2.Prime.Half
import Rank2.Internal.PulseExtend

/-! A primal-dual identity for lower triangular off-site feedback. -/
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

def Primal (W : Cells m K) (x v : Fin m → K) :=
  ∀ i, v i = x i * (1 + ∑ j, P W i j * v j)

def Dual (W : Cells m K) (x w : Fin m → K) :=
  ∀ i, w i = x i * (1 + ∑ j, R W j i * w j)

def Forced (W : Cells m K) (x v y : Fin m → K) :=
  ∀ i, y i = x i * ∑ j, (H W i j * v j + R W i j * y j)

def Flux (W : Cells m K) (v w : Fin m → K) (k : Fin m) :=
  ∑ i, H W i k * (w i * v k - v i * w k)

theorem duality (hw : Dual W x w) (hy : Forced W x v y) :
    ∑ i, y i = ∑ i, ∑ j, w i * H W i j * v j := by
  have hc (i) : y i = (∑ j, w i * H W i j * v j) +
      (∑ j, w i * R W i j * y j) - ∑ j, w j * R W j i * y i := by
    have ht : y i * (1 + ∑ j, R W j i * w j) =
        w i * ∑ j, (H W i j * v j + R W i j * y j) := by
      rw [hw i,hy i]
      ring
    rw [Finset.sum_add_distrib,mul_add,mul_one] at ht
    simp_rw [mul_assoc (w i) (H W i _),mul_assoc (w i) (R W i _)]
    rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_mul]
    have hd : ∑ j, w j * R W j i = ∑ j, R W j i * w j :=
      Finset.sum_congr rfl (fun _ _ => mul_comm ..)
    rw [hd]
    linear_combination ht
  calc
    _ = ∑ i, ((∑ j, w i * H W i j * v j) + (∑ j, w i * R W i j * y j) -
          ∑ j, w j * R W j i * y i) := Finset.sum_congr rfl (fun i _ => hc i)
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
        Finset.sum_comm (f := fun i j => w j * R W j i * y i),add_sub_cancel_right]

theorem balance (hv : Primal W x v) (hw : Dual W x w) (i : Fin m) :
    w i - v i = (∑ j, w j * R W j i * v i) - ∑ j, w i * P W i j * v j := by
  have he : w i * (1+∑ j, P W i j * v j) = v i * (1+∑ j, R W j i * w j) := by
    rw [hw i,hv i]
    ring
  have hd : ∑ j, w j * R W j i = ∑ j, R W j i * w j :=
    Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  simp_rw [mul_assoc (w i) (P W i _)]
  rw [←Finset.mul_sum,←Finset.sum_mul,hd]
  linear_combination he

end Bilinear

end Rank2.Prime
