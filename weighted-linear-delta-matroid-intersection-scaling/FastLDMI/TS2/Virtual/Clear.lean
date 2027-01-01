import FastLDMI.TS2.Virtual.Axis

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Virtual

open Gliding Scan Polar.Port
open Star (unitVec unit_dot dot_unit)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {E : Scan.Data V K} {R : Trace V} {i j k h : V}
    {S T : Finset V} {u f g x : V → K} {a b : K}

def Equation (R : Trace V) (E : Scan.Data V K) (S : Finset V)
    (f x : V → K) (a b : K) :=
  ∀ j ∈ pairs R S, (E.B *ᵥ x) j = (a • E.c + b • f) j

namespace Bundle
variable (d : Bundle R E u) (c : Chain R S i)
include d c

theorem pivot (z : Supp (pairs R S) x) (p : Equation R E S f x a b) (v : j ∈ S) :
    (∑ k ∈ S, side R u x k * Trace.row E (R.target k) (some j)) =
      -(b * (f ⬝ᵥ axis R u j)) := by
  rw [← d.rhs c z v,dotProduct_comm,Star.alternate d.proper.alt,dotProduct_comm]
  have y : (E.B *ᵥ x) ⬝ᵥ axis R u j = (a • E.c + b • f) ⬝ᵥ axis R u j := by
    rw [project,project,p j (mem_union_left _ v),
      p _ (mem_union_right _ (mem_image_of_mem _ v))]
  rw [y,add_dotProduct,smul_dotProduct,smul_dotProduct,d.source _ (c.alive _ v),
    smul_zero,zero_add,smul_eq_mul]

theorem clear (z : Supp (pairs R S) x) (p : Equation R E S f x a b)
    (r : E.c ⬝ᵥ x = 0)
    (w : ∀ j ∈ S, j ≠ i → f ⬝ᵥ axis R u j = 0) :
    ∀ j ∈ S, side R u x j = 0 := by
  apply c.right d.order
  intro j v
  cases e : R.via j with
  | none => exact d.lhs c z r
  | some k =>
    have m := c.via _ v _ e
    have t := c.via_older d.order v m e
    have n : k ≠ i := by rintro rfl;exact t.not_ge (c.latest _ v)
    rw [d.pivot c z p m,w k m n,mul_zero,neg_zero]

theorem charge (z : Supp (pairs R S) x) (p : Equation R E S f x a b)
    (h : ∀ j ∈ S, side R u x j = 0)
    (n : f ⬝ᵥ axis R u i ≠ 0) : b = 0 := by
  have e := d.pivot c z p c.tip
  rw [sum_eq_zero (fun j v => by rw [h j v,zero_mul])] at e
  exact (mul_eq_zero.mp (neg_eq_zero.mp e.symm)).resolve_right n

theorem vanish (z : Supp (pairs R S) x) (h : ∀ j ∈ S, side R u x j = 0)
    (v : f ⬝ᵥ x = 0) (n : f ⬝ᵥ axis R u i ≠ 0)
    (w : ∀ j ∈ S, j ≠ i → f ⬝ᵥ axis R u j = 0) : x i = 0 := by
  rw [d.part c z,sum_eq_zero (s:=S) (f:=fun j => side R u x j * f (R.target j))
    (fun j p => by simp [h j p]),add_zero,sum_eq_single_of_mem i c.tip] at v
  · exact (mul_eq_zero.mp v).resolve_right n
  intro j p r
  rw [w _ p r,mul_zero]

end Bundle

end Virtual

end
end FastLDMI.TS2
