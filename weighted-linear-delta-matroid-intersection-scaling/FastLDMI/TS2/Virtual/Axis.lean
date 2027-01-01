import FastLDMI.TS2.Virtual.Pairs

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

def axis (R : Trace V) (u : V → K) (i : V) : V → K :=
  unitVec K i - u i • unitVec K (R.target i)

def side (R : Trace V) (u x : V → K) (i : V) :=
  x (R.target i) + x i * u i

theorem project (R : Trace V) (u f : V → K) (i : V) :
    f ⬝ᵥ axis R u i = f i - u i * f (R.target i) := by
  rw [axis,dotProduct_sub,dotProduct_smul,dot_unit,dot_unit,smul_eq_mul]

structure Bundle (R : Trace V) (E : Scan.Data V K) (u : V → K) : Prop where
  order : R.Ordered E
  proper : Scan.Proper E
  source : ∀ i, R.on i → E.c ⬝ᵥ axis R u i = 0
  on : ∀ i, R.on i → ∀ j, R.on j → (E.B *ᵥ axis R u i) ⬝ᵥ axis R u j = 0
  off : ∀ i, R.on i → ∀ j, R.on j →
    (E.B *ᵥ axis R u i) (R.target j) = Trace.row E (R.target j) (some i)

namespace Bundle
variable (d : Bundle R E u) (c : Chain R S i)
include c d

theorem part (z : Supp (pairs R S) x) (f : V → K) :
    f ⬝ᵥ x = (∑ j ∈ S, x j * (f ⬝ᵥ axis R u j)) +
      ∑ j ∈ S, side R u x j * f (R.target j) := by
  have e : Set.InjOn R.target (↑S) := fun _ p _ q y => c.target d.order p q y
  rw [dotProduct,← sum_subset (subset_univ (pairs R S)),pairs,sum_union (c.split d.order),
    sum_image e,←sum_add_distrib,←sum_add_distrib]
  · apply sum_congr rfl
    intro j _
    rw [project,side];ring
  intro j _ p
  rw [z _ p,mul_zero]

theorem rhs (z : Supp (pairs R S) x) (v : j ∈ S) :
    (E.B *ᵥ axis R u j) ⬝ᵥ x =
      ∑ k ∈ S, side R u x k * Trace.row E (R.target k) (some j) := by
  rw [d.part c z, sum_eq_zero (fun k p => by
      rw [d.on _ (c.alive _ v) _ (c.alive _ p),mul_zero]),zero_add]
  exact sum_congr rfl fun k p => congrArg (_ * ·) (d.off _ (c.alive _ v) _ (c.alive _ p))

theorem lhs (z : Supp (pairs R S) x) (e : E.c ⬝ᵥ x = 0) :
    ∑ k ∈ S, side R u x k * Trace.row E (R.target k) none = 0 := by
  rw [d.part c z, sum_eq_zero (fun k p => by
      rw [d.source _ (c.alive _ p),mul_zero]),zero_add] at e
  exact e

end Bundle

end Virtual

end
end FastLDMI.TS2
