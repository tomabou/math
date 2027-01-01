import FastLDMI.TS2.Virtual.Clear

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

namespace Bundle
variable (d : Bundle R E u) (c : Chain R S i)
include d c

theorem finish (z : Supp (pairs R S) x) (p : Equation R E S f x a 0)
    (h : ∀ j ∈ S, side R u x j = 0) (v : x i = 0) : x = 0 ∧ a = 0 := by
  have e : ∀ j ∈ S, ∑ k ∈ S, x k * Trace.row E (R.target j) (some k) =
      a * E.c (R.target j) := by
    intro j q
    have r := p (R.target j) (mem_union_right _ (mem_image_of_mem R.target q))
    rw [zero_smul,add_zero,Pi.smul_apply,smul_eq_mul] at r
    change E.B (R.target j) ⬝ᵥ x = _ at r
    rw [d.part c z,sum_eq_zero (s:=S) (f:=fun k => side R u x k * E.B (R.target j) (R.target k))
      (fun k y => by simp [h k y]),add_zero] at r
    rw [←r]
    exact sum_congr rfl fun k y =>
      congrArg (x k * ·) (d.off _ (c.alive _ y) _ (c.alive _ q)).symm
  obtain ⟨l,m⟩ := c.left d.order e v
  refine ⟨?_,m⟩
  ext j
  by_cases t : j ∈ pairs R S
  · rcases mem_union.mp t with p|p
    · exact l _ p
    obtain ⟨k,q,rfl⟩ := mem_image.mp p
    simpa [side,l k q] using h k q
  exact z _ t

theorem kernel (n : f ⬝ᵥ axis R u i ≠ 0)
    (w : ∀ j ∈ S, j ≠ i → f ⬝ᵥ axis R u j = 0) : KernelTest E.B (pairs R S) E.c f := by
  intro x a b z r k p
  have h := d.clear c z p r w
  have e := d.charge c z p h n
  subst b
  obtain ⟨u,v⟩ := d.finish c z p h (d.vanish c z h k n w)
  exact ⟨u,v,rfl⟩

omit c in
theorem reach (p : R.on i) (n : f ⬝ᵥ axis R u i ≠ 0) :
    Star.Pass E.hub E.B E.c f := by
  classical
  obtain ⟨j,w,t⟩ := exists_min_image
    (univ.filter fun j => R.on j ∧ f ⬝ᵥ axis R u j ≠ 0) R.stamp
    ⟨i,mem_filter.mpr ⟨mem_univ _,p,n⟩⟩
  obtain ⟨_,m,y⟩ := mem_filter.mp w
  obtain ⟨S,c⟩ := chain d.order m
  obtain ⟨T,g,r⟩ := c.legs d.order
  apply (Port.pass_iff ..).mpr
  refine ⟨T,g,?_⟩
  rw [r]
  apply d.kernel c y
  intro k z e
  by_contra u'
  exact (c.locate d.order z e).not_ge
    (t k (mem_filter.mpr ⟨mem_univ _,c.alive _ z,u'⟩))

end Bundle

end Virtual

end
end FastLDMI.TS2
