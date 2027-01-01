import FastLDMI.TS2.Recursive.Lift

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code
variable {i : ℕ} {K : Type} [Field K] {B G Q : PairTable i K}
    {A : ChartMat i K} {y : Face i K} {p q : Labels i}
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

structure Localized (G : PairTable i K) : Prop where
  unit : IsUnit G.det
  border : ∀ j : Fin i, Borderless (fun k => index k = j) G

namespace Localized

theorem diagonal (a : Localized G) (p q : Labels i) (h : index p ≠ index q) : G p q = 0 := by
  by_contra n
  exact h ((a.border (index q) n).mpr rfl)

theorem mul (g : Localized G) (q : Localized Q) : Localized (G*Q) := by
  exact ⟨by rw [det_mul]; exact g.unit.mul q.unit,fun j => (g.border j).mul (q.border j)⟩

theorem inv (a : Localized G) : Localized G⁻¹ :=
  ⟨isUnit_nonsing_inv_det _ a.unit,fun j => (a.border j).inv⟩

theorem transpose (a : Localized G) : Localized Gᵀ :=
  ⟨by rw [det_transpose]; exact a.unit,fun j _ _ n => (a.border j (show G _ _ ≠ 0 from n)).symm⟩

theorem one (i : ℕ) (K : Type) [Field K] : Localized (1 : PairTable i K) := by
  refine ⟨by simp,fun _ j k n => ?_⟩
  have e : j = k := by by_contra h; exact n (by simp [Matrix.one_apply,h])
  rw [e]

end Localized

theorem inner :
    Span (fun j => j ∈ axes (∅ : Finset (Nodes i)) (univ : Finset (Fin i)))
      (inr : Labels i → Space i) := by
  refine ⟨inr_injective,fun j => ?_,?_⟩
  · cases j <;> simp
  rintro (x|x) m
  · simp at m
  exact ⟨x,rfl⟩

theorem Link.factor {z : Canopy (Fin (rows i)) (Fin i) K} (e : Link y G z)
    (a : Alt y.chart.mat) (b : Matrix.submatrix y.chart.mat (inr : Labels i → Space i) inr = B) :
    Localized G ∧ Emits z.expanded (Table.inBasis G (-B)) := by
  obtain ⟨k,s,U,w,d,Z,u,rfl,rfl⟩ := e
  have m := (w.valid 0).unit u.alt
  constructor
  · refine ⟨(Harvest.intact w univ).unit inner m,?_⟩
    intro j x y0 n
    have p := Harvest.intact w {j} (show w.L 0 (inr x) (inr y0) ≠ 0 from n)
    rcases x with i|i <;> rcases y0 with a|a <;> simpa [index] using p
  have h : Cone.Lift (Harvest.finished d w Z).coeff (Harvest.lift d w) :=
    Harvest.lifted d w a
  have r : Matrix.of (Cone.pull (Harvest.finished d w Z).contact (Harvest.lift d w)) =
      (Harvest.transformed w 0).submatrix (inr : Labels i → Space i) inr :=
    Matrix.ext (Harvest.pulled d u)
  have t := transfer h
  rw [r,Harvest.transformed,(Harvest.intact w univ).sub_basis inner m] at t
  rw [← b]
  exact t

end Recursive

end
end FastLDMI.TS2
