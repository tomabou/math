import FastLDMI.TS2.Recursive.History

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

/-- The bottom-right block of the inverse, specified via equations. -/
def Extracts (A : Mat (Axes T (Fin i)) K) (B : PairTable i K) : Prop :=
  ∀ j z, mv A z = LDMI.basis (inr j) → ∀ k, z (inr k) = B k j

theorem extract (w : Reached A y) (b : Extracts A B) :
    Matrix.submatrix y.chart.mat (inr : Labels i → Space i) inr = B := by
  have p := w.anchor.2.symm w.anchor.1 w.alt
  rw [w.endstate,sdiff_empty,w.all,show axes (univ : Finset (Nodes i)) (univ : Finset (Fin i))
      = univ by ext x;rcases x with _|(_|_) <;> simp] at p
  have h (x z : Space i → K) : swapOn univ x z = z := by ext; simp [swapOn]
  ext j k
  have t := p (LDMI.basis (inr k))
  rw [h,h] at t
  simpa using b _ _ t j

theorem rename {A : Mat (Axes T (Fin i)) K} (p : Extracts A B) (e : U ≃ T) :
    Extracts (fun i j => A (Initial.relabel e i) (Initial.relabel e j)) B := by
  intro j x h k
  let u := Equiv.sumCongr e (Equiv.refl (Labels i))
  have w : mv A (x ∘ u.symm) = LDMI.basis (inr j) := by
    funext a
    obtain ⟨b,rfl⟩ := u.surjective a
    unfold mv
    rw [← u.sum_comp,show LDMI.basis (inr j) (u b) = (LDMI.basis (inr j) b : K) by
      cases b <;> simp [u,LDMI.basis]]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact congrFun h b
  exact p _ _ w k

end Recursive

end
end FastLDMI.TS2
