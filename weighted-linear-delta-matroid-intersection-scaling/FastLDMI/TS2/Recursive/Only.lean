import FastLDMI.TS2.Recursive.Begin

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

theorem Legal.alternating (w : Legal B) : Alt (seed B) :=
  ⟨fun _ => (Reduction.Padding.alt_attach w.alt).diag _,
    fun _ _ => (Reduction.Padding.alt_attach w.alt).skew _ _⟩

theorem isolated (B : PairTable i K) : FastLDMI.First.isolated (seed B) := fun _ _ => rfl

theorem Legal.only (w : Legal B) (d : Finset (Fin i)) :
    Complete (seed B) d ↔ d = univ := by
  have h : Reg (Reduction.Padding.attach B)
      ((axes univ d).image (Initial.relabel (halves i))) ↔ Complete (seed B) d :=
    reg_image (Initial.inj _) (fun _ _ _ _ => rfl)
  rw [← h, Initial.axes_image]
  change Reg (Reduction.Padding.attach B) (univ.disjSum (d.disjSum d)) ↔ _
  rw [Reduction.Padding.regular_attach w.alt _ _ (subset_univ _),
    show univ \ d.disjSum d = (univ \ d).disjSum (univ \ d) by
      ext a;cases a <;> simp]
  constructor
  · intro r
    exact eq_univ_of_forall fun j => by
      by_contra m
      exact notMem_empty j ((w.none _ r) ▸ (mem_sdiff.mpr ⟨mem_univ _,m⟩))
  intro e
  rw [e,sdiff_self,show (⊥ : Finset (Fin i)).disjSum ⊥ = (∅ : Finset (Labels i)) by
    ext a;cases a <;> simp]
  exact reg_empty _

end Recursive

end
end FastLDMI.TS2
