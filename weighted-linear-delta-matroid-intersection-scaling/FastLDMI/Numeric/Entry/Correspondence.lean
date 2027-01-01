import FastLDMI.Numeric.Entry.Refinement

/-!
# Reading a realized forest at a completed digit

Only pairwise changes of basis, the sign identity of each leaf, and
the local canopy constraints have to be supplied by physical release.
The original chart certificate transports the completed family.
-/

open Finset LDMI Sum
open scoped symmDiff

namespace FastLDMI.Numeric.Entry.Canopy

open Scaling Dispatch

variable {T I V K : Type} [DecidableEq I] [DecidableEq V]
    [Fintype V] [Fintype I] [Fintype T] [Field K]
    {P : Canopy V I K} {x : Face T I K}

/-- At release all compulsory coordinates have been consumed. Only
their complement in the chart is relevant to the new matrix. -/
structure Represents (P : Canopy V I K) (x : Face T I K) : Prop extends P.Local where
  payment : ∀ i, pairSum P.q i = 2 * x.chart.fee i
  paired : ∃ D, Cone.Lift P.coeff D ∧ ∀ s : Finset I,
    Reg (Cone.pull P.contact D) (s.disjSum s) ↔ Reg x.chart.mat (axes ∅ s)

def leafMatrix (S : Chart T I K) : Mat (I ⊕ I) K :=
  fun i j => S.mat (inr i) (inr j)

omit [DecidableEq V] [Fintype V] in
theorem leaf_reg [DecidableEq T] (S : Chart T I K) (s : Finset I) :
    Reg (leafMatrix S) (s.disjSum s) ↔ Reg S.mat (axes ∅ s) := by
  have eq : axes (∅ : Finset T) s = (s.disjSum s).image inr := by
    ext x
    rcases x with _|(_|_) <;> simp [mem_image]
  rw [eq]
  exact (reg_image inr_injective (fun _ _ _ _ => rfl)).symm

theorem Represents.table [DecidableEq T] {A : Mat (Axes T I) K} {b : I → ℤ}
    {R : Tree T V} (h : P.Represents x) (ok : Valid A b R x) (done : x.chart.live = ∅) :
    P.ExitTable x.origin (twice b (fun i => (x.marks i).z)) (Complete A) := by
  refine ⟨h.toLocal,?_,?_⟩
  · funext i
    rw [h.payment,show x.chart.fee = _ from ok.signs]
    simp only [twice,marked,change]
    split <;> omega
  · obtain ⟨D,lift,e⟩ := h.paired
    refine ⟨D,lift,?_⟩
    intro s
    rw [e]
    have eq := ok.origin.2 ∅ s
    simpa [Chart.valid,done,Complete] using eq

end FastLDMI.Numeric.Entry.Canopy
