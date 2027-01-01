import FastLDMI.Blocking.Pipe.Tree.Adjacent

/-! A single coordinate per ordinary label suffices to decode a whole support. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Sum
namespace Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] {N k C G L p q m n r t i j w a b : ℕ}
  {A : Mat (Axes T I) K} {live S P : Finset T} {U V : Finset I}
  {F H R : Finset (Fin N)} {u v : Fin N} {tt : Axis T} {ll : Axis I}
  {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}

namespace Board
variable (o : Board T I N)

def restoreT (F : Finset (Fin N)) := univ.filter fun i => o.place (inl i) ∈ F
def restoreI (F : Finset (Fin N)) := univ.filter fun i => o.place (inr (inl i)) ∈ F

theorem pull_term (e : F ⊆ o.terms S) : o.terms (o.restoreT F) = F ∧ o.restoreT F ⊆ S := by
  constructor
  · apply Subset.antisymm
    · intro i h
      obtain ⟨_,v,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp v).2
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (e h)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  exact fun _ h => (o.term_at S _).mp (e (mem_filter.mp h).2)

theorem pull_pair (e : H ⊆ o.pairs univ) (h : Whole anchor H) :
    o.pairs (o.restoreI H) = H := by
  apply Subset.antisymm
  · intro j m
    obtain ⟨i,t,w⟩ := (o.paired _).mp m
    exact h _ (mem_filter.mp t).2 _ (Fin.ext (by simp only [anchor,place];omega))
  intro j m
  obtain ⟨i,t,w⟩ := (o.paired _).mp (e m)
  exact (o.paired _).mpr ⟨i,mem_filter.mpr
    ⟨t,h _ m _ (Fin.ext (by simp only [anchor,place];omega))⟩,w⟩

theorem decoded (S : Finset T) (U : Finset I) :
    o.restoreT (o.terms S ∪ o.pairs U) = S ∧ o.restoreI (o.terms S ∪ o.pairs U) = U := by
  constructor <;> ext <;> simp [restoreT,restoreI,terms,pairs,o.injective.eq_iff]

theorem term_eq (e : o.terms S = o.terms P) : S = P := by
  ext i;rw [← o.term_at S i,e,o.term_at]
  
theorem pair_eq (e : o.pairs U = o.pairs V) : U = V := by
  ext i;rw [← o.pair_at U i,e,o.pair_at]

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
