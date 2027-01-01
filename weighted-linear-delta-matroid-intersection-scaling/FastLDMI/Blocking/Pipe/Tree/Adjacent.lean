import FastLDMI.Blocking.Pipe.Tree.PairedSlots

/-! Each marked ordinary label corresponds to one entire two-point fiber, and conversely. -/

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

theorem paired (u : Fin N) :
    u ∈ o.pairs U ↔ ∃ i ∈ U, u.val / 2 = (o.index i).val := by
  simp only [pairs,mem_union,mem_image]
  constructor
  · rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩) <;>
      exact ⟨i,h,by simp only [place];omega⟩
  rintro ⟨i,h,e⟩
  by_cases v : u.val%2=0
  · exact .inl ⟨i,h,Fin.ext (by simp only [place];omega)⟩
  exact .inr ⟨i,h,Fin.ext (by simp only [place];omega)⟩

@[simp] theorem all_pairs (u : Fin N) :
    u ∈ o.pairs univ ↔ u.val < 2*o.sizeI := by
  rw [o.paired]
  constructor
  · rintro ⟨i,_,e⟩
    have := (o.index i).isLt
    omega
  intro h
  exact ⟨o.index.symm ⟨u.val/2,by omega⟩,mem_univ _,by simp⟩

theorem whole (U : Finset I) : Whole anchor (o.pairs U) := by
  intro i h j e
  obtain ⟨a,q,t⟩ := (o.paired _).mp h
  simp only [anchor,Fin.ext_iff] at e
  exact (o.paired _).mpr ⟨a,q,by omega⟩

theorem term_mono (m : P ⊆ S) : o.terms P ⊆ o.terms S := image_mono _ m

theorem pair_mono (m : U ⊆ V) : o.pairs U ⊆ o.pairs V :=
  union_subset_union (image_mono _ m) (image_mono _ m)

theorem term_at (S : Finset T) (t : T) : o.place (inl t) ∈ o.terms S ↔ t ∈ S := by
  simp [terms,o.injective.eq_iff]

theorem pair_at (U : Finset I) (i : I) : o.place (inr (inl i)) ∈ o.pairs U ↔ i ∈ U := by
  simp [pairs,o.injective.eq_iff]

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
