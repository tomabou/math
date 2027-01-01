import FastLDMI.Blocking.Pipe.Tree.Embed

/-! Clipping the requested goal to the physical size cannot suppress a feasible continuation. -/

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

theorem term_length : Fintype.card T = o.sizeT := by
  simpa using Fintype.card_congr o.terminal

theorem pair_length : Fintype.card I = o.sizeI := by
  simpa using Fintype.card_congr o.index

theorem all_size : (o.pairs univ).card = 2*o.sizeI := by
  rw [o.pair_card,card_univ,o.pair_length,two_mul]

theorem selected
    (h : Response anchor (o.pad A) (o.terms live) (o.pairs univ)
      (min G (o.num+1)) (o.terms S) (o.pairs U) k) :
    Arms.Query.Selected A live G S U k := by
  have b : S ⊆ live := fun i m => (o.term_at live i).mp (h.terminals ((o.term_at S i).mpr m))
  have w : S.card = 2*k := (o.term_card S).symm.trans h.count
  refine ⟨b,o.reg.mp h.reg,?_,w,h.ceiling.trans (min_le_left ..),?_⟩
  · intro V e c
    exact o.pair_eq (h.maximal _ (o.term_mono b) _ (o.pair_mono (subset_univ _)) Subset.rfl
      (o.pair_mono e) (o.whole _) (o.reg.mpr c) (.inr rfl)).2
  intro e t m y V l z
  have r := (card_le_univ S).trans_eq o.term_length
  have v : k < min G (o.num+1) := lt_min e (by unfold num;omega)
  exact o.term_eq (h.maximal _ (o.term_mono m) _ (o.pair_mono (subset_univ _))
    (o.term_mono y) (o.pair_mono l) (o.whole _) (o.reg.mpr z) (.inl v)).1

theorem decode_response
    (h : Response anchor (o.pad A) (o.terms live) (o.pairs univ) (min G (o.num+1)) F H k) :
    ∃ S U, F = o.terms S ∧ H = o.pairs U ∧ Arms.Query.Selected A live G S U k := by
  obtain ⟨v,b⟩ := o.pull_term h.terminals
  have e := o.pull_pair h.inside h.pairs
  exact ⟨_,_,v.symm,e.symm,o.selected (by rw [v,e];exact h)⟩

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
