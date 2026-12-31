import Rank2.Internal.Price

/-! Cost-preserving deterministic address order for sums over dense wire axes. -/
set_option autoImplicit false
namespace Rank2.Internal.Cost
open Online Merge.Formula

theorem orderedSum {A : Wire} {I K : Type} [Field K] [DecidableEq K]
    {x : A K} {w h : ℕ} {g : Gauge K} [Fintype I] [Numbered I]
    {f : I → Code A Scalar} {a : I → K} (hf : ∀ i, Cost g (f i) x (a i) w h) :
    Cost g (.sumList f (indices I)) x (∑ i, a i)
      (Fintype.card I*(w+1)+1) (Fintype.card I*(h+3)+2) := by
  have ht := sumList (indices I) hf
  rw [total, show (indices I).length = Fintype.card I by
    rw [indices,List.length_ofFn,Numbered.size_card]] at ht
  exact ht

end Rank2.Internal.Cost
