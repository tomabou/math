import Rank2.Auto.Sums
import Rank2.Internal.Price
import Rank2.Forest.Scalar

/-! Deterministic order for a scan, including the order of partial
sums for the rational height bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Online

variable {I K : Type} [Fintype I] [Address I] {A : Wire}
  [Field K] [DecidableEq K] {x : A K} {w h : ℕ} {g : Gauge K}

theorem Internal.Cost.fixedSum {f : I → Code A Scalar} {a : I → K}
    (hf : ∀ i, Cost g (f i) x (a i) w h) :
    Cost g (.fixedSum f) x (∑ i, a i) (Fintype.card I*(w+1)+1) (Fintype.card I*(h+3)+2) := by
  simpa only [Code.fixedSum,OnlineLocal.sum_ordered,length_ordered,Finset.card_univ] using
    sumList (ordered Finset.univ) hf

theorem Forest.Gives.fixedSum {f : I → Code A Scalar} {a : I → K}
    (hf : ∀ i, Gives g (f i) x (a i) w h) :
    Gives g (.fixedSum f) x (∑ i, a i) (Fintype.card I*(w+1)+1) (Fintype.card I*(h+3)+2) := by
  simpa only [Code.fixedSum,OnlineLocal.sum_ordered,length_ordered,Finset.card_univ] using
    sumList hf (ordered Finset.univ)

end Rank2
