import Rank2.Auto.Sums

/-! A common-denominator height bound in the actual summation order. -/
set_option autoImplicit false
namespace Rank2.Code
open Online
variable {ι K : Type} [Fintype ι] [Address ι] [Field K] [DecidableEq K]
    {g : Gauge K} {A : Wire} {x : A K} {w b : ℕ} {d : K}

theorem fixedSum_computes {f : ι → Code A Scalar} {u : ι → K}
    (hd : d ≠ 0) (hb : ValidScale g b d)
    (hf : ∀ i, Computes g (f i) x (u i) w d b) :
    Computes g (fixedSum f) x (∑ i, u i) ((w+1)*Fintype.card ι+1) d (b+Fintype.card ι) := by
  simpa only [fixedSum,OnlineLocal.sum_ordered,length_ordered,Finset.card_univ] using
    sumList_computes (ordered Finset.univ) hd hb hf

end Rank2.Code
