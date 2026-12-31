import Rank2.OnlineStrips.Patch

/-! The finite intervals created by the supplementary-column interface.
The delayed rank is bounded by the current block size; there is no
width assumption on a stand-alone numerical backend. -/
set_option autoImplicit false
namespace Rank2.OnlineStrips.Receipt
open Online Forest Forest.Epoch Forest.Epoch.Swing
variable {m n p : ℕ} {s : Lane m p} {e : Departure s}

/-- Terms correspond to the new pivot ordinal, the correction interval,
its second coordinate and their product, and the disjoint pivot sum. -/
theorem opening (j : Design m n p) (l : Thin.Choice (Line m))
    (he : s.delay+e.size ≤ j.block)
    (hr : Fintype.card (SpaceIndex s l) ≤ 2*m) :
    32 * (l.1+e.size+2+Fintype.card (Line e.size)+Fintype.card (SpaceIndex s l)+1)
      ≤ 512*(m+1) := by
  have h : j.block ≤ width m := j.terms.bound
  have ht : l.1 ≤ 2*m := by
    simp only [SpaceIndex,Fintype.card_sum,Fintype.card_fin] at hr
    omega
  unfold width at h
  simp only [Line,Fintype.card_prod,Fintype.card_fin] at hr ⊢
  omega

/-- The two line intervals at a nonempty group, including the factors. -/
theorem occupied (i : Fin m) :
    32 * (2*(m+2+Fintype.card (Line m))) ≤ 512*m := by
  have := i.isLt
  simp only [Line,Fintype.card_prod,Fintype.card_fin]
  omega

/-- In addition to the ordered enumeration, the filter pays for a
length scan over the full original interval. -/
theorem enumerate {I : Type} [Fintype I] [Address I] [Listing I] (p : I → Bool) :
    (OnlineCache.freshSet p).work =
      (Listing.make (I:=I) ()).work + 32*Fintype.card I+8 := by
  simp only [OnlineCache.freshSet,Run.step,Listing.length]

end Rank2.OnlineStrips.Receipt
