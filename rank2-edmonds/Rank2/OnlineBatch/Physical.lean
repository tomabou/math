import Rank2.OnlineBatch.Guide

/-! The replacement column set and current group dictionary are
computed in one forward pass and are shared by later requests. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Districts
open Large Listing
variable {X T C U : Type} {l c : ℕ}
    [Fintype X] [Address X] [Listing X] [DecidableEq X] [Numbered X]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype T] [Address T] [Listing T] [DecidableEq T]

@[macro_inline] def guideBy (w : ℕ) (hw : w=l) (p : Districts X) (k : Keys X U l) (M : Signs X T C)
    (F : Flags C U) (W V : Finset T) (hu : 0 < Fintype.card U)
    (hc : 3*limit (Fintype.card X)+limit (Fintype.card (C × Bool))+
      2*fee X+2*fee C+3*fee U+fee T+128 ≤ c := by decide) :
    EF' (p.logical.guide k M.logical (Slots.view id F) W V) pairView c
      (9*fee X+2*fee C+2*fee U+3*fee T+92) := by
  subst l
  exact p.guide k M F W V hu hc

end Rank2.Online.Batch.Districts
