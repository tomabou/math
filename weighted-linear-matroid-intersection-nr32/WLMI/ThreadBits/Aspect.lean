import WLMI.ThreadBits.Sandwich
import WLMI.ThreadBits.Visits
import WLMI.Height.Instances

/-! # The two aspect ratios of the low-rank to dense conversion -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

namespace Materialize

def PanelsReady (C : Machine K) (O : Origin K l r) (j : ℕ) (P : MM.Product K n n r t) :=
  ∀ A : Skin.Pack K n r, O.wide A → Product.Charged C j P A.1 A.2.1

theorem multiply (F : Tiers.Sharp) (hn : 0 < n) (hr : 0 < r)
    (hu : n ≤ u^22) (hw : r ≤ u^22) (A : Skin.Pack K n r)
    (ha : Table C.g A.2.1 b) :
    Product.Charged C (Product.fee C F.rule n b) (Skin.Local.product F hn hr hu hw) A.1 A.2.1 := by
  unfold Skin.Local.product
  split
  · exact Product.sandwich C (a:=1000) (d:=251) F (by decide) hn ‹n ≤ r› (.inr ha)
  · apply Product.pad C le_rfl le_rfl (le_of_not_ge ‹¬ n ≤ r›)
    exact Product.scheme C (a:=1000) (d:=251) F (by decide) (2*n) hn (by omega)
      (.inr (ha.resize _ _))

end Materialize
end WLMI.ThreadBits
