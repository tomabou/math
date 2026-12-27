import WLMI.ColorHeight.EnvelopeLong
import WLMI.ThreadBits.EpochMenu

/-! # All digit methods on the selected family of product formulas -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Height WLMI.Flag.Tiers
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}

theorem menuTrace (L : Laws C) : MenuTrace C := by
  intro n d k h l χ a j α W B hW hb T x hx hs
  exact (hW.run L T hb x hx hs).1

theorem uniform {i j r L u D : ℕ} {O : Origin K (samples L) r}
    {F : Sharp} {Z : Spine.Supply} {M : MM.Shapes} {S : MM.Square}
    {A : Menu.Stock (samples L) L (L^D)}
    (H : Machinery C S i) (R : Roots C O i) (hs : Flag.Distinct O.s)
    (available : Mixed.Stock C ⟨O.s,hs⟩ (stockFee F Z M S D i) u A)
    (ht : totalFee F Z M S D i u ≤ j) :
    LongTerms C O F Z M S D j i A :=
  compose (menuTrace H.laws) H R hs available ht

end WLMI.ThreadBits.Digits
