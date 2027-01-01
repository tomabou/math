import WLMI.SetupHeight.Review
import WLMI.SetupHeight.TallFinish
import WLMI.ProductBits.TraceWide

/-! # Rechecking any labels with the actual square-family circuits -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace WLMI.Setup
open Twin History Height ProductBits TallBits
variable {r n k s b : ℕ}

theorem review_bound (Q : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    {A : Tab ℚ r n} (h : Table rational (Matrix.of A) b)
    (hs : r ≤ s) (hb : b ≤ s) (hk : overhead Q * s^4 ≤ k) :
    ReviewSites k (Gauss.fast (K:=ℚ) (a:=2) (d:=1) Q (by decide) hr le_rfl le_rfl)
      (MM.wide Q hr hn) A := by
  have hp : 0 < s := by omega
  constructor
  · exact (Twin.Proofs.WLMI.Gauss.fast eqQ (r:=r) (m:=r) (n:=r)
      (a:=2) (d:=1) Q (by decide) hr le_rfl le_rfl).choose
  · intro a
    have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) s
    exact (GaussBits.fast (a:=2) (d:=1) Q (by decide) hr le_rfl le_rfl
      (X:=Fast.dress A a) (PivotBits.Solver.dress h a)).mono
      ((GaussBits.price_le (a:=2) (d:=1) Q (by omega) (by omega) hp).trans hk)
  · intro a
    have h₄ := Nat.le_self_pow (by decide : 4 ≠ 0) s
    exact PivotBits.TraceCheck.OK.mono
      (Ordinary.wide Q hr hn (X:=(Gauss.fast (a:=2) (d:=1) Q (by decide) hr le_rfl le_rfl).inv
        (Fast.dress A a)) (Y:=A) (u:=b) (.inr h))
      ((GaussBits.fee_le (a:=2) (d:=1) Q (by omega) (by omega) hp).trans hk)

end WLMI.Setup
