import WLMI.ThreadBits.DenseCycles
import WLMI.ThreadBits.PlotDense

/-! # The costed dense solver inherits the scalar certificate -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

open Twin (world)
variable {U B E v : ℕ}

theorem dCombine (L : Laws C) (T : ∀ o : Twin.World, Glass o.El n t) (eT : coherent% T)
    (hj : n+n ≤ 2^J) (p : Flag.Opening n l P k a b c)
    (q : Flag.Closing n l P k J U u v m B E)
    (h : GlassReady C O j (T (world K))) (hi : n+n ≤ 2^i)
    (hp : DenseOpening C O j (p.program (world K)))
    (hq : DenseClosing C O j i (q.program (world K))) :
    SolvedDense C O j i ((Flag.combine T eT hj p q).program (world K)) :=
  h.cycles L (eT (world K) (world K) C.link) (p.joint (world K) (world K) C.link)
    (q.joint (world K) (world K) C.link) hp hq hi (rounds n J k)

end WLMI.ThreadBits
