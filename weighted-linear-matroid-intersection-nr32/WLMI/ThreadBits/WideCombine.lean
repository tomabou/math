import WLMI.ThreadBits.WideCycles

/-! # The costed factored solver inherits the scalar certificate -/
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
variable {w f z v : ℕ}

theorem wCombine (L : Laws C) (T : ∀ o : Twin.World, Split.Tools o.El n r l P k J g t b)
    (eT : coherent% T) (hj : n+n ≤ 2^J)
    (p : Split.CutBound n r l P none (min n (k*Ball.quota J)) u d c)
    (z₀ : Split.CallBound n r l P (some g) a z e)
    (q : Split.Adaptive n r l P g m w v f)
    (h : Equipped C O j i (T (world K)))
    (ap : O.wCut (p.program (world K))) (aq : O.wCut (q.program (world K)))
    (hp : SendWide C O j (p.program (world K)))
    (hz : Wide C O j (z₀.program (world K)))
    (hq : SendWide C O j (q.program (world K))) :
    SolvedWide C O j i ((Split.combine T eT hj p z₀ q).program (world K)) :=
  h.cycles L (eT (world K) (world K) C.link) (p.joint (world K) (world K) C.link)
    (z₀.joint (world K) (world K) C.link) (q.joint (world K) (world K) C.link)
    ap aq hp hz hq (rounds n J k)

end WLMI.ThreadBits
