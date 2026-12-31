import Rank2.OnlineInner.Dense
import Rank2.Internal.Sample

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Frag
variable {m d k L c a b : ℕ} {A B : Wire}


/-! The only dynamic uses occur on at most four sites. The explicit
permutation loops also charge every product and every test in these
constant-size leaves. -/

@[macro_inline] def detEC {I : Type} [Fintype I] [Numbered I] [DecidableEq I]
    {p : Form A I I} (e : ∀ i j, EC (p i j) permit a)
    (ha : a + 4 ≤ permit) : EC (determinant p) permit 0 := by
  emit_ec [e,@EC.totalOrd,@EC.productOrd]

@[macro_inline] def invEC {I : Type} [Fintype I] [Numbered I] [DecidableEq I]
    {p : Form A I I} (e : ∀ i j, EC (p i j) permit a) (i j : I)
    (ha : a + 8 ≤ permit) : EC (inverse p i j) permit 0 := by
  emit_ec [e,@detEC]

def acceptsEC (v : Fin m → Fin 6) : EC (accepts v) permit 0 := by
  emit_ec [@invEC,@detEC,@EC.totalOrd]

def searchSix (m : ℕ) : EC (Frag.choose m) permit 8 := by
  emit_ec [@acceptsEC,@EC.scan]

end Rank2.OnlineInner
