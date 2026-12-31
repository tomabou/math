import Rank2.OnlineStrips.Piece
import Rank2.UniformForest.BalancedGroup

/-! Assemble all frames in a balanced product. The execution has
one group update per active root and does not construct a vault of
source continuations. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

open Frame
variable [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    [Address I] [Address T] [Listing T] [Numbered T] [Ranked T]
    {r : Renovate Y Z e q} {l : Stands A Y e} {y : Bank A I (Line m)}
    {u : Bank A (I ⊕ T) (Line m)}

variable [Listing I]

namespace Delivery
variable (g : Delivery r l y u c b)

@[macro_inline] def prepared
    (d : Balanced.Layout Ref.idx (Renovate.order Z))
    (hf : Listing.fee I ≤ 32) (hT : Listing.fee T ≤ 4) :
    FF' (r.applyAll l y u) (Group.value (e:=Sum.elim e q) A) (turns m c+1)
      (Balanced.fee (cost m (Fintype.card (I ⊕ T))) m) :=
  Balanced.buildRun (f:=piece r l y u) (γ:=fun _ => id)
    d (Roots.length_le Z) (fun j => access g j hf hT)

def groupFee (m n : ℕ) := Balanced.fee (cost m n) m + 2*limit m*(m+1)+1

@[macro_inline] def grouped
    (hf : Listing.fee I ≤ 32) (hT : Listing.fee T ≤ 4) :
    FF' (r.applyAll l y u) (Group.value (e:=Sum.elim e q) A) (turns m c+1)
      (groupFee m (Fintype.card (I ⊕ T))) := by

  have ht : (Roots.build g.now).work ≤ 2*limit m*(m+1)*16384 :=
    (Roots.cost g.now).1.trans (by
      rw [show 2*limit m*(m+1)*16384 = 32768*limit m*(m+1) by ring]
      gcongr;exact (by decide : 22000 ≤ 32768))
  exact preload (P:=fun _ => True) (fun _ => Roots.build g.now) trivial ht (Roots.cost g.now).2
    (fun a _ => g.prepared (Roots.book g.now a) hf hT)

end Delivery
end Rank2.OnlineStrips
