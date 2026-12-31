import Rank2.Merge.Prepare
import Rank2.Auto.Emit
import Rank2.Online.Tab

/-! The two sources of an appended array are distinguished by a
single index comparison. There is no search over the array. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge
variable {n m k s c u r N M a b d : ℕ} {A : Wire}

@[macro_inline] def pasteEC {l : Code A (Point n)} {q : Code A (Point m)}
    (x : EC l c a) (y : EC q c b) (f : Fin k → Fin m)
    (hc : a+b+8 ≤ c) : EC (paste l q f) c 2 := by
  unfold paste
  refine EC.tab (a:=1) ?_ ?_
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (x.atIdx i (by omega)).control
    | right j =>
      rw [Fin.append_right]
      exact (y.atIdx (f j) (by omega)).control
  · have : Listing.fee (Fin (n+k)) = 1 := rfl
    omega

def cropEC (c u r : ℕ) (f : Fin k → Fin s) (hd : 128 ≤ d) :
    EC (crop c u r f) d 64 := by emit_ec

end Rank2.OnlineMerge
