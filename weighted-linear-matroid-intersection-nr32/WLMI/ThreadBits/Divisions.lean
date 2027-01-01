import WLMI.ThreadBits.ProposeDense

/-! # Powers of two in the precision search -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

namespace Plan

theorem stop (L : Laws C) (hd : D ≤ j) (x : V) :
    C.safe j (tree (Flag.lastCode (K:=K) (n:=n) D).program) x := by
  apply C.branch
  · exact C.seq (C.pair (L.lower _ D hd (C.free rfl)) (C.free rfl)) (C.free rfl)
  · exact C.free rfl
  · exact C.pair (C.free rfl) (C.pair (C.free rfl) (L.lower _ D hd (C.free rfl)))

theorem next (L : Laws C) (hd : D ≤ j) (x : V) :
    C.safe j (tree (Flag.nextCode (K:=K) (n:=n) D).program) x := by
  iterate 4 apply C.pair (C.free rfl)
  exact L.lower _ D hd (C.free rfl)

theorem use (L : Laws C) (hd : D ≤ j) {f : Plot n → Target n} (A : Build K f t)
    (ha : ∀ y, C.safe j (tree A.program) y) (x : V) :
    C.safe j (tree (Flag.useFitCode D A).program) x := by
  apply C.branch
  · exact C.seq (C.pair (C.free rfl) (L.lower _ D hd (C.free rfl))) (C.free rfl)
  · exact C.pair (C.free rfl) (C.pair (C.free rfl) (L.lower _ D hd (C.free rfl)))
  · exact C.seq (C.seq (C.free rfl) (next L hd _)) (ha _)

end Plan
end WLMI.ThreadBits
