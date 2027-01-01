import WLMI.ThreadBits.Equipment

/-! # Branch-independent scalar checks for saving and reopening low-rank charts -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}
variable {T : Split.Tools K n r l P k J g t b}

namespace Equipped

theorem record (h : Equipped C O j i T) (L : Laws C) (x : V) :
    C.safe j (tree (Split.recordForCode (n:=n) (r:=r) (l:=l) (K:=K) P).program) x := by
  apply C.pair (C.free rfl)
  apply C.seq (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  exact C.pair (C.seq (C.free rfl) (L.lift_price _ h.error))
    (C.seq (C.free rfl) (L.lift_price _ h.margin))

theorem last (h : Equipped C O j i T) (L : Laws C) (x : V) :
    C.safe j (tree (Split.lastCodeD T).program) x := by
  apply C.pair
  · exact C.seq (C.free rfl) (h.record L _)
  · exact C.seq (C.free rfl) (C.free (h.combine _))

theorem again (h : Equipped C O j i T) (L : Laws C) (x : V) :
    C.safe j (tree (Split.againCode T).program) x := by
  apply C.seq (C.pair (C.free rfl) (C.seq (C.free rfl) (C.free (h.combine _))))
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  exact C.pair (C.seq (C.free rfl) (h.record L _)) (C.seq (C.free rfl) (h.record L _))

end Equipped
end WLMI.ThreadBits
