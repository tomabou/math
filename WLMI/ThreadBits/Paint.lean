import WLMI.ThreadBits.CorrectDense
import WLMI.ThreadBits.Sandwich

/-! # Painting a low-rank chart into a dense representation -/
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

theorem paint (x : Fin n → K) (hx : Letters C.g x j) (v : V) :
    C.safe j (tree (Split.paintCode (K:=K) (n:=n)).program) (.prod v (Start.field C x)) := by
  apply C.table
  intro a
  apply C.seq _ (C.free rfl)
  apply C.table
  intro p
  apply C.pair <;>
    apply C.seq (C.free rfl) <;>
    apply C.branch (C.free rfl) (C.free rfl) <;>
    apply C.seq _ (C.free rfl) <;>
    apply C.pair (C.free rfl) <;>
    apply C.times
  all_goals first | rfl | exact C.free rfl | (threadOut C; exact Dense.atLetter C hx p)

theorem view (P : MM.Product K n n r t) (A : Skin.Pack K n r)
    (hm : Product.Charged C j P A.1 A.2.1) (hx : Letters C.g A.2.2 i) (hi : i ≤ j) :
    C.safe j (tree (Split.viewCode P).program) ((Shape.pack C n r).repr A) := by
  apply C.seq
  · apply C.pair _ (C.free rfl)
    apply Runs.use _ _ hm
    apply Runs.plain
    · rfl
    · threadOut C; rfl
  · erw [C.out_pair,C.out_seq,C.out_seq,C.out_snd,C.out_snd]
    exact C.mono (paint _ hx _) hi

end Materialize
end WLMI.ThreadBits
