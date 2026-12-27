import WLMI.NumberHeight.Formula
import WLMI.NumberHeight.Opposite
import WLMI.ThreadBits.OfferBase

/-! # The generator and the product execute consecutively on the very same input -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false
variable {H M S w z₀ x₀ y₀ : ℕ}
open ProductBits (RecipeHeight RecipeCells Entries mapCost)
variable {hn : 0 < N} {v : Recipe K N} {c : ℕ}

open NumberHeight (Size Fits Stored Contains)
open _root_.WLMI.Flag (Alphabet letter)
variable {s : Alphabet K l}

variable {F : Factory} {α : Weave.Good K l}

theorem products (D : Numbers C) (hp : 0 < P) (hl : 0 < l) (e : F.Qualified t d P m n w u hl)
    (B : Plan C (F.Npos t) P m n w (F.target t) d (F.depth t)
      (copies u m (F.find t hl α.val).1.1 d) (copies u n (F.find t hl α.val).1.2.1 d)
      a b c k (F.find t hl α.val))
    (hu : u ≤ 2^b)
    (h : C.safe k (tree (F.generator (K:=K) t hl).program) ((Shape.letters C l).repr α.val)) :
    Mixed.Ready C α c k (F.productLeft hp hl e) ∧ Mixed.Ready C α c k (F.productRight hp hl e) := by
  have start := arrange_ok D B.shape hu B.rows B.cols (F.find t hl α.val) B.X B.Y B.edge
  constructor
  · intro X Y _ hy
    apply C.seq
    · apply C.pair _ (C.free rfl)
      apply C.seq
      · apply C.seq (C.free rfl)
        threadOut C
        exact h
      · threadOut C
        rw [found]
        exact start
    · threadOut C
      rw [found,arrange_out]
      exact left D B hp X Y hy

  · intro X Y _ hy
    apply C.seq
    · apply C.pair _ (C.free rfl)
      apply C.seq
      · apply C.seq (C.free rfl)
        threadOut C
        exact h
      · threadOut C
        rw [found]
        exact start
    · threadOut C
      rw [found,arrange_out]
      exact right D B hp X Y hy


end WLMI.ThreadBits.Indexing
