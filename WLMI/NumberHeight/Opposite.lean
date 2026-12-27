import WLMI.NumberHeight.Join

/-! # Reversed layers and the transposed second input -/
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

set_option maxHeartbeats 2200000

theorem right (D : Numbers C) (B : Plan C hn P m n w z₀ d R i j a b c k v)
    (hp : 0 < P) (X : Tab K m w) (Y : Tab K w n) (hy : Table C.g (Matrix.of Y) c) :
    C.safe k (tree (rightCode (K:=K) (m:=m) (n:=n) (w:=w) hn hp z₀ d R).program)
      (state C v i j X Y) := by
  expand_product
  split_product C
  all_goals read_product C
  all_goals first
    | exact product_index D.laws (B.shape.extend B.I) j
    | exact locate D B.shape B.room B.X B.Z B.edge B.I (Nat.one_le_pow _ _ (by decide)) X
    | exact locate D B.shape B.room B.Y B.Z B.edge B.J
        (Nat.one_le_pow _ _ (by decide)) (Power.turn Y)
    | exact amplify_safe D.laws hn hp R B.ok.height (B.shape.extend B.edge)
        B.ok.space (B.shape.extend B.room) (turnBook hn R v.2.1) _
          (fun r s t => B.book (addr hn (R-1-r.val)) t s)
    | exact dense_safe D hn hp B.ok.height (B.shape.extend B.edge)
        B.ok.holds_j (B.shape.extend B.room) _ _ B.first
    | exact exposed_safe D.laws hp (B.shape.extend B.I) (B.shape.extend B.J)
        _ _ (B.vector hp (ProductBits.turn_height hy))
    | exact dense_safe D hn hp B.ok.height (B.shape.extend B.edge)
        B.ok.holds_i (B.shape.extend B.room) _ _ B.second
    | exact collect D B.shape hp B.rows B.cols B.X B.Y B.edge B.IJ B.J _

end WLMI.ThreadBits.Indexing
