import WLMI.NumberHeight.Plan
import WLMI.NumberHeight.Arrange

/-! # Joining validation, input placement, the field products, and collection -/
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

macro "expand_product" : tactic => `(tactic|
  simp only [leftCode,rightCode,id,Build.limit,placeB,undoB,denseB,amplifyB,togetherB,
    exposedB,turnB,bookB,mulC,Build.natural,Build.proj₁,Build.proj₂,Build.pair,
    Build.seq,Build.atom,tree,Twin.instruction])

macro "split_product " c:ident : tactic => `(tactic|
  repeat' first
    | with_reducible apply Machine.seq $c
    | with_reducible apply Machine.pair $c
    | exact Machine.free $c rfl)

macro "read_product " c:ident : tactic => `(tactic|
  simp only [state,recipeCode,Machine.out_pair $c,Machine.out_seq $c,Machine.out_fst $c,
    Machine.out_snd $c,Machine.out_copy $c,Value.fst,Value.snd,out_index,out_val,
    out_one,out_mul,place_out,turned_out,book_out,amplify_out,dense_out,
    together_out,exposed_out])

variable (D : Numbers C) (B : Plan C hn P m n w z₀ d R i j a b c k v) (hp : 0 < P)
include D B

theorem left (X : Tab K m n) (Y : Tab K n w) (hy : Table C.g (Matrix.of Y) c) :
    C.safe k (tree (leftCode (K:=K) (m:=m) (n:=n) (w:=w) hn hp z₀ d R).program)
      (state C v i j X Y) := by
  expand_product
  split_product C
  all_goals read_product C
  all_goals first
    | exact product_index D.laws (B.shape.extend B.I) j
    | exact locate D B.shape B.room B.X B.Y B.edge B.IJ B.J X
    | exact locate D B.shape B.room B.Y B.Z B.edge B.J (Nat.one_le_pow _ _ (by decide)) Y
    | exact amplify_safe D.laws hn hp R B.ok.height (B.shape.extend B.edge)
        B.ok.space (B.shape.extend B.room) _ _ B.book
    | exact dense_safe D hn hp B.ok.height (B.shape.extend B.edge)
        B.ok.holds_j (B.shape.extend B.room) _ _ B.first
    | exact together_safe D.laws hp (B.shape.extend B.I) (B.shape.extend B.J)
        B.pos _ _ (B.vector hp hy)
    | exact dense_safe D hn hp B.ok.height (B.shape.extend B.edge)
        B.ok.holds_i (B.shape.extend B.room) (Power.turn v.2.2.2) _ (fun s t => B.second t s)
    | exact collect D B.shape hp B.rows B.thin B.X B.Z B.edge B.I (Nat.one_le_pow _ _ (by decide)) _

end WLMI.ThreadBits.Indexing
