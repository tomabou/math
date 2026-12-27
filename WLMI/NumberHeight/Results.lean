import WLMI.NumberHeight.Dense
import WLMI.NumberHeight.Columns

/-! # Reading the output of each actual product subprogram -/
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

theorem place_out (C : Machine K) (P d a b h u v : ℕ) (X : Tab K m n) :
    C.out (tree (placeCode (K:=K) (m:=m) (n:=n) P d).program)
      (.prod (.nat a) (.prod (.nat b) (.prod (.nat h)
        (.prod (.nat u) (.prod (.nat v) (C.matrix X)))))) =
      values C (place P a b h u v d X) :=
  C.repr (p:=placeCode P d) (Twin.Proofs.WLMI.Design.Power.placeCode C.link P d)
    (a,b,h,u,v,X)

theorem dense_out (C : Machine K) (hn : 0 < N) (hp : 0 < P) (d H M : ℕ)
    (A : Tab K N N) (v : Vec K P) :
    C.out (tree (denseCode (K:=K) hn hp d).program)
      (.prod (.nat H) (.prod (.nat M) (.prod (C.matrix A) (values C v)))) =
      values C (dense hn hp H M d A v) :=
  C.repr (p:=denseCode hn hp d) (Twin.Proofs.WLMI.Design.Power.denseCode C.link hn hp d)
    (H,M,A,v)

theorem amplify_out (C : Machine K) (hn : 0 < N) (hp : 0 < P) (R d H M : ℕ)
    (A : Book K N) (v : Vec K P) :
    C.out (tree (amplifyCode (K:=K) hn hp R d).program)
      (.prod (.nat H) (.prod (.nat M) (.prod (album C A) (values C v)))) =
      values C (amplify hn hp H M R d A v) :=
  C.repr (p:=amplifyCode hn hp R d)
    (Twin.Proofs.WLMI.Design.Power.amplifyCode C.link hn hp R d) (H,M,A,v)

theorem together_out (C : Machine K) (hp : 0 < P) (i j : ℕ) (v w : Vec K P) :
    C.out (tree (togetherCode (K:=K) hp).program)
      (.prod (.nat i) (.prod (.nat j) (.prod (values C v) (values C w)))) =
      values C (togetherVec hp i j v w) :=
  C.repr (p:=togetherCode hp) (Twin.Proofs.WLMI.Design.Power.togetherCode C.link hp) (i,j,v,w)

theorem exposed_out (C : Machine K) (hp : 0 < P) (i j : ℕ) (v w : Vec K P) :
    C.out (tree (exposedCode (K:=K) hp).program)
      (.prod (.nat i) (.prod (.nat j) (.prod (values C v) (values C w)))) =
      values C (exposed hp i j v w) :=
  C.repr (p:=exposedCode hp) (Twin.Proofs.WLMI.Design.Power.exposedCode C.link hp) (i,j,v,w)

theorem turned_out (C : Machine K) (X : Tab K m n) :
    C.out (tree (turnCode (K:=K) (m:=m) (n:=n)).program) (C.matrix X) =
      C.matrix (Power.turn X) :=
  C.repr (p:=turnCode) (Twin.Proofs.WLMI.Design.Power.turnCode C.link) X

theorem book_out (C : Machine K) (hn : 0 < N) (R : ℕ) (A : Book K N) :
    C.out (tree (bookCode (K:=K) hn R).program) (album C A) = album C (turnBook hn R A) :=
  C.repr (p:=bookCode hn R) (Twin.Proofs.WLMI.Design.Power.bookCode C.link hn R) A

end WLMI.ThreadBits.Indexing
