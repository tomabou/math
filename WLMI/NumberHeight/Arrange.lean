import WLMI.NumberHeight.Results
import WLMI.NumberHeight.Frame

/-! # Encoding the recipe and the shape chosen by the validated search -/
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

def recipeCode (C : Machine K) (v : Recipe K N) : V :=
  .prod (.prod (.nat v.1.1) (.prod (.nat v.1.2.1) (.nat v.1.2.2)))
    (.prod (album C v.2.1) (.prod (C.matrix v.2.2.1) (C.matrix v.2.2.2)))

def state (C : Machine K) (v : Recipe K N) (i j : ℕ)
    (X : Tab K m n) (Y : Tab K n w) : V :=
  .prod (.prod (.nat i) (.prod (.nat j) (recipeCode C v))) (.prod (C.matrix X) (C.matrix Y))

theorem arrange_out (C : Machine K) (d u m n : ℕ) (v : Recipe K N) :
    C.out (tree (arrangeCode (K:=K) (N:=N) d u m n).program) (recipeCode C v) =
      .prod (.nat (copies u m v.1.1 d)) (.prod (.nat (copies u n v.1.2.1 d)) (recipeCode C v)) :=
  C.repr (p:=arrangeCode d u m n) (Twin.Proofs.WLMI.Design.Power.arrangeCode C.link d u m n) v

theorem arrange_ok (D : Numbers C) (f : Frame b d k) (hu : u ≤ 2^b)
    (hm : m ≤ 2^b) (hn : n ≤ 2^b) (v : Recipe K N)
    (hx : v.1.1 ≤ 2^b) (hy : v.1.2.1 ≤ 2^b) (hh : v.1.2.2 ≤ 2^b) :
    C.safe k (tree (arrangeCode (K:=K) (N:=N) d u m n).program) (recipeCode C v) := by
  apply run D f.pos _ (config_fit K N hu hm hn f.count)
  · exact f.config
  · exact ((Clean.nat hx).prod ((Clean.nat hy).prod (Clean.nat hh))).prod
      ((Clean.array fun r => clean_table D _ (v.2.1 r)).prod
        ((clean_table D _ v.2.2.1).prod (clean_table D _ v.2.2.2)))

theorem out_mul (C : Machine K) (i j : ℕ) :
    C.out (.atom .nmul) (.prod (.nat i) (.nat j)) = .nat (i*j) := C.out_atom (o:=.nmul) rfl

theorem out_val (C : Machine K) (i : ℕ) (x : V) :
    C.out (.atom (.val i)) x = x := C.out_atom (o:=.val i) rfl

theorem out_index (C : Machine K) (i j : ℕ) (x : V) :
    C.out (.atom (.index i j)) x = .nat j := C.out_atom (o:=.index i j) rfl

theorem out_one (C : Machine K) (x : V) :
    C.out (.atom .oneNat) x = .nat 1 := C.out_atom (o:=.oneNat) rfl

theorem product_index (L : Laws C) (hi : i ≤ 2^k) (j : ℕ) :
    C.safe k (.atom .nmul) (.prod (.nat i) (.nat j)) :=
  L.numeric rfl ((Nat.min_le_left i j).trans hi)

end WLMI.ThreadBits.Indexing
