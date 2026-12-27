import WLMI.NumberHeight.Layout
import WLMI.NumberHeight.Dense

/-! # A dimension budget common to the two product orientations -/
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

structure Frame (b d k : ℕ) : Prop where
  pos : 1 ≤ b
  count : d ≤ 2^b
  place : rise (placeDepth d) b ≤ k
  undo : rise (undoDepth d) b ≤ k
  config : rise (configDepth d) b ≤ k

theorem Frame.small (f : Frame b d k) : b ≤ k := (rise_in ..).trans f.place

theorem Frame.extend (f : Frame b d k) (h : i ≤ 2^b) : i ≤ 2^k :=
  h.trans (Nat.pow_le_pow_right (by decide) f.small)

theorem clean_table (D : Numbers C) (b : ℕ) (X : Tab K m n) : Clean b (C.matrix X) :=
  Clean.array (fun _ => Clean.array (fun _ => D.field b _))

theorem clean_vec (D : Numbers C) (b : ℕ) (v : Vec K P) :
    Clean b (.array fun i => C.code (v i)) := Clean.array fun _ => D.field b _

theorem locate (D : Numbers C) (f : Frame b d k) (hp : P ≤ 2^b)
    (hx : x₀ ≤ 2^b) (hy : y₀ ≤ 2^b) (hh : H ≤ 2^b) (hm : M ≤ 2^b) (hj : j ≤ 2^b)
    (X : Tab K m n) :
    C.safe k (tree (placeCode (K:=K) (m:=m) (n:=n) P d).program)
      (.prod (.nat x₀) (.prod (.nat y₀) (.prod (.nat H)
        (.prod (.nat M) (.prod (.nat j) (C.matrix X)))))) := by
  apply run D f.pos _ (place_fit K m n hp f.count)
  · exact f.place
  · exact (Clean.nat hx).prod ((Clean.nat hy).prod ((Clean.nat hh).prod
      ((Clean.nat hm).prod ((Clean.nat hj).prod (clean_table D _ _)))))

theorem collect (D : Numbers C) (f : Frame b d k) (hp : 0 < P)
    (hr : m ≤ 2^b) (hc : n ≤ 2^b)
    (hx : x₀ ≤ 2^b) (hy : y₀ ≤ 2^b) (hh : H ≤ 2^b) (hm : M ≤ 2^b) (hj : j ≤ 2^b)
    (v : Vec K P) :
    C.safe k (tree (undoCode (K:=K) hp m n d).program)
      (.prod (.nat x₀) (.prod (.nat y₀) (.prod (.nat H)
        (.prod (.nat M) (.prod (.nat j) (.array fun i => C.code (v i))))))) := by
  apply run D f.pos _ (undo_fit K hp hr hc f.count)
  · exact f.undo
  · exact (Clean.nat hx).prod ((Clean.nat hy).prod ((Clean.nat hh).prod
      ((Clean.nat hm).prod ((Clean.nat hj).prod (clean_vec D _ _)))))

end WLMI.ThreadBits.Indexing
