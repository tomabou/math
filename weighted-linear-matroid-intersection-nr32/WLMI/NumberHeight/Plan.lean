import WLMI.NumberHeight.Results
import WLMI.NumberHeight.Frame

/-! # Using the validated dimensions and the common bound on all recipe entries -/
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

structure Plan (C : Machine K) (hn : 0 < N) (P m n w z₀ d R i j a b c k : ℕ)
    (v : Recipe K N) : Prop where
  ok : Prepared hn P m n w z₀ d R i j v
  shape : Frame b d k
  room : P ≤ 2^b
  rows : m ≤ 2^b
  cols : n ≤ 2^b
  thin : w ≤ 2^b
  core : N ≤ 2^b
  coeff : RecipeHeight C.g v a
  enough : a ≤ k
  wide : mapCost C.g N 1 d a c ≤ k

namespace Plan
variable (B : Plan C hn P m n w z₀ d R i j a b c k v)
include B

theorem edge : v.1.2.2 ≤ 2^b := B.ok.small.trans B.core
theorem X : v.1.1 ≤ 2^b :=
  (Nat.le_mul_of_pos_right _ B.ok.yp).trans (B.ok.xy.trans B.edge)
theorem Y : v.1.2.1 ≤ 2^b :=
  (Nat.le_mul_of_pos_left _ B.ok.xp).trans (B.ok.xy.trans B.edge)
theorem Z : z₀ ≤ 2^b :=
  (Nat.le_mul_of_pos_left _ B.ok.xp).trans (B.ok.xz.trans B.edge)
theorem I : i ≤ 2^b :=
  (Nat.le_mul_of_pos_left _ (pow_pos B.ok.height d)).trans (B.ok.holds_i.trans B.room)
theorem J : j ≤ 2^b := B.ok.fits.trans B.room
theorem IJ : i*j ≤ 2^b :=
  (Nat.le_mul_of_pos_left _ (pow_pos B.ok.height d)).trans (B.ok.space.trans B.room)
theorem pos : 1 ≤ k := B.shape.pos.trans B.shape.small
theorem book (r s t : Fin N) : C.small k (C.code (v.2.1 r s t)) :=
  C.bound (PivotBits.Joint.mono B.coeff B.enough) (.inl ⟨_,_,_,rfl⟩)

theorem first (s t : Fin N) : C.small k (C.code (v.2.2.1 s t)) :=
  C.bound (PivotBits.Joint.mono B.coeff B.enough) (.inr (.inl ⟨_,_,rfl⟩))
theorem second (s t : Fin N) : C.small k (C.code (v.2.2.2 s t)) :=
  C.bound (PivotBits.Joint.mono B.coeff B.enough) (.inr (.inr ⟨_,_,rfl⟩))

theorem vector {Y : Tab K n w} (hp : 0 < P) (hy : Table C.g (Matrix.of Y) c) (q : Fin P) :
    C.small k (C.code (dense hn hp v.1.2.2 j d v.2.2.1
      (place P v.1.2.1 z₀ v.1.2.2 j 1 d Y) q)) := by
  have h := ProductBits.during_height (A:=fun _ => v.2.2.1) hn hp v.1.2.2 j 1 d
    (ProductBits.place_height P v.1.2.1 z₀ v.1.2.2 j 1 d hy) B.coeff
    (fun _ _ _ => .inr (.inl ⟨_,_,rfl⟩))
  exact C.bound ((ProductBits.during_output h).mono B.wide) ⟨q,rfl⟩

end Plan
end WLMI.ThreadBits.Indexing
