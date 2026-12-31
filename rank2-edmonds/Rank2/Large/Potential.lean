import Rank2.Large.Centre

/-! The progress measure depends only on the evaluated matrix and its column space. No particular choice of Gaussian pivot is prescribed. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}


open Compress

omit [DecidableEq K] in
theorem some_inverse (A : Matrix I J K) : ∃ Q, A*Q*A = A := by
  let f := Matrix.toLin' A
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t,ht⟩ := g.exists_extend
  obtain ⟨Q,hQ⟩ := Matrix.toLin'.surjective t
  refine ⟨Q,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,hQ]
  change (f ∘ₗ t) ∘ₗ f = f
  have hx : f ∘ₗ g = f.range.subtype := by
    change (f.range.subtype ∘ₗ f.rangeRestrict) ∘ₗ g = f.range.subtype
    rw [LinearMap.comp_assoc,hg,LinearMap.comp_id]
  rw [LinearMap.comp_assoc,← LinearMap.subtype_comp_rangeRestrict f,
    ← LinearMap.comp_assoc _ _ t,ht,LinearMap.subtype_comp_rangeRestrict,
    ← LinearMap.comp_assoc,hx,LinearMap.subtype_comp_rangeRestrict]

omit [DecidableEq K] [DecidableEq J] in
theorem left_le {A : Matrix I J K} {Y : Matrix J I K} (hy : A*Y*A = A)
    (Z : Matrix J I K) (L : Matrix I (Line m) K) (S : Finset (Line m)) :
    (cols (left A Y L)).r S ≤ (cols (left A Z L)).r S := by
  have he : (1-A*Y) * (A*Z) = 0 := by
    rw [← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hy,sub_self,Matrix.zero_mul]
  have h : (1-A*Y) * left A Z L = left A Y L := by
    rw [left,left,Matrix.mul_sub,← Matrix.mul_assoc A Z,← Matrix.mul_assoc _ (A*Z),he,
      Matrix.zero_mul,sub_zero,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  rw [cols_r,cols_r]
  change (pick (left A Y L) S).rank ≤ (pick (left A Z L) S).rank
  rw [← h,pick_mul]
  exact rank_mul_le_right ..

omit [DecidableEq K] [DecidableEq J] in
theorem left_same {A : Matrix I J K} {Y Z : Matrix J I K} (hy : A*Y*A = A)
    (hz : A*Z*A = A) (L : Matrix I (Line m) K) :
    cols (left A Y L) = cols (left A Z L) := by
  have he : (cols (left A Y L)).r = (cols (left A Z L)).r :=
    funext fun S => le_antisymm (left_le hy Z L S) (left_le hz Y L S)
  exact by
    generalize cols (left A Y L) = G at *
    generalize cols (left A Z L) = H at *
    cases G; cases H; congr

def factor (A : Matrix (Fin n) (Fin p) K) := (some_inverse A).choose

def potential (v₀ : Data n p m K) (s : Support m) (r : ℕ) (t : Fin m → K) :=
  let A := atPoint v₀ s t
  reward (cols (left A (factor A) (Pencil.u v₀))) (coords (active s))
    (Assemble.colours (r^8)) A.rank

omit [DecidableEq K] in
theorem potential_eq (hp : atPoint v₀ s t * P * atPoint v₀ s t = atPoint v₀ s t) (r : ℕ) :
    potential v₀ s r t =
      reward (cols (baseInstance v₀ s t P).L) (coords (active s)) (Assemble.colours (r^8))
        (numeric v₀ s t) := by
  unfold potential baseInstance
  dsimp only
  unfold factor numeric
  rw [left_same (some_inverse _).choose_spec hp]

omit [DecidableEq K] in
theorem potential_bound (hn : n ≤ 4*width m) (hr : 2000 ≤ r) (hm : width m ≤ r^3200)
    (v₀ : Data n p m K) (s : Support m) (t : Fin m → K) :
    potential v₀ s r t ≤ 2304*r^3248 :=
  Budget.limit hr hm ((rank_le_card_height _).trans
    ((Fintype.card_fin _).le.trans (hn.trans (Nat.mul_le_mul_right _ (by decide)))))

end Rank2.Large.Batch
