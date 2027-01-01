import FastLDMI.Arms.Restore.Stage

/-! # The post-pivot correction satisfies every via hyperplane condition

There are exactly as many conditions as selected columns. This avoids
constructing a regular basis for any part of the interior at runtime.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


variable {I L : Type} [Fintype I] [Fintype L]

omit [DecidableEq V] in
theorem exact_null (a : (V → K) →ₗ[K] (I → K)) (b : (V → K) →ₗ[K] (L → K))
    (n : Fintype.card I = Fintype.card L) (p : Function.Surjective b)
    (o : ∀ z, a z = 0 → b z = 0) (v : b x = 0) : a x = 0 := by
  have m : LinearMap.ker a ≤ LinearMap.ker b :=
    fun _ e => LinearMap.mem_ker.mpr (o _ (LinearMap.mem_ker.mp e))
  have t := a.finrank_range_add_finrank_ker
  have u := b.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr p,finrank_top,Module.finrank_pi] at u
  have w := Submodule.finrank_le (LinearMap.range a)
  rw [Module.finrank_pi,n] at w
  have e := Submodule.eq_of_le_of_finrank_le m (by omega)
  exact LinearMap.mem_ker.mp (e.symm ▸ (LinearMap.mem_ker.mpr v) : x ∈ LinearMap.ker a)

omit [Fintype I] in
def sectionMap (D : Finset V) (A : I → V → K) :
    (V → K) →ₗ[K] (I → K) where
  toFun x i := A i ⬝ᵥ piece D x
  map_add' x y := by
    have j : piece D (x+y) = piece D x + piece D y := by
      ext k; by_cases a : k ∈ D <;> simp [piece,a]
    funext i; exact j ▸ (dotProduct_add (A i) (piece D x) (piece D y))
  map_smul' c x := by
    have j : piece D (c • x) = c • piece D x := by
      ext k; by_cases a : k ∈ D <;> simp [piece,a]
    ext i; simp [j,dotProduct_smul]

omit [Fintype V] in
theorem piece_eq (a : Supp D x) : piece D x = x := by
  ext i; by_cases w : i ∈ D
  · simp [piece,w]
  simp [piece,w,a i w]

structure Separate (D : Finset V) (A : I → V → K) : Prop where
  sub : ∀ i, Supp D (A i)
  pivot : ∀ i, ∃ v, A i v ≠ 0 ∧ ∀ j, i ≠ j → A j v = 0

variable {A : I → V → K}

theorem Separate.surj (q : Separate D A) (a : Alt B) (t : Reg B D) :
    Function.Surjective (sectionMap D (fun i => B *ᵥ A i)) := by
  classical
  intro y
  choose v m z using q.pivot
  let u (i : I) := (-y i / A i (v i)) • Star.unitVec K (v i)
  obtain ⟨x,g,k⟩ := t.solve a (∑ i, u i)
  refine ⟨x,funext (fun i => ?_)⟩
  change (B *ᵥ A i) ⬝ᵥ piece D x = _
  rw [piece_eq g,dotProduct_comm,Star.alternate a,support_dot (q.sub i) (v := B *ᵥ x) (w := ∑ i, u i) k,
    dotProduct_sum,sum_eq_single i]
  · unfold u
    rw [dotProduct_smul,Star.dot_unit,smul_eq_mul,
    div_mul_cancel₀ _ (m i),neg_neg]
  · intro j _ h
    simp [u,dotProduct_smul,z j i h]
  simp

theorem Separate.reflect (q : Separate D A) (a : Alt B) (t : Reg B D)
    (G : L → V → K) (n : Fintype.card L = Fintype.card I)
    (o : ∀ z, Supp D z → (∀ l, G l ⬝ᵥ z = 0) → ∀ i, (B *ᵥ A i) ⬝ᵥ z = 0)
    (m : Supp D x) (v : ∀ i, (B *ᵥ A i) ⬝ᵥ x = 0) :
    ∀ l, G l ⬝ᵥ x = 0 := by
  have u := exact_null (sectionMap D G) _ n (q.surj a t)
    (fun z w => funext (o _ (piece_supp _ _) (fun l => congrFun w l)))
    (show sectionMap D (fun i => B *ᵥ A i) x = 0 from
      funext fun i => show (B *ᵥ A i) ⬝ᵥ piece D x = 0 by rw [piece_eq m]; exact v i)
  intro l
  simpa [sectionMap,piece_eq m] using congrFun u l

end FastLDMI.Arms.Restore
