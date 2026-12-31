import Rank2.Internal.Hub

/-! Summing the alternating form on two-dimensional response vectors.
The pairing is alternating also in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil
open scoped Matrix

variable {m : ℕ} {K : Type} [Field K] {i j k : Fin m} {W : Cells m K}
    {D : Frames m K} {h x y : Fin m → K} {z : Col K} {p c t : K} {A S : Mid m K}
    {u v : State m K} {M : Mat2 K}

def cross (u v : Col K) := u 0 () * v 1 () - u 1 () * v 0 ()

theorem cross_rev (u v : Col K) : cross u v = -cross v u := by unfold cross; ring

@[simp] theorem cross_left (a : K) (u v : Col K) :
    cross (a • u) v = a * cross u v := by simp [cross]; ring

@[simp] theorem cross_right (a : K) (u v : Col K) :
    cross u (a • v) = a * cross u v := by simp [cross]; ring

@[simp] theorem cross_self (u : Col K) : cross u u = 0 := by unfold cross; ring

@[simp] theorem cross_add (u v w : Col K) :
    cross u (v+w) = cross u v + cross u w := by simp [cross]; ring

theorem cross_sum (u : Col K) (v : State m K) :
    cross u (∑ i, v i) = ∑ i, cross u (v i) := by
  simp [cross,Matrix.sum_apply,Finset.mul_sum,Finset.sum_sub_distrib]

theorem cross_adjoint (M : Mat2 K) (u v : Col K) :
    cross u (M*v) + cross v (M.adjugate*u) = 0 := by
  simp [cross,Matrix.adjugate_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

theorem Responds.balance (hr : Responds A v y z) (i : Fin m) :
    ∑ j, cross (v i) (block A i j * v j) = cross z (v i) := by
  have ht := congrArg (fun c => cross c (z+∑ j, block A i j * v j)) (hr i)
  rw [cross_left,cross_self,mul_zero,cross_add,cross_sum,cross_rev (v i) z] at ht
  simpa using eq_neg_of_add_eq_zero_right ht

def Mirrored (A : Mid m K) (k : Fin m) :=
  ∀ i j, i ≠ k → j ≠ k → i ≠ j → block A j i = (block A i j).adjugate

theorem Responds.mirror (hr : Responds A v y z) (hy : y k = 0)
    (hd : ∀ i, i ≠ k → ∃ a : K, block A i i = a • 1)
    (hm : Mirrored A k) : cross z (∑ i, v i) = 0 := by
  have hk : v k = 0 := by simpa [hy] using hr k
  rw [cross_sum]
  simp_rw [← hr.balance]
  apply sum_skew
  · intro i
    by_cases he : i = k
    · subst i; simp [hk,cross]
    obtain ⟨a,ha⟩ := hd i he
    simp [ha]
  · intro i j
    by_cases hi : i = k
    · subst i; simp [hk,cross]
    by_cases hj : j = k
    · subst j; simp [hk,cross]
    by_cases hij : i = j
    · subst j
      obtain ⟨a,ha⟩ := hd i hi
      simp [ha]
    rw [hm i j hi hj hij]
    exact cross_adjoint _ _ _

def annihilator (z : Col K) : Mat2 K := !![-z 1 (),z 0 ();0,0]

theorem annihilate (z : Col K) : annihilator z * z = 0 := by
  ext i j; cases j; fin_cases i <;>
    simp [annihilator,Matrix.vecMul,dotProduct,Fin.sum_univ_two] ; ring

def ScalarTable (A : Mid m K) (k : Fin m) :=
  ∀ i j, i ≠ k → j ≠ k → ∃ a : K, block A i j = a • 1

theorem Responds.scalar (hr : Responds A v y z) (ha : Hub A k) (hy : y k = 0)
    (hs : Resolves A (scales y) S) (hm : ScalarTable A k) :
    cross z (∑ i, v i) = 0 := by
  have hk : v k = 0 := by simpa [hy] using hr k
  have hu : Responds A (fun i => annihilator z * v i) y 0 := by
    intro i
    by_cases hi : i = k
    · subst i; simp [hy,hk]
    dsimp only
    conv_lhs => rw [hr i,Matrix.mul_smul,Matrix.mul_add,annihilate,Matrix.mul_sum]
    rw [zero_add,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = k
    · subst j; simp [hk]
    obtain ⟨a,ha⟩ := hm i j hi hj
    simp [ha]
  have he := hu.zero ha hy hs
  rw [cross_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hx := congrArg (fun u : State m K => u i 0 ()) he
  simp [annihilator,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at hx
  unfold cross
  linear_combination hx

end Rank2.Internal.Star
