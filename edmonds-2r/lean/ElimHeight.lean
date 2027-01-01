import Elim

/-! # Heights during rectangular elimination

A recurrence applied naively to all updates could multiply the height
bound at each pivot. Instead every stage is compared with a minor of
the original matrix. Determinants are used to bound sizes only.
-/

set_option autoImplicit false
noncomputable section
open Matrix
namespace SymbolicRank

def hElim (N B : ℕ) : ℕ := 512 * (N + 1) ^ 6 * (B + 1)

namespace Elim

variable {J K L F : Type} [Field F] [Height F] {N B D : ℕ}

def scale (N B k : ℕ) : ℕ := (N+1)^k * (B+1)

theorem scale_min (N B k : ℕ) : B + 1 ≤ scale N B k :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos N))

theorem scale_succ (N B k : ℕ) : scale N B (k+1) = N * scale N B k + scale N B k := by
  unfold scale
  rw [pow_succ']
  ring

theorem scale_le (N B k : ℕ) : scale N B k ≤ scale N B (k+1) := by
  rw [scale_succ]
  exact Nat.le_add_left _ _

theorem hElim_eq (N B : ℕ) : hElim N B = 512 * scale N B 6 := by
  rw [hElim,scale,mul_assoc]

theorem hElim_min (N B : ℕ) : B + 1 ≤ hElim N B := by
  rw [hElim_eq]
  have := scale_min N B 6
  omega

/-- Uniform bound for each of the four arrays between pivots. -/
def stageHt (N B : ℕ) := 64 * scale N B 6

theorem stage_min (N B : ℕ) : B + 1 ≤ stageHt N B := by
  unfold stageHt
  have := scale_min N B 6
  omega

theorem stage_max (N B : ℕ) : 4 * stageHt N B + 4 ≤ hElim N B := by
  rw [stageHt,hElim_eq]
  have := scale_min N B 6
  omega

/-- The initial value of a sum is zero. The +1 term covers that case
even when the index type is empty. -/
theorem sum_size (s : Finset J) (v : J → F) (hv : ∀ j, ht (v j) ≤ B) :
    ht (∑ j ∈ s, v j) ≤ s.card * (B + 1) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Height.zero (F := F))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul]
    exact (Height.add _ _).trans (by have := hv i; omega)

theorem product_size [Fintype K] {M : Matrix J K F} {G : Matrix K L F}
    (hK : Fintype.card K ≤ N) (hm : ∀ i j, ht (M i j) ≤ B)
    (hg : ∀ i j, ht (G i j) ≤ D) (i : J) (j : L) :
    ht ((M * G) i j) ≤ N * (B + D + 2) + 1 := by
  rw [Matrix.mul_apply]
  have h (k : K) : ht (M i k * G k j) ≤ B + D + 1 :=
    (Height.mul _ _).trans (Nat.add_le_add_right (Nat.add_le_add (hm _ _) (hg _ _)) 1)
  apply (sum_size Finset.univ _ h).trans
  rw [Finset.card_univ]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) _

theorem ident_size [DecidableEq J] (i j : J) : ht ((1 : Matrix J J F) i j) ≤ 1 := by
  rw [Matrix.one_apply]
  split
  · exact Height.one
  · exact Height.zero

theorem det_size [Fintype J] [DecidableEq J] {A : Matrix J J F}
    (hj : Fintype.card J ≤ N) (h : ∀ i j, ht (A i j) ≤ B + 1) :
    ht A.det ≤ 16 * scale N B 4 := by
  apply (Height.det _ _ h).trans
  calc
    _ ≤ 8 * (N + 1) ^ 4 * (2 * (B + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right hj _) _)) (by omega)
    _ = 16 * scale N B 4 := by unfold scale; ring

/-- The formula for a single cofactor also covers a one by one matrix. -/
theorem inv_size [Fintype J] [DecidableEq J] {A : Matrix J J F}
    (hj : Fintype.card J ≤ N) (h : ∀ i j, ht (A i j) ≤ B) (i j : J) :
    ht (A⁻¹ i j) ≤ 40 * scale N B 4 := by
  have a : ht A.det ≤ 16 * scale N B 4 :=
    det_size hj (fun u v => Nat.le_succ_of_le (h u v))
  have b : ht (A.adjugate i j) ≤ 16 * scale N B 4 := by
    rw [Matrix.adjugate_apply]
    apply det_size hj
    intro u v
    rw [Matrix.updateRow_apply]
    split
    · rw [Pi.single_apply]
      split
      · exact (Height.one (F := F)).trans (Nat.succ_pos B)
      · exact (Height.zero (F := F)).trans (Nat.succ_pos B)
    · exact Nat.le_succ_of_le (h u v)
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  apply (Height.mul _ _).trans
  have := Height.inv A.det
  have := scale_min N B 4
  omega

variable [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    {M : Matrix J K F} {G : Matrix K J F}
    {r : ℕ} {f : Fin r → J} {g : Fin r → K}

namespace Valid

theorem inv_size_bound (h : Valid M G f g)
    (hJ : Fintype.card J ≤ N) (hm : ∀ i j, ht (M i j) ≤ B) (i : K) (j : J) :
    ht (G i j) ≤ 40 * scale N B 4 := by
  have zero : ht (0 : F) ≤ 40 * scale N B 4 := by
    apply Height.zero.trans
    have := scale_min N B 4
    omega
  by_cases hj : j ∈ Set.range f
  · by_cases hi : i ∈ Set.range g
    · obtain ⟨a,rfl⟩ := hi
      obtain ⟨b,rfl⟩ := hj
      change ht (G.submatrix g f a b) ≤ _
      rw [h.minor_inv]
      exact inv_size (by rw [Fintype.card_fin]; exact h.rows.trans hJ)
        (fun i j => hm (f i) (g j)) a b
    · rw [h.suppCol i hi]; exact zero
  · rw [h.suppRow j hj]; exact zero

theorem left_size (h : Valid M G f g)
    (hJ : Fintype.card J ≤ N) (hK : Fintype.card K ≤ N)
    (hm : ∀ i j, ht (M i j) ≤ B) (i j : J) :
    ht (left M G i j) ≤ 48 * scale N B 5 := by
  rw [left,Matrix.sub_apply]
  apply (Height.sub _ _).trans
  have h0 := ident_size (F := F) i j
  have h1 := product_size hK hm (h.inv_size_bound hJ hm) i j
  have h2 := scale_min N B 4
  have h3 := Nat.mul_le_mul_left N (show B + 40 * scale N B 4 + 2 ≤ 42 * scale N B 4 by omega)
  rw [mul_left_comm N 42] at h3
  rw [show 5 = 4 + 1 by rfl,scale_succ]
  omega

theorem right_size (h : Valid M G f g)
    (hJ : Fintype.card J ≤ N) (hm : ∀ i j, ht (M i j) ≤ B) (i j : K) :
    ht (right M G i j) ≤ 48 * scale N B 5 := by
  rw [right,Matrix.sub_apply]
  apply (Height.sub _ _).trans
  have h0 := ident_size (F := F) i j
  have h1 := product_size hJ (h.inv_size_bound hJ hm) hm i j
  have h2 := scale_min N B 4
  have h3 := Nat.mul_le_mul_left N (show 40 * scale N B 4 + B + 2 ≤ 42 * scale N B 4 by omega)
  rw [mul_left_comm N 42] at h3
  rw [show 5 = 4 + 1 by rfl,scale_succ]
  omega

theorem residual_size (h : Valid M G f g)
    (hJ : Fintype.card J ≤ N) (hK : Fintype.card K ≤ N)
    (hm : ∀ i j, ht (M i j) ≤ B) (i : J) (j : K) :
    ht (residual M G i j) ≤ 64 * scale N B 6 := by
  rw [← left_mul]
  have h1 := product_size hJ (h.left_size hJ hK hm) hm i j
  have h2 := scale_min N B 5
  have h3 := Nat.mul_le_mul_left N (show 48 * scale N B 5 + B + 2 ≤ 50 * scale N B 5 by omega)
  rw [mul_left_comm N 50] at h3
  rw [show 6 = 5 + 1 by rfl,scale_succ]
  omega

theorem sizes (h : Valid M G f g)
    (hJ : Fintype.card J ≤ N) (hK : Fintype.card K ≤ N)
    (hm : ∀ i j, ht (M i j) ≤ B) :
    (∀ i j, ht (G i j) ≤ 64 * scale N B 6) ∧
    (∀ i j, ht (left M G i j) ≤ 64 * scale N B 6) ∧
    (∀ i j, ht (right M G i j) ≤ 64 * scale N B 6) ∧
    (∀ i j, ht (residual M G i j) ≤ 64 * scale N B 6) := by
  have h4 : scale N B 4 ≤ scale N B 5 := scale_le N B 4
  have h5 : scale N B 5 ≤ scale N B 6 := scale_le N B 5
  refine ⟨?_,?_,?_,h.residual_size hJ hK hm⟩
  · intro i j
    have := h.inv_size_bound hJ hm i j
    omega
  · intro i j
    have := h.left_size hJ hK hm i j
    omega
  · intro i j
    have := h.right_size hJ hm i j
    omega

end Valid
end Elim
end SymbolicRank
