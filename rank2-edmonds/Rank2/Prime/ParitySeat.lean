import Rank2.Prime.ParityPairs

/-! Coordinate inclusion and the projection named by a Boolean mask. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {B D T R K : Type} [Field K] [DecidableEq B] [Fintype B] [Fintype D]
    {f : D → B} {s : B → Bool}

def seat (f : D → B) : Matrix B D K := (1 : Matrix B B K).submatrix (Equiv.refl B) f

def proj (s : B → Bool) : Matrix B B K := diagonal (switch s)

omit [Fintype D] [Fintype B] in
theorem seat_at (f : D → B) (i : B) (j : D) :
    (seat f : Matrix B D K) i j = if i = f j then 1 else 0 := by
  simp [seat,Matrix.one_apply]

omit [Fintype D] in
theorem seat_right (f : D → B) (M : Matrix T B K) :
    M * seat f = M.submatrix id f := by
  rw [seat,Matrix.mul_submatrix_one]
  rfl

omit [Fintype D] in
theorem seat_left (f : D → B) (M : Matrix B T K) :
    (seat f)ᵀ * M = M.submatrix f id := by
  have h : (seat f : Matrix B D K)ᵀ = (1 : Matrix B B K).submatrix f (Equiv.refl B) := by
    ext i j : 1
    simp [seat,Matrix.one_apply,eq_comm]
  rw [h,Matrix.one_submatrix_mul]
  rfl

omit [Fintype D] in
theorem seat_ortho [DecidableEq D] (hf : Function.Injective f) :
    (seat f : Matrix B D K)ᵀ * (seat f : Matrix B D K) = (1 : Matrix D D K) := by
  rw [seat_left]
  exact Matrix.submatrix_one _ hf

omit [Fintype B] in
theorem seat_proj (hf : Function.Injective f) (hs : ∀ i, s i = true ↔ ∃ d, f d = i) :
    (seat f : Matrix B D K) * (seat f)ᵀ = proj s := by
  ext i j : 1
  rw [Matrix.mul_apply]
  by_cases hi : s i = true
  · obtain ⟨d,rfl⟩ := (hs i).mp hi
    rw [Finset.sum_eq_single_of_mem d (mem_univ _)]
    · by_cases h : f d = j
      · subst j
        simp [seat_at,proj,switch,hi]
      · simp [seat_at,proj,ne_comm.mpr h,h]
    · intro a _ ha
      simp [seat_at,hf.ne (Ne.symm ha)]
  · have hx : ∀ d, i ≠ f d := fun d h => hi ((hs i).mpr ⟨d,h.symm⟩)
    rw [Finset.sum_eq_zero fun d _ => by simp [seat_at,hx d]]
    by_cases h : i = j
    · subst j
      simp [proj,switch,hi]
    · simp [proj,h]

omit [Fintype D] in
theorem seat_keep (hs : ∀ d, s (f d) = true) :
    (proj s : Matrix B B K) * seat f = seat f := by
  ext i j : 1
  rw [proj,Matrix.diagonal_mul]
  by_cases h : i = f j
  · subst i
    simp [switch,hs j]
  · simp [seat_at,h]

omit [Fintype D] [Fintype B] in
theorem proj_transpose (s : B → Bool) : (proj s : Matrix B B K)ᵀ = proj s :=
  Matrix.diagonal_transpose _

omit [Fintype D] in
theorem proj_square (s : B → Bool) : (proj s : Matrix B B K) * proj s = proj s := by
  ext i j : 1
  rw [proj,Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    cases ht : s i <;> simp [switch,ht]
  · simp [h]

end Rank2.Parity

