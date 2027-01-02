import NR15.Contact.Batch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset
variable {F : Type} [Field F] [DecidableEq F] {I J : Type} [DecidableEq I] [Fintype I]
  [DecidableEq J] [Fintype J] {A C : Matrix I I F} {V : Matrix I J F} {f : I → J}
  {X : List I} {s : I → Bool} {t : J → Bool} {i k : I} {j : J}

def mark (F : Type) [Field F] (X : List I) : Matrix I I F :=
  Matrix.diagonal fun i => if i ∈ X then 1 else 0

theorem mix_eq (A B : Matrix I I F) (X : List I) :
    mix A B X = A * mark F X + B * (1 - mark F X) := by
  rw [Matrix.mul_sub,Matrix.mul_one]
  ext i j
  by_cases h : j ∈ X <;> simp [mix,mark,Matrix.mul_diagonal,h]

namespace Batch
variable (q : Batch V f X)
include q

theorem member : f i ∈ X.map f ↔ i ∈ X := by simp [q.inj.eq_iff]

theorem agree (z : V i j ≠ 0) : (i ∈ X ↔ j ∈ X.map f) := by
  constructor
  · intro h
    have e : j = f i := by by_contra b;exact z (q.safe _ h _ b)
    exact e.symm ▸ q.member.mpr h
  · intro h
    obtain ⟨k,w,rfl⟩ := List.mem_map.mp h
    by_cases v : i = k
    · exact v.symm ▸ w
    · exact (z ((q.original i k).trans (ite_eq_right v))).elim

theorem commute : mark F X * V = V * mark F (X.map f) := by
  ext i j
  rw [mark,mark,diagonal_mul,mul_diagonal]
  by_cases h : V i j = 0
  · rw [h,mul_zero,zero_mul]
  simp only [q.agree h,mul_comm]

theorem pass : mark F (X.map f) * Vᵀ = Vᵀ * mark F X := by
  ext j i
  simpa only [mark,mul_diagonal,diagonal_mul,transpose_apply,mul_comm] using
    congrArg (fun P => P i j) q.commute.symm

theorem back : V * mark F (X.map f) * Vᵀ = mark F X := by
  rw [← q.commute,Matrix.mul_assoc]
  ext i k
  rw [mark,diagonal_mul,diagonal_apply]
  by_cases h : i ∈ X
  · rw [ite_eq_left h,one_mul,mul_apply,sum_eq_single_of_mem (f i) (mem_univ _)]
    · rw [q.original,transpose_apply,q.original]
      by_cases u : i = k <;> simp [u,eq_comm]
    · intro j _ e;rw [q.safe i h j e,zero_mul]
  · simp [h]

theorem forth : Vᵀ * mark F X * V = mark F (X.map f) := by
  rw [← q.pass,Matrix.mul_assoc]
  ext i j
  rw [mark,diagonal_mul,diagonal_apply]
  by_cases h : i ∈ X.map f
  · rw [ite_eq_left h,one_mul]
    obtain ⟨k,w,rfl⟩ := List.mem_map.mp h
    rw [mul_apply,sum_eq_single_of_mem k (mem_univ _)]
    · rw [transpose_apply,q.original]
      by_cases u : j = f k
      · subst j;simp [q.original]
      · simp [q.safe k w _ u,Ne.symm u]
    · intro r _ e;rw [transpose_apply,q.original,ite_eq_right e,zero_mul]
  · simp [h]
end Batch


end NR15.Contact
