import NR53.FlipFixed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset
variable {F : Type} [Field F] [DecidableEq F] {I J : Type} [DecidableEq I] [Fintype I]
  [DecidableEq J] [Fintype J] {A C : Matrix I I F} {V : Matrix I J F} {f : I → J}
  {X : List I} {s : I → Bool} {t : J → Bool} {i k : I} {j : J}

/-- Append any homogeneous linear combinations supported outside the
pivot. They need not be independent, including among themselves. -/
structure Batch (V : Matrix I J F) (f : I → J) (X : List I) : Prop where
  inj : Function.Injective f
  original : ∀ i k, V i (f k) = if i = k then 1 else 0
  safe : ∀ i ∈ X, ∀ j, j ≠ f i → V i j = 0

def table (A : Matrix I I F) (V : Matrix I J F) := Vᵀ * A * V

def mix (A B : Matrix I I F) (X : List I) : Matrix I I F :=
  Matrix.of fun i j => if j ∈ X then A i j else B i j

theorem eqn : Equations A C X ↔ mix A 1 X * C = mix 1 A X := by
  have e (i j : I) : axis F i j = (1 : Matrix I I F) i j := by simp [axis,Pi.single_apply,Matrix.one_apply,eq_comm]
  constructor
  · intro h; ext i j; simpa only [mul_apply,mix,of_apply,e] using h i j
  · intro h i j; simpa only [mul_apply,mix,of_apply,e] using congrArg (fun A => A i j) h

theorem corner_regular (p : Equations A C X) : Regular (corner A X) := by
  rw [regular_iff]
  exact ⟨⟨_,_,p.left,mul_eq_one_comm.mp p.left⟩,rfl⟩

theorem alt (e : Alt A) (V : Matrix I J F) : Alt (table A V) := by
  intro z
  rw [table,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  exact e _

theorem graded (e : Graded A s Bool.not) (m : ∀ i j, V i j ≠ 0 → s i = t j) :
    Graded (table A V) t Bool.not := by
  intro i j h
  by_contra u
  apply h
  rw [table,mul_apply]
  apply sum_eq_zero
  intro p _
  by_cases w : V p j = 0
  · exact mul_eq_zero_of_right _ w
  rw [mul_apply]
  apply mul_eq_zero_of_left
  apply sum_eq_zero
  intro q _
  change V q i * A q p = 0
  by_cases z : V q i = 0
  · rw [z,zero_mul]
  have y : A q p = 0 := by
    by_contra a
    exact u ((m _ _ w).symm.trans ((e _ _ a).trans (congrArg Bool.not (m _ _ z))))
  rw [y,mul_zero]


end NR15.Contact
