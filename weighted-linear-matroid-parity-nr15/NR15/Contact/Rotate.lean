import NR15.Contact.Mask

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset
variable {F : Type} [Field F] [DecidableEq F] {I J : Type} [DecidableEq I] [Fintype I]
  [DecidableEq J] [Fintype J] {A C : Matrix I I F} {V : Matrix I J F} {f : I → J}
  {X : List I} {s : I → Bool} {t : J → Bool} {i k : I} {j : J}

namespace Batch
variable (q : Batch V f X)
include q

theorem first (A : Matrix I I F) :
    mix (table A V) 1 (X.map f) * Vᵀ = Vᵀ * mix A 1 X := by
  rw [mix_eq,mix_eq,table,Matrix.one_mul,Matrix.one_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,q.pass]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V _ Vᵀ,q.back]

theorem out (A : Matrix I I F) :
    mix 1 (table A V) (X.map f) = Vᵀ * mix 1 A X * V := by
  rw [mix_eq,mix_eq,table,Matrix.one_mul,Matrix.one_mul,Matrix.mul_add,Matrix.add_mul,
      q.forth,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one]
  simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,q.commute]

theorem pivot (p : Equations A C X) :
    Equations (table A V) (table C V) (X.map f) := by
  rw [eqn,q.out,show table C V = Vᵀ * C * V from rfl,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,q.first,Matrix.mul_assoc _ _ C,eqn.mp p]

theorem valid (p : Principal X A C) (e : Alt A) (d : X.Nodup) (r : Regular (corner A X)) :
    Principal (X.map f) (table A V) (table C V) ∧ Regular (corner (table A V) (X.map f)) := by
  have h := q.pivot (p.equations e d r)
  exact ⟨h.principal (alt e _),corner_regular h⟩
end Batch


end NR15.Contact
