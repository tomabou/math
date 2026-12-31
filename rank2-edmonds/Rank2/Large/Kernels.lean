import Rank2.Gauss

/-! Reusable families of matrix programs on integer powers. All
dimensions are bounded by powers of one global scale. The two extra
units in an exponent absorb the multiplication slack and its constant. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open MM

def Thin (q : ℕ) : Prop :=
  ∀ k j : ℕ, k ≤ 4096 → 2*j ≤ k →
    ∀ (I J S : Type) [Fintype I] [Fintype J] [Fintype S],
      Fintype.card I ≤ q^k → Fintype.card J ≤ q^k → Fintype.card S ≤ q^j →
      ∃ m : Product I J S, Valid m (q^(2*k+2)) (q^(k+1))

def Square (q : ℕ) : Prop :=
  ∀ k z : ℕ, k ≤ 4096 → 9*k ≤ 4*z →
    ∀ (I J S : Type) [Fintype I] [Fintype J] [Fintype S],
      Fintype.card I ≤ q^k → Fintype.card J ≤ q^k → Fintype.card S ≤ q^k →
      ∃ m : Product I J S, Valid m (q^(z+2)) (q^(k+1))

def Eliminate (q C : ℕ) : Prop :=
  ∀ k z : ℕ, k ≤ 4096 → 9*k ≤ 4*z →
    ∀ (I J : Type) [Fintype I] [Fintype J],
      Fintype.card I ≤ q^k → Fintype.card J ≤ q^k →
      ∃ m : Elim.Solve I J, Elim.Gauss m (q^(z+2)) (4*q^k) (C*(4*q^k))

end Rank2.Large
