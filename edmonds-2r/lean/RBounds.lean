import RProof

/-!
# Dimension estimates for the fully charged instructions

When the number of variables is at most the number of cells, keeping
the three dimensions separate saves three powers in the square case.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Edmonds

variable {F : Type} [Field F] [DecidableEq F] {m n p : ℕ}
    {c : Cmd} {env : Word} {s : Tape F} {P : Word → Prop}

private theorem byPower {b a t k : ℕ} (pos : 0 < t) (le : b ≤ a * t^k)
    (ok : Finishes c env s b P) :
    (c.run env s).cost ≤ c.factor * (a+1) * t^k := by
  rw [Nat.mul_assoc,Nat.succ_mul]
  exact ok.2.1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add le (Nat.pow_pos pos)))

theorem Finishes.fast (ok : Finishes c env s (fastBound m n p) P) :
    (c.run env s).cost ≤ c.factor * (2*10^29+1) * (size m n p + 1)^14 :=
  byPower (Nat.succ_pos _) (fastBound_le m n p) ok

theorem Finishes.general (ok : Finishes c env s (generalBound m n p) P) :
    (c.run env s).cost ≤ c.factor * (2*10^230+1) * (size m n p + 1)^155 :=
  byPower (Nat.succ_pos _) (generalBound_le m n p) ok

theorem fast_square (hm : m ≤ n^2) :
    fastBound m n n ≤ (2*10^29) * (n+1)^25 := by
  let t := n + 1
  have hn : n ≤ t := Nat.le_succ _
  have h₁ : size m n n + 1 ≤ t^2 := by
    unfold size t
    rw [add_sq]
    omega
  have h₂ : m+1 ≤ t^2 := le_trans (by unfold size; omega) h₁
  have h₃ : (size m n n + 1)^4 ≤ t^25 := by
    apply le_trans (Nat.pow_le_pow_left h₁ 4)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have h₄ : n*n*(min n n+1)*(m+1)^11 ≤ t^25 := by
    rw [min_self]
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn))
      (Nat.pow_le_pow_left h₂ 11))
    change t * t * t * (t^2)^11 ≤ t^25
    exact le_of_eq (by ring)
  unfold fastBound
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add h₃ h₄))
  rw [← two_mul,← Nat.mul_assoc,Nat.mul_comm (10^29) 2]

theorem Finishes.square (hm : m ≤ n^2) (ok : Finishes c env s (fastBound m n n) P) :
    (c.run env s).cost ≤ c.factor * (2*10^29+1) * (n+1)^25 :=
  byPower (Nat.succ_pos _) (fast_square hm) ok

end SymbolicRank.Indexed
