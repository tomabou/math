import FastLDMI.Sweep.Apply

/-!
# Bulk fan change and first-meeting contacts

The fee is a fixed constant times n^ε and one logarithmic factor.
No dimension choices made for the proof appear in the execution apart
from H, which controls the interval panel size.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

def charge (C ε : ℝ) (n : ℕ) := (Scaling.bits n+2)*(2000+8*unit C ε n)

theorem finish_extra (z : Regime d ε C H n u M) {S : Scheme K k n} (v : S.Good H)
    (cap : k ≤ n) :
    4 + finish d H S ≤ (1000+6*unit C ε n)*n*(n*u+M*S.exceptions) := by
  have b := cross_cost z v cap le_rfl id
  have positive := z.positive
  have lim : load u M k n S.exceptions ≤ 3*(n*u+M*S.exceptions) := by
    unfold load
    have := Nat.mul_le_mul_right u (show n+k+1 ≤ 3*n by omega)
    nlinarith
  have product := b.trans (Nat.mul_le_mul_left _ lim)
  have extra :
      4 + (1 + loopCost n 1 + 1 + loopCost k 5 + 1 + 1 + rowCost k n 12 +
        1 + 1 + 1 + rowCost n n 11 + 1 + rowCost n n 11 + 3) ≤ 1000*n*n := by
    unfold rowCost loopCost
    nlinarith
  have u₁ : n ≤ n*u+M*S.exceptions := (Nat.le_mul_of_pos_right _ z.up).trans
    (Nat.le_add_right ..)
  have b₁ := extra.trans (Nat.mul_le_mul_left _ u₁)
  unfold finish
  nlinarith

theorem bulk (z : Regime d ε C H n u M) {S : Scheme K k n} (v : S.Good H)
    (cap : k ≤ n) (q : Fin k → Fin n) (Z : Zones k n) (A : Sq K n) :
    Correct S q Z A (run d H S q Z A).value ∧
    (run d H S q Z A).cost ≤ charge C ε n * n * (n*u+M*S.exceptions) := by
  obtain ⟨e,b⟩ := ordered_solver z v cap q (selected A q)
  rw [run_eq z.bank.good v]
  refine ⟨⟨e,rfl,rfl⟩,?_⟩
  have de : debit u M S ≤ n*u+M*S.exceptions :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _
  have main := b.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left ((Scaling.bits n+1)*blockRate C ε n) de) 4)
  have extra := finish_extra z v cap
  let a := n*u+M*S.exceptions
  have total :
      (Scaling.bits n + 1) * blockRate C ε n * a + (1000+6*unit C ε n)*n*a ≤
        charge C ε n*n*a := by
    unfold charge blockRate
    ring_nf; omega
  dsimp only [a] at total ⊢
  omega

def task (d : Bank) (H : ℕ) : Scaling.Task (Scheme K k n × (Fin k → Fin n) × Zones k n × Sq K n)
    (Tables K k n) :=
  fun x y t => run d H x.1 x.2.1 x.2.2.1 x.2.2.2 = ⟨y,t⟩

theorem deterministic (d : Bank) (H : ℕ) :
    Scaling.Task.Deterministic (task (K:=K) (k:=k) (n:=n) d H) :=
  fun a b => Result.mk.inj (a.symm.trans b)

end
end FastLDMI.Sweep
