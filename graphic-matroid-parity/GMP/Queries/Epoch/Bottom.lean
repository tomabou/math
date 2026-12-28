import GMP.Queries.Epoch.Quote

/-!
# Direct comparison keys at width one
-/

namespace GMP.Queries.Epoch

def Quote.base (q : Quote) (h M : ℕ) :=
  leaf M (q.pay h) (q.pay h) (q.rate h) (q.pay h)

theorem Quote.terminal (q : Quote) (h : ℕ) {M B A T : ℕ}
    (n : M ≤ B) (t : T ≤ B) (p : 0 < B) (a : 0 < A) :
    Compact (q.base h M) B A T (q.bottom h) := by
  refine ⟨leaf_regular _ _ _ _ _,?_,?_,?_,?_,?_⟩
  · intro i
    change q.pay h+(M+1)*q.rate h+1 ≤ _
    have u := Nat.mul_le_mul_right (q.rate h) (show M+1 ≤ B*2 by omega)
    rw [Nat.mul_assoc B] at u
    have b : q.pay h+2*q.rate h+1 ≤ q.bottom h := by unfold bottom; dsimp; omega
    refine le_trans ?_ (Nat.mul_le_mul_left _ b)
    have j := Anchor.scaled p (q.pay h)
    rw [Nat.mul_add,Nat.mul_add B,Nat.mul_one]
    omega
  · simp only [Ledger.cash,base,leaf,Leaf.bill,Leaf.scanFee,Leaf.cost,bottom]
    omega
  · intro i
    refine le_trans ?_ (Anchor.scaled a _)
    simp only [base,leaf,Leaf.bill,Leaf.cost,bottom]
    omega
  · intro i
    simp only [base,leaf,Leaf.bill,bottom]
    omega
  · rw [base,leaf_total]
    exact Nat.mul_le_mul t (Nat.le_add_left _ _)

end GMP.Queries.Epoch
