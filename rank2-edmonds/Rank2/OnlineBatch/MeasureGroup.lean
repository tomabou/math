import Rank2.Online.Count

/-! Measuring a subset and preparing the finite dictionaries used by
the local tester. Each shifted line has two coordinates. A replay
also attaches the two ambient subsets to construct their disjoint
sum, so the replay version charges the ambient interval. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
variable {m n : ℕ} {I : Type}

def sized (G : Finset I) (bound : Option ℕ) : Run ℕ :=
  let v := measure G
  .step v.val (v.work+896*(bound.getD v.val+1))

theorem sized_eq (G : Finset I) (bound : Option ℕ) :
    sized G bound = .step G.card (12*G.card+8+896*(bound.getD G.card+1)) := by
  simp only [sized,measure_eq,Run.step]

theorem sized_work (G : Finset I) (bound : Option ℕ)
    (h : G.card ≤ n) (h' : bound.getD G.card ≤ n) :
    (sized G bound).work ≤ listCost 1 n := by
  have hh := Nat.mul_le_mul_right (n+1) (show 2 ≤ limit n by unfold limit;omega)
  simp only [sized_eq,Run.step,listCost,Nat.mul_assoc 512]
  omega

end Rank2.Online.Batch
