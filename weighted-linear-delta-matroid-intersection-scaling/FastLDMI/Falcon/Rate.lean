import FastLDMI.Falcon.Enter

namespace FastLDMI.Falcon
open Arms
theorem cubic (n : ℕ) : rate n ≤ 16000000000000000000 * (n+1)^3 := by
  unfold rate fee budget Dale.fee Dale.rate Lagoon.rate Quay.price Dune.bill
    Dune.fee Dune.rate Quay.budget Cove.rate Brook.rate TJ.Many.Extended.cost
    TJ.BuildMany.cost TJ.Extended.cost TJ.Tree.work TJ.Tree.port TJ.Seed.budget DNS.rate
  ring_nf
  omega

theorem polynomial : ∃ μ : ℕ, ∀ n, rate n ≤ μ*(n+1)^μ := by
  refine ⟨16000000000000000000,fun n => (cubic n).trans (Nat.mul_le_mul_left _ ?_)⟩
  exact Nat.pow_le_pow_right (by omega) (by omega)

end FastLDMI.Falcon
