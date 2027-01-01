import FastLDMI.Blocking.Pipe.Tier.Choice

/-! A comparison of the two ranks controls both the short buffer and the direct toll. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Epoch
namespace Schedule
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {π : Plan} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

theorem picked (u : Useful n G M) (v : 0 < G) (l : G ≤ n)
    (w : n ≤ d.capacity) (m : 256*G ≤ d.successes)
    (a : Archive.Budget d x θ C)
    (j : Tall.Quick θ E x.base d.capacity d.globalRank (quarter x).value C) :
    let π := (plan E x d G).value
    Method d x θ C π M ∧ Tolerable d (lengthCharge π M) G := by
  have b := a.rates.shape
  have c := (u.square v l).trans w
  have y := w.trans a.rates.exactRanks.half.ge
  have t₀ := m.trans a.rates.exactRanks.square.ge
  have p : G ≤ d.localRank*d.localRank := by omega
  have p₀ : M ≤ d.globalRank :=
    Nat.mul_self_le_mul_self_iff.mp (by rw [←pow_two];exact c.trans a.rates.exactRanks.half.ge)
  simp only [plan]
  split
  next h =>
    have t := u.case y h
    have r : 16*M ≤ d.localRank := by
      apply Nat.mul_self_le_mul_self_iff.mp
      rw [show 16*M*(16*M)=256*M^2 by ring]
      exact (Nat.mul_le_mul_left _ t).trans t₀
    have q : (quarter x).value ≤ d.localRank :=
      Nat.mul_self_le_mul_self_iff.mp (j.half.root.le.trans (h.le.trans p))
    refine ⟨⟨a,j,Nat.mul_div_le _ _,p₀,Or.inr ⟨by simp only;omega,q⟩⟩,?_⟩
    simp only [Tolerable,lengthCharge]
    split
    · have : M = 0 := by omega
      rw [this,zero_mul]
      exact Nat.zero_le _
    simp
  next h =>
    refine ⟨⟨a,j,by simp,p₀,Or.inl rfl⟩,?_⟩
    simpa [lengthCharge,Tolerable] using u.pay y p (Nat.le_of_not_lt h)

end Schedule
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
