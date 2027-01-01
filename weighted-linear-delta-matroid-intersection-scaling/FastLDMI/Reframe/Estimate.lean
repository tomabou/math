import FastLDMI.Reframe.Price

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Reframe
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}
variable {N₀ : ℕ → Matrix V V K} {π : ℕ → V → ℤ} {g : Fin k → Action V K}
  {X : Store V K}
open Fold
local notation "ticket" => (Fold.labels s g π)
local notation "entries" => (Fold.expose v (Response.began w Q) s g (sheet s g π N₀ Q))
open Pulse
variable [DecidableEq K] {ε S Y b₁ c₁ : ℝ} {β R M H u p d : ℕ} {T : MM.Kernels}
open Conjugate
variable {x : Store V K}


theorem Costed.estimate (z : Costed n H M β R b₁ c₁ ε) (p u : ℕ) :
    500*(n+1)^2 + Forward.pivotCost b₁ c₁ ε H n p M u .short +
      fee b₁ c₁ ε H n M β R p u ≤ 640000*allowance β R M p := by
  obtain ⟨a,b,c⟩ := z.basic p
  obtain ⟨d,f⟩ := z.extra p u
  have l := (show 0 < (n+1)^2 by positivity).trans_le a
  have g : Peel.limit M β R p = 150000*allowance β R M p := by unfold Peel.limit allowance; ring
  simp only [fee,price,Prefer.fee,cost,Conjugate.fee,Conjugate.partCost,Conjugate.cost,
    Wipe.fee,g,replayFee,Thaw.cost,Former.sparseFee,Tier.Forced.calcFee,Tier.Forced.rate]
  linarith only [a,b,c,d,f,l,Nat.zero_le n,Nat.zero_le (n^2)]

end
end FastLDMI.Reframe
