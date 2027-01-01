import UTinyPlan
import TinyBounds

/-!
# Instruction bounds for the uniform active solver

The two short scans cost O((N+1)^5). A single search along a line
has at most 256 (N+1)^3 trials, each with a quadratic preservation
test. There are at most N² changes of centre.
-/
open Fintype
set_option autoImplicit false
namespace SymbolicRank.Uniform

def tinyFee (N : ℕ) := 10^25 * (N+1)^7

namespace ShortProbe

def singleFee := 10^9
def scalarFee (N : ℕ) := 10^18 * (N+1)^5
def directedFee (N : ℕ) := 10^15 * (N+1)^5
def lineTrialFee (N : ℕ) := 3*10^9 * (N+1)^2
def linesFee (N : ℕ) := 10^12 * (N+1)^5
def roundFee (N : ℕ) := scalarFee N + (directedFee N + linesFee N)
def stepFee (N : ℕ) := 10^25 * (N+1)^5

variable {I : Type} [Fintype I] {N q : ℕ}

theorem scalar_bound (hn : card I ≤ N) :
    card (Five I) * (singleFee+12) + 2 ≤ scalarFee N := by
  have eq : card (Five I) = (1 + card I * 42)^5 := by
    simp only [Five,Three,Piece,Pair,card_sum,card_prod,card_fin]
    ring
  rw [eq]
  calc
    _ ≤ (1+N*42)^5 * (singleFee+12) + 2 := by gcongr
    _ ≤ _ := by
      unfold singleFee scalarFee
      ring_nf
      omega

theorem directed_bound (hn : card I ≤ N) :
    card (Directed I) * (singleFee+12) + 2 ≤ directedFee N := by
  have eq : card (Directed I) = (card I)^2 * (1 + card I * 42)^3 := by
    simp only [Directed,Three,Piece,Pair,card_sum,card_prod,card_fin]
    ring
  rw [eq]
  calc
    _ ≤ N^2 * (1+N*42)^3 * (singleFee+12) + 2 := by gcongr
    _ ≤ _ := by
      unfold singleFee directedFee
      ring_nf
      omega

theorem oneLine_bound (hn : card I ≤ N) :
    (card I * 18 + 2) + (singleFee + (card (I × I) * (singleFee+12) + 2))
      ≤ lineTrialFee N := by
  rw [card_prod]
  calc
    _ ≤ (N*18+2) + (singleFee + (N*N*(singleFee+12) + 2)) := by gcongr
    _ ≤ _ := by
      unfold singleFee lineTrialFee
      ring_nf
      omega

theorem lines_bound (hq : q ≤ 256*(N+1)^3) :
    card (Fin q) * (lineTrialFee N + 12) + 2 ≤ linesFee N := by
  rw [card_fin]
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) _)
  unfold lineTrialFee linesFee
  ring_nf
  omega

theorem step_bound (hn : card I ≤ N) :
    4 + (10^6*(N+1)^3 + (roundFee N + (card I * 18 + 2))) ≤ stepFee N := by
  unfold roundFee scalarFee directedFee linesFee stepFee
  ring_nf
  omega

theorem total_bound (N : ℕ) : (N^2+1)*stepFee N ≤ tinyFee N := by
  unfold stepFee tinyFee
  ring_nf
  omega

end ShortProbe
end SymbolicRank.Uniform
