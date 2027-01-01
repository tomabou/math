import UAuxRep
import UElim

/-! # Polynomial costs for one auxiliary arithmetic gate

The bound includes at most four dense polynomial operations, construction
of the convolution system, an elimination, a search for an unselected
column and the computation of the associated null vector.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

def auxFee (b : ℕ) := 10^7 * (b+1)^3

namespace FractionOps
open Fintype AuxPoly

def polyFee (b : ℕ) := 256 * (b+1)^2
def seekFee (n : ℕ) := n * (n * (0+12) + 2 + 12) + 2
def colFee (m n : ℕ) := n * (m * 48 + 16) + 2 + (n * 18 + 2)

def kernelFee (N m n : ℕ) := elimFee N + (seekFee n + colFee m n)
def systemFee (b : ℕ) := (3*b+1) * (2*b+2) * (6+12) + 2
def reductionFee (b : ℕ) := systemFee b + kernelFee (3*b+2) (3*b+1) (2*b+2)

theorem test_fee (b : ℕ) : card (Fin (b+1)) * (4+12) + 2 ≤ auxFee b := by
  rw [card_fin,auxFee]
  ring_nf
  omega

theorem product_fee (b : ℕ) :
    card (Fin (2*b+1)) * (card (Fin (b+1)) * 48 + 4 + 12) + 2 ≤ polyFee b := by
  rw [card_fin,card_fin,polyFee]
  ring_nf
  omega

theorem sum_fee (b : ℕ) :
    card (Fin (2*b+1)) * (6+12) + 2 ≤ polyFee b := by
  rw [card_fin,polyFee]
  ring_nf
  omega

theorem seek_fee {r n : ℕ} (h : r ≤ n) :
    n * (card (Fin r) * (0+12) + 2 + 12) + 2 ≤ seekFee n := by
  rw [card_fin,seekFee]
  gcongr

theorem rows (b : ℕ) : card (Row b) = 3*b+1 := card_fin _

theorem cols (b : ℕ) : card (Col b) = 2*b+2 := by
  rw [card_sum,card_fin]
  omega

theorem system_fee (b : ℕ) :
    card (Row b) * card (Col b) * (6+12) + 2 ≤ systemFee b := by
  rw [rows,cols,systemFee]

theorem kernel_fee (b : ℕ) :
    systemFee b + kernelFee (3*b+2) (card (Row b)) (card (Col b)) ≤ reductionFee b := by
  rw [rows,cols,reductionFee]

theorem gate_fee (b : ℕ) : 4 * polyFee b + reductionFee b ≤ auxFee b := by
  unfold reductionFee systemFee kernelFee elimFee seekFee colFee polyFee auxFee
  ring_nf
  omega

end FractionOps
end SymbolicRank.Uniform
