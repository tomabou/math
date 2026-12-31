import Rank2.OnlinePrime.Loops
import Rank2.Auto.Polynomial
import Rank2.Prime.FlashForm

/-! The five displacement tests are polynomials in one argument.
Only scalar coefficients are requested from the arithmetic trees. -/
set_option autoImplicit false
namespace Rank2.OnlinePrime
open Online Prime.Numeric.Flash
variable {m d : ℕ}

def forward (i : Fin 3) (p q : Fin 2) : EP (F i p q) := by
  rw [F]
  split <;> split <;> emit_ep

def backward (i : Fin 3) (p q : Fin 2) : EP (G i p q) := by
  rw [G]
  split <;> split <;> emit_ep

def mixed (i j : Fin 3) (p q : Fin 2) : EP (mix i j p q) := by
  emit_ep

def numeratorRun (i j : Fin 3) (p q : Fin 2) : EP (numerator i j p q) := by
  emit_ep [forward,backward,mixed]

def clearedRun : EP cleared := by
  emit_ep [numeratorRun]

def polynomialRun (r : Test) : EP (test r) := by
  refine Fin.cases ?_ (fun r => ?_) r
  · exact (by emit_ep : EP (A 1))
  refine Fin.cases ?_ (fun r => ?_) r
  · exact (by emit_ep : EP (B 1))
  refine Fin.cases ?_ (fun r => ?_) r
  · exact numeratorRun 1 2 1 0
  refine Fin.cases ?_ (fun r => ?_) r
  · exact clearedRun
  refine Fin.cases ?_ (fun r => Fin.elim0 r) r
  exact (by emit_ep : EP target)

end Rank2.OnlinePrime

