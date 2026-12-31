import Rank2.OnlineDelay.View
import Rank2.OnlineDelay.Pull
import Rank2.OnlineDelay.Strip

/-! The two strip directions and the application of the pending
correction share the view evaluator. The parameters of each kernel
come exclusively from the dimensions, never from a logical witness. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Delay Internal
variable {s m : ℕ}

theorem line_fee (m : ℕ) : Listing.fee (Line m) ≤ 32 := by
  change 3 ≤ 32;decide

theorem fin_fee (m : ℕ) : Listing.fee (Fin m) ≤ 32 := by
  change 1 ≤ 32;decide

def loadEC (q : Kernel) (n p a d : ℕ) (σ : Fin s ↪ Fin m) :
    EC (load q n p a d σ) 65536 5123 :=
  let f := Bundle.atLine σ
  let r := fun _ : ℕ => steps d s
  .pair (colsEC q r (west m n p a) f (fin_fee _) (line_fee _))
    (.pair (colsEC q r (center m n p a) f (line_fee _) (line_fee _))
    (.pair (rowsEC q r (center m n p a) f (line_fee _) (line_fee _))
      (rowsEC q r (east m n p a) f (line_fee _) (fin_fee _))))

def totalEC (q : Kernel) (m n p b s a : ℕ) :
    EC (OnlineDelay.total q m n p b s a) 65536 3842 :=
  .pair (matrixEC q b s (west m n p a) (fin_fee _) (line_fee _))
    (.pair (matrixEC q b s (center m n p a) (line_fee _) (line_fee _))
      (matrixEC q b s (east m n p a) (line_fee _) (fin_fee _)))

def changeEC (z : Schemes) (q : Kernel) (n p a d : ℕ) (σ : Fin s ↪ Fin m) :
    EC (change z q n p a d σ) 65536 22528 := by
  let x : EC (prep σ n p a) 65536 48 := by emit_ec
  let y : EC (finish m n p a s) 65536 48 := by emit_ec
  exact (EC.keep (.seq .fst (loadEC q n p a d σ))
    (.keep (x.seq (shiftEC z n p σ)) y)).up (by decide)

end Rank2.OnlineDelay
