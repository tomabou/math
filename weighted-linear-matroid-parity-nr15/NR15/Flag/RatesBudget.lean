import NR15.Flag.RatesHull
import NR15.Flag.RatesTail
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

open Matrix Finset Front Branched NR53.Repair.Actual.Forest Observed
open NR15 NR15.Root NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {n d p N H R h t T b k Q₁ Q₂ W : ℕ}


open Ledger

theorem rates (a : Rail.Scale n d p N H R h t T) (bpos : 1 ≤ b)
    (bh : b ≤ H) (w : W*H*H ≤ 2*N*b) (dt : 0 < δ) :
    Rates δ n d N H R T b k Q₁ Q₂ W := by
  have z := plan a bh w
  have one (x : ℝ) (e : x ≤ size N H R b k Q₁ Q₂) :
      x ≤ tax δ N H R b k Q₁ Q₂ := cover dt (Y:=1) (by rwa [one_mul]) (by norm_num)
  refine ⟨?_,cover₂ dt z.load (by norm_num),cover dt z.lower (by norm_num),
    fun u p g => cover₂ dt (z.upper u p g) (by norm_num),z.expense dt,?_,
    one _ (z.n_le.trans z.N_size),logFactor_mono (by omega)⟩
  · refine ⟨cover₂ dt z.panel (by norm_num),cover₂ dt (z.labels bpos) (by norm_num),
      one _ z.board,cover dt z.steps (by norm_num),cover dt z.trials (by norm_num),
      cover dt z.center (by norm_num),z.hull dt (by omega),z.hull dt (by omega),
      logFactor_mono ?_,logFactor_mono (by omega)⟩
    unfold allot
    have := z.tall
    omega
  · apply cover₂ dt (Y:=16) _ (by norm_num)
    linarith only [z.provision (k:=k) (Q₁:=Q₁) (Q₂:=Q₂)]

end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
