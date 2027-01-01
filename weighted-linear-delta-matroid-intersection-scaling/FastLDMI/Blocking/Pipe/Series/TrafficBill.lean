import FastLDMI.Blocking.Pipe.Series.Bill

/-! Instantiate the invoice estimate for the comparison stack using delayed slab reads. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace Fuel
variable {p requests roots ticks names extra depth limit gas W num runs : ℕ}

variable {A : Table N K} {bs : List (Bid D (Fin N) K)} {cap : ℕ}
    {vs : List Census} {y : Spool.Bill (Fin N)}
    {out : Bank.Schedule (D₀:=D) (numericOrder N) A S T φ d.side d.levels cap}

def Charged (A : Table N K) (S T : Finset (Fin N)) (φ : Fin N → Fin N)
    (d : Curve.Sizes) (cap : ℕ) (bs : List (Bid D (Fin N) K))
    (out : Bank.Schedule (D₀:=D) (numericOrder N) A S T φ d.side d.levels cap)
    (vs : List Census) (y : Spool.Bill (Fin N)) :=
  Timed false (Bank.machine (numericOrder N) φ cap) A S T (Bank.list (Fintype.card (Fin N)) cap)
    (Bank.ports _ cap) cap (Bank.rows (T \ S) d.side d.levels)
    (Bank.stampAt _ cap) bs out vs y

theorem traffic (h : Curve.Balanced d) (a : Charged A S T φ d cap bs out vs y)
    (b : Bank.Period (numericOrder N) A S T φ d.side d.levels cap bs out) :
    totalGas d.levels d.trail (7*d.levels+3) y ≤
      25000*units d (invoices (T \ S) φ out.paid).card out.size := by
  obtain ⟨v,u,_⟩ := a.size
  rw [Bank.rows_length] at v
  simp only [Ending.volume,Bank.rows_length] at u
  have m : (vs.map freight).sum ≤ 24000*units d (invoices (T \ S) φ out.paid).card out.size := per_load h v u
  apply total h
  · have q := a.ticks
    have k := b.log.2.1
    omega
  · simpa using a.full
  exact card_le_card a.columns

theorem calls (h : Curve.Balanced d) :
    maxCalls d.trail (7*d.levels+3) gas ≤ 10*(gas+d.trail) := by
  unfold maxCalls
  apply Nat.div_le_of_le_mul
  rw [←mul_assoc d.trail]
  have z := depth_le h
  have y := h.top
  exact Nat.mul_le_mul_right _ (by omega)

theorem weight (h : Curve.Balanced d)
    (t : totalGas d.levels d.trail (7*d.levels+3) y ≤ 25000*units d roots requests) :
    y.ticks ≤ 25000*units d roots requests := by
  unfold totalGas Spool.Bill.gas at t
  omega

end Fuel

end
end FastLDMI.Blocking.Tree
