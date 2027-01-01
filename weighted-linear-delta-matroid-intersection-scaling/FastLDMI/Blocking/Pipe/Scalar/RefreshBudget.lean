import FastLDMI.Blocking.Pipe.Scalar.SheetRate

/-! A telescoping certificate for any sequence of screen refreshes, including resets of previously speculated but uncommitted slots. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

def refreshBudget (d : Curve.Sizes) (t periods entries : ℕ) :=
  every d t*periods*meterScale d + marking d t*entries

def refreshPay (d : Curve.Sizes) (x : Curve.Schedule) (C p q : ℕ) :=
  p*(9200000*account x C*(Nat.log 2 (d.side+1)+1)) + q*(50000000*account x C)

theorem refresh_total {a b periods entries : ℕ}
    (h : Rates x C d) (p : periods ≤ a*d.successes) (q : entries ≤ b*d.capacity)
    (e : i*meterScale d ≤ refreshBudget d (checkCost x C) periods entries) :
    i ≤ refreshPay d x C a b := by
  apply (Nat.mul_le_mul_right_iff (meter_pos h.shape)).mp
  refine le_trans e (Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p))
    (Nat.mul_le_mul_left _ q)) ?_)
  rw [mul_left_comm (every d (checkCost x C)) a,
      mul_left_comm (marking d (checkCost x C)) b, fresh_all h, refreshPay,
      add_mul,←mul_assoc b]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (every_pay h))) _

theorem refreshBudget_next (d : Curve.Sizes) (t p e m : ℕ) :
    refreshBudget d t (p+1) (e+m) = every d t*meterScale d +
      refreshBudget d t p e + marking d t*m := by
  unfold refreshBudget
  ring

theorem refreshBudget_init (h : Curve.Balanced d) :
    Screen.total t d.successes (fun _ : Fin d.levels => Screen.blank d.side d.successes) ≤
    refreshBudget d t 0 d.capacity := by
  simp only [refreshBudget,mul_zero,zero_mul,zero_add]
  exact Screen.blank_mass (standard h)

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
