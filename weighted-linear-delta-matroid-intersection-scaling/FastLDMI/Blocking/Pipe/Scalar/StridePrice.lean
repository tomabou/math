import FastLDMI.Blocking.Pipe.Scalar.RefundPass

/-! A loop may charge a fixed term per index and also consume a nonnegative state potential. This prices the same evaluation as the loop invariant. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

theorem stride_bill {step : Fin n → Y → Result Y} {Φ : Y → ℕ}
    (h : ∀ i y, (step i y).cost + Φ (step i y).value ≤ m + Φ y)
    (xs : List (Fin n)) (y : Y) :
    (stride step xs y).cost + Φ (stride step xs y).value ≤
      (m+24)*xs.length+5 + Φ y := by
  induction xs generalizing y with
  | nil => simp only [stride];scalar_charges
  | cons i xs ih =>
    have e := ih (step i y).value
    have t := h i y
    simp only [stride,List.length_cons,Nat.mul_add,mul_one]
    scalar_charges

theorem vol_change (f : CursorMap n) (i : Fin n) (k : ℕ) :
    volume univ (Function.update f i k) + f i = volume univ f + k := by
  let r := univ.erase i
  have v : i ∉ r := notMem_erase _ _
  have z : insert i r = univ := insert_erase (mem_univ _)
  have w : volume r (Function.update f i k) = volume r f := by
    exact sum_congr rfl (fun i h => Function.update_of_ne (mem_erase.mp h).1 ..)
  rw [←z,volume,volume,sum_insert v,sum_insert v,Function.update_self]
  unfold volume at w
  rw [w];omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
