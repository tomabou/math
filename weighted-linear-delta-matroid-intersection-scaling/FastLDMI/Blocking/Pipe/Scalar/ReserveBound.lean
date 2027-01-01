import FastLDMI.Blocking.Pipe.Scalar.Reserve

/-! Summing the root bounds gives one slab width of slack, together with charges to permanently removed and newly crossing vertices. -/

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

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {choice other : Option (Fin n)} {offer : Bid n}

variable {α₀ α₁ : Sweep n}

variable {β₀ β₁ β₂ : Plan n}

theorem set_cost (S : Finset (Fin n)) (f : Fin n → Prop) [DecidablePred f] (m : ℕ) :
    (∑ j ∈ S, if f j then m else 0) = m*(S.filter f).card := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]

theorem residual_all (t : Obstruction A F U p β₀.D S q) (v : Tentative A F U p C β₀)
    (a : Finished A F U m β₀ α₀) (y : α₀.pick = none) :
    roots α₀.links α₀.out S ≤ reserve m C S β₀.D q := by
  refine le_trans (sum_le_sum (residual t v a y)) ?_
  simp only [sum_add_distrib,sum_const,smul_eq_mul,set_cost]
  have d : S.filter (fun j => j ∈ β₀.D) = S ∩ β₀.D := by ext;simp
  have c : S.filter (fun j => j ∉ β₀.D ∧ q j = 0) = demanded S β₀.D q := by
    ext;simp [demanded,and_assoc]
  rw [d,c,mul_comm S.card]
  have e : S.card ≤ n := by simpa using card_le_univ S
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ e) _) _

theorem settle (t : Obstruction A F U p β₀.D S q) (v : Tentative A F U p C β₀)
    (a : Finished A F U m β₀ α₀) (y : α₀.pick = none) :
    volume S β₀.h + m*volume S q ≤ m*volume S β₀.b + reserve m C S β₀.D q := by
  have h := a.balanced.cut (t.closes v a Subset.rfl)
  have b := a.toll_free (S:=S) y
  have r := residual_all t v a y
  have l : m*volume S q ≤ m*volume S α₀.pos :=
    Nat.mul_le_mul_left _ (sum_le_sum (t.lower v a Subset.rfl))
  omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
