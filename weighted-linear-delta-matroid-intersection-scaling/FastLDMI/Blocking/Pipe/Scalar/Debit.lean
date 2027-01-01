import FastLDMI.Blocking.Pipe.Scalar.Obstruction

/-! On any cut, total charges telescope to a weighted prefix decrease plus exactly one toll for each selected vertex of that cut. -/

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

theorem Complete.debit (a : Complete A F U m p h α₀) (S : Finset (Fin n)) :
    volume S α₀.spent + m*volume S α₀.pos =
    m*volume S p + ∑ i ∈ S, toll n m i α₀.pick := by
  simp only [volume,mul_sum,←sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [(a.atIndex i).price,Nat.mul_sub,Nat.add_right_comm]
  rw [Nat.sub_add_cancel (Nat.mul_le_mul_left _ (a.atIndex i).lower)]

theorem Complete.toll_free (a : Complete A F U m p h α₀) (g : α₀.pick = none) :
    volume S α₀.spent + m*volume S α₀.pos = m*volume S p := by
  rw [a.debit]
  simp [toll,g]

theorem Complete.winner (a : Complete A F U m p h α₀) (g : α₀.pick = some u)
    (S : Finset (Fin n)) :
    volume S α₀.spent + m*volume S α₀.pos = m*volume S p + if u ∈ S then m*n else 0 := by
  rw [a.debit]
  simp [toll,g]

theorem Complete.ticket (a : Complete A F U m p h α₀) (g : α₀.pick = some u)
    (d : u ∉ D) (S : Finset (Fin n)) :
    volume S α₀.spent + m*volume S α₀.pos + m*n*(S ∩ D).card =
      m*volume S p + m*n*(S ∩ insert u D).card := by
  rw [a.winner g]
  by_cases z : u ∈ S
  · have y : S ∩ insert u D = insert u (S ∩ D) := by ext;simp;grind
    rw [if_pos z,y,card_insert_of_notMem (by simp [d]),Nat.mul_succ]
    omega
  have y : S ∩ insert u D = S ∩ D := by ext;simp;grind
  rw [if_neg z,y,Nat.add_zero]

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
