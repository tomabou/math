import FastLDMI.Blocking.Pipe.Scalar.LedgerWork

/-! Concrete traffic for one search. The cache arrays start with a reference to a shared zero vector. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

def execution (z : Service n V W K) (l : Ledger (Fin n) D) :=
  let a := prepare K n
  let y := z.run l a.value
  Result.mk y.value (callWith 1+a.cost+callWith 3+y.cost+produce 1)

variable {u : Buffer V W K} {a₀ : Aperture n V W} {l : Ledger (Fin n) D}
    {gas : ℕ}

theorem Rates.execution (v : Rates x C d) (e : n ≤ d.capacity) (r : u.pending.length ≤ d.globalRank)
    {A : Finset (Fin n)} (p : Ledger.Fresh ∅ l A) :
    stores (matrix u a₀) (execution (columnService x d u a₀) l).value A :=
  Service.serves (v.service u a₀ e r) p (by simp [stores])

theorem add_weight {u w h g U Z n : ℕ} (p : n ≤ U) (q : 1 ≤ U)
    (l : w*h ≤ g) (y : u ≤ 30*(n+1)+60) (t : Z*w ≤ 226000*U*a+5*w)
    (v : a*h ≤ 11*g) : (u+Z)*w*h ≤ 2500000*U*g := by
  have f : u+5 ≤ 130*U := by omega
  have m := Nat.mul_le_mul f l
  have t' := Nat.mul_le_mul_right h t
  have v' := Nat.mul_le_mul_left (226000*U) v
  calc
    _ = (u*w)*h+Z*w*h := by ring
    _ ≤ (u*w)*h+(226000*U*a+5*w)*h := Nat.add_le_add_left t' _
    _ = (u+5)*(w*h)+226000*U*(a*h) := by ring
    _ ≤ 130*U*g+226000*U*(11*g) := Nat.add_le_add m v'
    _ ≤ 2500000*U*g := by nlinarith

theorem execution_cost (v : Rates x C d) (e : n ≤ d.capacity)
    (r : u.pending.length ≤ d.globalRank)
    (s : Regulated d.levels d.trail (7*d.levels+3) gas l) (a₀ : Aperture n V W) :
    ((execution (columnService x d u a₀) l).cost+25)*d.bulk*d.levels ≤
    2500000*columnCost x C*(gas+d.trail) := by
  have p := (Nat.le_mul_of_pos_right d.capacity v.shape.positive).trans v.columns.area
  have t := Service.cost (v.service u a₀ e r) l (prepare K n).value
  have m := (ready_pay v.shape).trans (Nat.le_add_left d.trail gas)
  have k := prepare_cost (K:=K) n
  have j : callWith 1+(prepare K n).cost+callWith 3+produce 1+25 ≤ 30*(n+1)+60 := by
    scalar_charges
  have h := add_weight (e.trans p) v.columns.work m j t (volume v.shape s)
  unfold execution
  dsimp only
  convert h using 1
  ring

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
