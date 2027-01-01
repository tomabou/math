import FastLDMI.Blocking.Pipe.Scalar.RouteCost

/-! Adaptive switching to the earlier row blocks. Parent links transfer unused integral credit. A cut inequality holds on any set closed under parents. -/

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

abbrev Links (n : ℕ) := Fin n → Option (Fin n)

def earlier (l : Links n) := ∀ i j, l i = some j → j < i

def closed (l : Links n) (s : Finset (Fin n)) :=
  ∀ i ∈ s, ∀ j, l i = some j → j ∈ s

def edge (l : Links n) (f : CursorMap n) (i j : Fin n) :=
  if l i = some j then f i else 0

def flow (l : Links n) (f : CursorMap n) (s : Finset (Fin n)) (j : Fin n) :=
  ∑ i ∈ s, edge l f i j

def volume (s : Finset (Fin n)) (f : CursorMap n) := ∑ i ∈ s, f i

def roots (l : Links n) (f : CursorMap n) (s : Finset (Fin n)) :=
  ∑ i ∈ s, if l i = none then f i else 0

theorem flow_insert (d : u ∉ S) (v : Fin n) :
    flow links f (insert u S) v = flow links f S v + edge links f u v := by
  rw [flow,sum_insert d,Nat.add_comm];rfl

theorem edge_sum (a : closed links S) (d : u ∈ S) :
    (∑ j ∈ S, edge links f u j) + (if links u = none then f u else 0) = f u := by
  cases h : links u with
  | none => simp [edge,h]
  | some j => simp [edge,h,eq_comm,a _ d _ h]

theorem local_sum (a : closed links S) :
    (∑ j ∈ S, flow links f S j) + roots links f S = volume S f := by
  simp only [flow,roots,volume]
  rw [sum_comm,←sum_add_distrib]
  exact sum_congr rfl (fun i m => edge_sum a m)

def Balanced (l : Links n) (old paid out : CursorMap n) :=
  ∀ i, old i + flow l out univ i = paid i + out i

theorem Balanced.cut (a : Balanced links h p f) (d : closed links S) :
    volume S h ≤ volume S p + roots links f S := by
  have y := local_sum (f:=f) d
  have e : volume S h + (∑ j ∈ S,flow links f S j) ≤ volume S p + volume S f := by
    simp only [volume,←sum_add_distrib]
    refine sum_le_sum (fun i _ => ?_)
    rw [←a i]
    exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ S)) _
  omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
