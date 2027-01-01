import FastLDMI.Blocking.Pipe.Scalar.Sweep

/-! Invariant for a descending sweep. Processed vertices have settled accounts. The cash array contains exactly initial funds plus the messages of all processed vertices. -/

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

def Below (p : CursorMap n) := ∀ i, p i ≤ i.val

structure Inward (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ)
    (p h : CursorMap n) (S : Finset (Fin n)) (v : Sweep n) : Prop where
  fresh : ∀ i ∉ S, v.pos i = p i
  chosen : ∀ i, v.pick = some i → i ∈ S
  cash : ∀ i, v.cash i = h i + flow v.links v.out S i
  settled : ∀ i ∈ S, v.cash i = v.spent i + v.out i
  valid : ∀ i ∈ S, Mail A F U i m (p i) (v.pos i) (v.links i) (v.out i) (v.spent i) v.pick

theorem incoming (d : u ∉ S) (g : Inward A F U m p h S α₀) (i : Fin n) :
    (α₀.record u offer).cash i =
      h i + flow (α₀.record u offer).links (α₀.record u offer).out (insert u S) i := by
  rw [flow_insert d,←Nat.add_assoc]
  have t : flow (α₀.record u offer).links (α₀.record u offer).out S i =
      flow α₀.links α₀.out S i := by
    refine sum_congr rfl (fun x j => ?_)
    have n : x ≠ u := fun e => d (e ▸ j)
    simp only [edge,Sweep.record,Function.update_of_ne n]
  rw [t,← g.cash i]
  simp only [Sweep.record,edge,Function.update_self,paid_in]

theorem Mail.below (g : Mail A F U u m k i choice c j other)
    (d : k ≤ u.val) (t : choice = some v) : v < u := by
  have b := (g.points _ t).2
  have y := g.lower
  exact Fin.lt_def.mpr (by omega)

theorem held (g : Mail A F U u m k offer.pos offer.dest offer.out offer.spent other)
    (d : k ≤ u.val) (t : u ≤ v) :
    (α₀.record u offer).cash v = α₀.cash v := by
  have z : offer.dest ≠ some v := fun e => not_lt_of_ge t (g.below d e)
  simp only [Sweep.record,paid_in,if_neg z,Nat.add_zero]

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
