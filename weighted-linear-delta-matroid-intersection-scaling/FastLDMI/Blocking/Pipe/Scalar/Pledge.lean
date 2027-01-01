import FastLDMI.Blocking.Pipe.Scalar.ForecastRun

/-! The batch exhausts every local predecessor of its selected roots except for other selected roots. Every replay obstruction pays for its surviving credit. -/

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

def exhausted (A : Readout n I K) (F : Finset (Fin n)) (p : CursorMap n)
    (D : Finset (Fin n)) :=
  ∀ j ∈ D, ∀ i, A.yes F j i → i.val < p j → i ∈ D

structure Pledge (A : Readout n I K) (F U : Finset (Fin n)) (p : CursorMap n)
    (C m k : ℕ) (d : Plan n) (D : Finset (Fin n)) : Prop where
  incr : d.D ⊆ D
  decr : D ⊆ U
  size : D.card + 1 ≤ d.D.card + k
  covers : exhausted A F p D
  cut : ∀ S q, Obstruction A F U p D S q →
    volume S d.h + m*volume S q + m*n*(S ∩ d.D).card ≤
      m*volume S d.b + m*n*(S ∩ D).card + reserve m C S D q

theorem settled (v : Tentative A F U p C β₀) (a : Finished A F U m β₀ α₀)
    (g : α₀.pick = none) : Pledge A F U p C m (k+1) β₀ β₀.D := by
  refine ⟨Subset.rfl,v.chosen,by omega,?_,?_⟩
  · intro j y i w z
    by_contra t
    have s := v.tracks j i ⟨mem_sdiff.mpr ⟨w.1,t⟩,w.2⟩ z
    rw [v.exhausted _ y] at s
    omega
  intro S q t
  have := settle t v a g
  omega

theorem pledge_more (v : Tentative A F U p C β₀) (a : Finished A F U m β₀ α₀)
    (g : α₀.pick = some u) (z : Pledge A F U p C m k (promote β₀ α₀ u).value D) :
    Pledge A F U p C m (k+1) β₀ D := by
  have l := (promoted v a g).2
  have w : β₀.D ⊆ D := (subset_insert _ _).trans z.incr
  have y := (a.picked g).2
  refine ⟨w,z.decr,?_,z.covers,?_⟩
  · have r : D.card + 1 ≤ (insert u β₀.D).card + k := z.size
    rw [card_insert_of_notMem y] at r
    omega
  intro S q t
  have e := z.cut S q t
  have r := l.cut (t.closes v a w)
  have b := a.ticket g y S
  rw [show (promote β₀ α₀ u).value.b = α₀.pos from rfl,
      show (promote β₀ α₀ u).value.D = insert u β₀.D from rfl] at e
  omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
