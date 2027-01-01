import FastLDMI.Blocking.Pipe.Scalar.Forecast

/-! A new selected root has a zero cursor. Every predecessor surviving the speculative deletions remains covered by the new upper bound. -/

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

abbrev Finished (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ)
    (d : Plan n) (y : Sweep n) :=
  Complete A (F \ d.D) (U \ d.D) m d.b d.h y

def after (d : Plan n) (y : Sweep n) (i : Fin n) (h : CursorMap n) : Plan n :=
  ⟨insert i d.D,y.pos,h⟩

theorem Tentative.covers (v : Tentative A F U p C β₀) (a : Finished A F U m β₀ α₀)
    (j i : Fin n) (e : A.yes (F \ β₀.D) j i) (w : i.val < p j) :
    i.val < α₀.pos j :=
  (a.atIndex j).covers _ e (v.tracks _ _ e w)

theorem Finished.picked (a : Finished A F U m β₀ α₀) (e : α₀.pick = some u) :
    u ∈ U ∧ u ∉ β₀.D :=
  mem_sdiff.mp ((a.atIndex _).admits e).1

theorem Tentative.after (v : Tentative A F U p C β₀) (a : Finished A F U m β₀ α₀)
    (e : α₀.pick = some u) (g : ∀ i, h i ≤ β₀.h i) :
    Tentative A F U p C (after β₀ α₀ u h) := by
  refine ⟨insert_subset (a.picked e).1 v.chosen,fun i =>
    le_trans (a.atIndex i).lower (v.lower i),fun i =>
    le_trans (a.atIndex i).lower (v.below i),?_,?_,fun i => le_trans (g i) (v.limit i)⟩
  · intro i t
    rcases mem_insert.mp t with rfl|d
    · exact ((a.atIndex _).admits e).2
    exact Nat.eq_zero_of_le_zero (le_trans (a.atIndex i).lower (v.exhausted _ d).le)
  intro j i y t
  refine v.covers a j i ⟨?_,y.2⟩ t
  have z := mem_sdiff.mp y.1
  exact mem_sdiff.mpr ⟨z.1,fun h => z.2 (mem_insert_of_mem h)⟩

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
