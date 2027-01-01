import FastLDMI.Blocking.Pipe.Scalar.ReplayTime

/-! An exhausted batch resolves all its selected roots after the first pass. A least unresolved selected vertex would have an even earlier unresolved selected predecessor. -/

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

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

theorem Replayed.trace (b : Replayed A R χ L D x₀ x₁) (d : u ∈ L) :
    Trace A D x₀.pos x₁ u := b.seen u (mem_univ _) d

theorem Replayed.resolved (b : Replayed A R χ L D x₀ x₁)
    (d : D ⊆ L) (g : exhausted A x₀.live x₀.pos D) : Disjoint x₁.ask D := by
  refine Finset.disjoint_left.mpr ?_
  intro i h t
  let Y := x₁.ask ∩ D
  have z : Y.Nonempty := ⟨i,mem_inter.mpr ⟨h,t⟩⟩
  let v := Y.min' z
  obtain ⟨y,w⟩ := mem_inter.mp (Y.min'_mem z)
  have a := b.trace (d w)
  have l : x₁.pos v ≠ 0 := fun p => (a.silent p).mp y w
  obtain ⟨j,e,r,f⟩ := a.follows l
  change x₁.pos v = j.val+1 at r
  have e₀ : A.yes x₀.live v j := ⟨b.shift.live e.1,e.2⟩
  have q := b.shift.lower v
  have p := b.faithful.bounded v
  have k := g v w j e₀ (by omega)
  have u : v ≤ j := Y.min'_le _ (mem_inter.mpr ⟨f.mp y,k⟩)
  omega

def lost (x y : Pulse n) := x.live \ y.live
def cut (x y : Pulse n) := y.ask ∪ lost x y
def urgent (x : Pulse n) := x.ask.filter (fun i => x.pos i = 0)

theorem Replayed.lost (b : Replayed A R χ L D x₀ x₁)
    (d : u ∈ lost x₀ x₁) : u ∈ D ∧ x₁.pos u = 0 := by
  have y := mem_sdiff.mp d
  have l : u ∈ L := by
    by_contra h
    exact y.2 ((b.fresh u (Or.inr h)).1.mp y.1)
  exact (b.trace l).gone y.2

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
