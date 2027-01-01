import FastLDMI.Blocking.Pipe.Scalar.SpokenShift

/-! The mask of possible columns stays between actual truth and the union of truth with the unresolved set. Decisions therefore remain valid even when a later observation removes a tentative predecessor. -/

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

theorem Spoken.safe (b : Spoken A D θ x₀ x₁ u)
    (a : Faithful A R χ x₀) (t : Agrees D θ χ) (d : u ∈ x₀.ask) (s : u ∈ R) :
    u ∈ x₁.live := by
  by_cases e : x₁.pos u = 0
  · apply (b.miss e).2.1.mpr
    by_cases h : u ∈ D
    · right
      rw [t _ h]
      rcases (a.via _ d).mp s with r|⟨i,v,r⟩
      · exact r
      have := b.covers i ⟨a.safe v.1,v.2⟩ r
      omega
    exact Or.inl h
  exact (b.hit e).1

theorem Spoken.known (b : Spoken A D θ x₀ x₁ u)
    (a : Faithful A R χ x₀) (t : Agrees D θ χ) (d : u ∈ x₀.ask)
    (s : u ∈ x₁.live) (z : u ∉ x₁.ask) : u ∈ R := by
  apply (a.via _ d).mpr
  by_cases e : x₁.pos u = 0
  · obtain ⟨y,w,_⟩ := b.miss e
    have l : u ∈ D := not_not.mp (mt y.mpr z)
    left
    rw [←t _ l]
    exact (w.mp s).resolve_left (not_not.mpr l)
  obtain ⟨j,v,r⟩ := (b.confirm a t z).2 e
  exact Or.inr ⟨j,v,lt_of_lt_of_le (by omega) b.lower⟩

theorem Spoken.preserves (b : Spoken A D θ x₀ x₁ u)
    (a : Faithful A R χ x₀) (t : Agrees D θ χ) (d : u ∈ x₀.ask) :
    Faithful A R χ x₁ := by
  have s := b.shift a t d
  refine ⟨?_,?_,?_,fun i => (s.lower i).trans (a.bounded i),s.transport a⟩
  · intro i e
    by_cases y : i = u
    · subst i
      by_cases p : x₁.pos u = 0
      · exact (b.miss p).2.1.mpr (Or.inl ((b.miss p).1.mp e))
      exact (b.hit p).1
    exact (b.away i y).1.mp (a.inner (s.ask e))
  · intro i e
    by_cases y : i = u
    · subst i;exact b.safe a t d e
    exact (b.away i y).1.mp (a.safe e)
  intro i e
  obtain ⟨l,r⟩ := mem_sdiff.mp e
  by_cases y : i = u
  · subst i;exact b.known a t d l r
  exact a.known (mem_sdiff.mpr ⟨s.live l,mt (b.away i y).2.1.mp r⟩)

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
