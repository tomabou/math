import FastLDMI.Blocking.Pipe.Scalar.SpokenTruth

/-! The transcript keeps the maximal live predecessor and the reason for each disappearance. It survives subsequent visits to higher indices. -/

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

structure Trace (A : Readout n I K) (D : Finset (Fin n)) (p : CursorMap n)
    (x : Pulse n) (i : Fin n) : Prop where
  covers : ∀ j, A.yes x.live i j → j.val < p i → j.val < x.pos i
  gone : i ∉ x.live → i ∈ D ∧ x.pos i = 0
  silent : x.pos i = 0 → (i ∈ x.ask ↔ i ∉ D)
  follows : x.pos i ≠ 0 →
    ∃ j, A.yes x.live i j ∧ x.pos i = j.val+1 ∧ (i ∈ x.ask ↔ j ∈ x.ask)

theorem Spoken.trace (b : Spoken A D θ x₀ x₁ u) (a : Faithful A R χ x₀)
    (t : Agrees D θ χ) (d : u ∈ x₀.ask) (v : p u = x₀.pos u) :
    Trace A D p x₁ u := by
  have s := b.shift a t d
  constructor
  · intro j e h
    rw [v] at h
    exact b.covers _ ⟨s.live e.1,e.2⟩ h
  · intro y
    have w := not_not.mp (mt (fun h => (b.hit h).1) y)
    exact ⟨not_not.mp (fun h => y ((b.miss w).2.1.mpr (Or.inl h))),w⟩
  · exact fun w => (b.miss w).1
  intro h
  obtain ⟨j,g,e,z⟩ := (b.hit h).2
  have w := s.lower u
  have y := a.bounded u
  have x := b.away j (show j ≠ u by omega)
  exact ⟨j,⟨x.1.mp g.1,g.2⟩,e,z.trans x.2.1⟩

theorem Trace.retain (v : Trace A D p x₀ u) (a : Below x₀.pos)
    (s : x₁.live ⊆ x₀.live) (b : ∀ j, j ≤ u → Same x₀ x₁ j) : Trace A D p x₁ u := by
  obtain ⟨l,q,r,_⟩ := b _ le_rfl
  constructor
  · intro j e t
    rw [←r]
    exact v.covers _ ⟨s e.1,e.2⟩ t
  · intro y
    rw [←r]
    exact v.gone (mt l.mp y)
  · rw [←r,←q]
    exact v.silent
  intro h
  rw [←r] at h
  obtain ⟨j,g,e,z⟩ := v.follows h
  have y := a u
  have x := b j (by omega)
  exact ⟨j,⟨x.1.mp g.1,g.2⟩,r.symm.trans e,q.symm.trans (z.trans x.2.1)⟩

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
