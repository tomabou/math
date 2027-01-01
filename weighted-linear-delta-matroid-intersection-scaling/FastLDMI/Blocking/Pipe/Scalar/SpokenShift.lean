import FastLDMI.Blocking.Pipe.Scalar.Spoken

/-! One replay step preserves every genuinely reachable witness and freezes any new decision, provided answers agree on the selected indices. -/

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

def Agrees (D : Finset (Fin n)) (θ χ : CursorMap n) := ∀ i ∈ D, θ i = χ i

theorem Spoken.confirm (b : Spoken A D θ x₀ x₁ u)
    (a : Faithful A R χ x₀) (t : Agrees D θ χ) (d : u ∉ x₁.ask) :
    Confirm A R χ x₁ u := by
  constructor
  · intro e
    obtain ⟨y,_,z⟩ := b.miss e
    have l : u ∈ D := not_not.mp (mt y.mpr d)
    exact (z l).trans (t _ l)
  intro e
  obtain ⟨j,v,g,y⟩ := (b.hit e).2
  exact ⟨j,⟨a.known (mem_sdiff.mpr ⟨v.1,mt y.mpr d⟩),v.2⟩,g⟩

theorem Spoken.shift (b : Spoken A D θ x₀ x₁ u)
    (a : Faithful A R χ x₀) (t : Agrees D θ χ) (d : u ∈ x₀.ask) :
    Shift A R χ x₀ x₁ := by
  constructor
  · intro i h
    by_cases y : i = u
    · subst i;exact a.inner d
    exact (b.away i y).1.mpr h
  · intro i h
    by_cases y : i = u
    · subst i;exact d
    exact (b.away i y).2.1.mpr h
  · intro i
    by_cases y : i = u
    · subst i;exact b.lower
    exact (b.away i y).2.2.1.ge
  · intro i j e h
    by_cases y : i = u
    · subst i;exact b.covers j ⟨a.safe e.1,e.2⟩ h
    rw [← (b.away i y).2.2.1];exact h
  · exact fun i e => b.away i (fun y => e (y.symm ▸ d))
  intro i h e
  by_cases y : i = u
  · subst i;exact b.confirm a t e
  exact (e ((b.away i y).2.1.mp h)).elim

theorem Shift.transport (s : Shift A R χ x₀ x₁) (v : Faithful A R χ x₀)
    (i : Fin n) (d : i ∈ x₁.ask) :
    i ∈ R ↔ Reaches A R χ i (x₁.pos i) := by
  rw [v.via i (s.ask d)]
  refine or_congr Iff.rfl (exists_congr (fun j => ?_))
  exact ⟨fun t => ⟨t.1,s.covers _ _ t.1 t.2⟩,
    fun t => ⟨t.1,lt_of_lt_of_le t.2 (s.lower i)⟩⟩

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
