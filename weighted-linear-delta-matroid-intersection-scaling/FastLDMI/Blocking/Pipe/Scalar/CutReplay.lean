import FastLDMI.Blocking.Pipe.Scalar.Resolution

/-! Every possible predecessor that could have been chosen tentatively from the replay cut either disappeared in replay or remains unresolved. The cut is therefore stable even for speculative edges that point to dead rows. -/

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

abbrev Checked (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (D : Finset (Fin n)) (x y : Pulse n) :=
  Replayed A R χ x.ask D x y

theorem Checked.small (b : Checked A R χ D x₀ x₁)
    (a : Batch A x₀.live x₀.ask x₀.pos G D) : cut x₀ x₁ ⊆ x₀.ask :=
  union_subset b.shift.ask (fun _ h => a.small (b.lost h).1)

theorem Checked.positive (b : Checked A R χ D x₀ x₁) (d : u ∈ cut x₀ x₁)
    (e : x₁.pos u ≠ 0) : u ∈ x₁.ask := by
  rcases mem_union.mp d with q|q
  · exact q
  exact (e (b.lost q).2).elim

theorem Checked.barrier (b : Checked A R χ D x₀ x₁)
    (a : Batch A x₀.live x₀.ask x₀.pos G D) :
    Obstruction A x₀.live x₀.ask x₀.pos D (cut x₀ x₁) x₁.pos := by
  have h := b.small a
  refine ⟨h,fun i _ => b.shift.lower i,?_,?_⟩
  · intro i s y
    obtain ⟨j,e,g,t⟩ := (b.trace (h s)).follows y
    have l := t.mp (b.positive s y)
    have v := disjoint_left.mp (b.resolved a.small a.covers) l
    exact ⟨j,⟨mem_sdiff.mpr ⟨b.shift.live e.1,v⟩,e.2⟩,g⟩
  intro i s j e g t
  by_cases v : j ∈ x₁.live
  · have l := b.trace (h s)
    have z := l.covers j ⟨v,e.2⟩ g
    have y : x₁.pos i ≠ 0 := by omega
    obtain ⟨w,_,k,d⟩ := l.follows y
    have q : j = w := by omega
    subst w
    exact mem_union.mpr (Or.inl (d.mp (b.positive s y)))
  exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨e.1,v⟩))

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
