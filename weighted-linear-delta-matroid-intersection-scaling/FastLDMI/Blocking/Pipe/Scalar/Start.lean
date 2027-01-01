import FastLDMI.Blocking.Pipe.Scalar.LocalScene

/-! The prior cursors need only bound surviving predecessors. In particular the diagonal readout may contain arbitrary data outside the surviving rows. -/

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

open Pointer
variable {N : ℕ}

namespace Inquiry

variable {ω₀ : Inquiry n N V W K}

variable {P : Finset (Fin n)}

structure Ground (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (P S : Finset (Fin n)) (p : CursorMap n) : Prop where
  below : Below p
  source : S ⊆ R
  allowed : R ⊆ P
  condition : ∀ i ∈ P \ S, i ∈ R ↔ Reaches A R χ i (p i)

theorem Ground.ext_only (a : Ground A R χ P S p) (t : Agrees (distant P S p) θ χ)
    (d : u ∈ distant P S p) : u ∈ R ↔ θ u ≠ 0 := by
  obtain ⟨q,z⟩ := mem_filter.mp d
  rw [t _ d,a.condition u q,z]
  simp [Reaches]

theorem Ground.valid (a : Ground A R χ P S p) (t : Agrees (distant P S p) θ χ) :
    Faithful A R χ (start P S p θ) := by
  refine ⟨?_,?_,?_,a.below,fun i e => a.condition i (mem_filter.mp e).1⟩
  · exact fun i e => mem_union.mpr (Or.inl (mem_union.mpr (Or.inr e)))
  · intro i e
    by_cases d : i ∈ S
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl d)))
    have h := mem_sdiff.mpr ⟨a.allowed e,d⟩
    by_cases l : p i = 0
    · have y : i ∈ distant P S p := mem_filter.mpr ⟨h,l⟩
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨y,(a.ext_only t y).mp e⟩))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨h,l⟩))))
  intro i e
  obtain ⟨v,w⟩ := mem_sdiff.mp e
  rcases mem_union.mp v with y|y
  · exact a.source ((mem_union.mp y).resolve_right w)
  obtain ⟨q,z⟩ := mem_filter.mp y
  exact (a.ext_only t q).mpr z

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
