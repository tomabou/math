import FastLDMI.Blocking.Pipe.Scalar.Jobs

/-! A final earlier-slab block cursor is uniquely determined. The block count bounds every potential crossing, including those not yet activated. -/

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

structure Available (y : Inquiry n N V W K) (t δ : ℕ) : Prop where
  cost : y.table.Cost t δ
  enough : N ≤ y.table.width*y.steps
  steps : 0 < y.steps

def Answers (y : Inquiry n N V W K) (χ : CursorMap n) :=
  ∀ i, final y.table.width y.table.value y.table.active (y.slot i) (χ i)

theorem le_bound {j : Fin N} {width : ℕ} {P : Table N K} {act : Fin N → Bool}
    (a : final width P act j i) (d : bound width P act j k) : i ≤ k := by
  rcases a.2 with y|y
  · omega
  have := d _ y
  omega

theorem Available.top (g : Available ω₀ t δ) (j : Fin N) :
    bound ω₀.table.width ω₀.table.value ω₀.table.active j ω₀.steps := by
  rintro _ ⟨i,rfl,_⟩
  unfold chunkIndex
  rw [Nat.div_lt_iff_lt_mul g.cost.large,mul_comm]
  exact lt_of_lt_of_le i.isLt g.enough

theorem Answers.cap (a : Answers ω₀ χ) (g : Available ω₀ t δ) (i : Fin n) :
    χ i ≤ ω₀.steps := le_bound (a _) (g.top _)

theorem Answers.upper (a : Answers ω₀ χ) (d : ∀ i ∈ F, χ i ≤ p i)
    (j : Fin N) (h : j ∈ F.image ω₀.slot) :
    bound ω₀.table.width ω₀.table.value ω₀.table.active j (ω₀.padded p j) := by
  obtain ⟨i,e,rfl⟩ := mem_image.mp h
  rw [pad_slot]
  exact fun _ y => lt_of_lt_of_le ((a i).1 _ y) (d i e)

theorem Answers.nonzero (a : Answers ω₀ χ) (i : Fin n) :
    χ i ≠ 0 ↔ ∃ j, ω₀.table.active j = true ∧ ω₀.table.value (ω₀.slot i) j ≠ 0 := by
  constructor
  · intro h
    obtain ⟨j,_,g⟩ := (a i).2.resolve_left h
    exact ⟨j,g⟩
  rintro ⟨j,e⟩ y
  have z := (a i).1 _ ⟨j,rfl,e⟩
  omega

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
