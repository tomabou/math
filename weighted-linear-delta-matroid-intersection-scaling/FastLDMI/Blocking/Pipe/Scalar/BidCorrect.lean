import FastLDMI.Blocking.Pipe.Scalar.Bid

/-! A successful bid exactly accounts for pointer decreases and for the single award. In an unsuccessful pass every active root had insufficient cash. -/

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

theorem receipt_claim (a : Search A F u m k c a₀) (y : u ∈ U) (z : choice ≠ some u) :
    Receipt A F U u m k c choice (claim u m c choice a₀).value := by
  have h := a.paid
  simp only [claim]
  split
  next g =>
    refine ⟨⟨a.before,a.covers,a.points,fun e => (e y).elim,fun _ => ⟨y,g.2.1⟩,
      by simp,?_⟩,?_,Or.inr ⟨rfl,g.1⟩⟩
    · simp only [toll,if_true]
      have := g.2.2
      omega
    · simp only;omega
  next g =>
    refine ⟨⟨a.before,a.covers,a.points,fun e => (e y).elim,fun e => (z e).elim,
      ?_,?_⟩,?_,Or.inl rfl⟩
    · intro i _ j
      rcases a.halted j with d|d
      · exact Or.inr ⟨d,lt_of_not_ge (fun t => g ⟨i,d,t⟩)⟩
      exact Or.inl d
    · simp only [toll,if_neg z]
      omega
    · simp only;omega

theorem receipt_ok (a : k ≤ n) (z : choice ≠ some u) :
    Receipt A F U u m k c choice (bid A F U u m k c choice).value := by
  unfold bid
  split
  next y => exact receipt_claim (search_ok a) y z
  next y =>
    refine ⟨⟨le_rfl,fun _ _ h => h,by simp,fun _ => ⟨rfl,rfl⟩,fun e => (z e).elim,
      fun _ s => (y s).elim,?_⟩,by simp,Or.inl rfl⟩
    simp [toll,z]

theorem mailed (a : Mail A F U u m k i choice c j other)
    {pick : Option (Fin n)} (d : pick = other ∨ pick = some v ∧ other = none)
    (z : u ≠ v) : Mail A F U u m k i choice c j pick := by
  rcases d with rfl|⟨rfl,rfl⟩
  · exact a
  refine ⟨a.lower,a.covers,a.points,a.still,?_,by simp,?_⟩
  · intro t
    exact (z (Option.some.inj t.symm)).elim
  · simp [a.price,toll,z.symm]

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
