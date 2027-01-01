import FastLDMI.Blocking.Pipe.Scalar.CutReplay

/-! On the cut, every selected root is actually dead. Its opening credit cancels the reserve. The other zero positions are exactly the mandatory jobs. -/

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

theorem Checked.parts (b : Checked A R χ D x₀ x₁)
    (a : Batch A x₀.live x₀.ask x₀.pos G D) :
    (cut x₀ x₁).card = x₁.ask.card + (lost x₀ x₁).card ∧
    cut x₀ x₁ ∩ D = lost x₀ x₁ ∧ demanded (cut x₀ x₁) D x₁.pos = urgent x₁ := by
  have g := b.resolved a.small a.covers
  have h : lost x₀ x₁ ⊆ D := fun _ t => (b.lost t).1
  have z := disjoint_of_subset_right h g
  refine ⟨card_union_of_disjoint z,?_,?_⟩
  · ext i
    rw [cut,mem_inter,mem_union]
    exact ⟨fun y => y.1.resolve_left (fun t => disjoint_left.mp g t y.2),
      fun y => ⟨Or.inr y,h y⟩⟩
  have e : cut x₀ x₁ \ D = x₁.ask := by
    ext i
    rw [cut,mem_sdiff,mem_union]
    exact ⟨fun y => y.1.resolve_right (fun t => y.2 (h t)),
      fun y => ⟨Or.inl y,disjoint_left.mp g y⟩⟩
  rw [demanded,e]
  rfl

def motion (x y : Pulse n) := volume univ x.pos - volume univ y.pos

theorem Shift.motion (a : Shift A R χ x₀ x₁) (S : Finset (Fin n)) :
    volume S x₀.pos ≤ volume S x₁.pos + Activation.motion x₀ x₁ := by
  have e : volume S x₀.pos - volume S x₁.pos ≤ volume univ x₀.pos - volume univ x₁.pos := by
    have t (Q : Finset (Fin n)) : volume Q x₀.pos - volume Q x₁.pos =
        ∑ i ∈ Q, (x₀.pos i - x₁.pos i) := by
      exact (Finset.sum_tsub_distrib Q (fun i _ => a.lower i)).symm
    rw [t,t]
    exact sum_le_sum_of_subset (subset_univ _)
  unfold Activation.motion;omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
