import FastLDMI.Blocking.Pipe.Scalar.Round

/-! Both genuine deaths and first crossings permanently leave the set of columns that can require local work. A live local winner may be revisited and is never charged as permanent. -/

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

theorem Round.discard (b : Round A R χ G x₀ D x₁ x₂) :
    Disjoint (remaining x₂) (lost x₀ x₁ ∪ urgent x₁) := by
  refine disjoint_left.mpr ?_
  intro i h t
  have d : x₁.pos i = 0 := by
    rcases mem_union.mp t with z|z
    · exact (b.first.lost z).2
    exact (mem_filter.mp z).2
  have y := Nat.eq_zero_of_le_zero ((b.second.shift.lower i).trans d.le)
  have w := (remains_iff.mp h).resolve_left (not_not.mpr y)
  rcases mem_union.mp t with z|z
  · exact (mem_sdiff.mp z).2 (b.first.faithful.inner (b.second.shift.ask w))
  exact disjoint_left.mp b.second.no w z

theorem Round.left_count (b : Round A R χ G x₀ D x₁ x₂) :
    (remaining x₂).card + ((lost x₀ x₁).card + (urgent x₁).card) ≤ (remaining x₀).card := by
  have d : Disjoint (lost x₀ x₁) (urgent x₁) := by
    refine disjoint_left.mpr (fun i y t => ?_)
    exact (mem_sdiff.mp y).2 (b.first.faithful.inner (urgent_sub _ t))
  rw [←card_union_of_disjoint d,←card_union_of_disjoint b.discard]
  apply card_le_card
  refine union_subset b.shift.stays ?_
  intro i y
  refine remains_iff.mpr (Or.inr (b.first.small b.batch ?_))
  rcases mem_union.mp y with t|t
  · exact mem_union.mpr (Or.inr t)
  exact mem_union.mpr (Or.inl (urgent_sub _ t))

def weight (x : Pulse n) := volume univ x.pos + n*(remaining x).card

theorem Round.rebate (b : Round A R χ G x₀ D x₁ x₂) :
    weight x₂ + motion x₀ x₁ + n*((lost x₀ x₁).card+(urgent x₁).card) ≤ weight x₀ := by
  have h := Nat.mul_le_mul_left n b.left_count
  rw [mul_add] at h
  have y := b.first.shift.vol univ
  have z := b.second.shift.vol univ
  unfold weight motion
  omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
