import FastLDMI.Blocking.Pipe.Scalar.Pressure

/-! The second replay consumes all mandatory zero-position jobs. Their commitment does not depend on any other unresolved local predecessor. -/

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

abbrev Confirmed (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (x y : Pulse n) := Replayed A R χ (urgent x) (urgent x) x y

structure Round (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n) (G : ℕ)
    (x : Pulse n) (D : Finset (Fin n)) (y z : Pulse n) : Prop where
  batch : Batch A x.live x.ask x.pos G D
  first : Checked A R χ D x y
  second : Confirmed A R χ y z

theorem urgent_sub (x : Pulse n) : urgent x ⊆ x.ask := filter_subset _ _

theorem Confirmed.no (b : Confirmed A R χ x₀ x₁) :
    Disjoint x₁.ask (urgent x₀) := by
  apply b.resolved Subset.rfl
  intro j t i _ l
  rw [(mem_filter.mp t).2] at l
  omega

theorem confirm_ok (a : Faithful A R χ x₀) (e : Agrees (urgent x₀) θ χ) :
    Confirmed A R χ x₀ (replay A (urgent x₀) (urgent x₀) θ x₀).value :=
  replay_ok a (urgent_sub _) e

theorem Round.shift (b : Round A R χ G x₀ D x₁ x₂) : Shift A R χ x₀ x₂ :=
  b.first.shift.trans b.second.shift

def remaining (x : Pulse n) := univ.filter (fun i => x.pos i ≠ 0 ∨ i ∈ x.ask)

@[simp] theorem remains_iff : u ∈ remaining x₀ ↔ x₀.pos u ≠ 0 ∨ u ∈ x₀.ask := by
  simp [remaining]

theorem Shift.stays (b : Shift A R χ x₀ x₁) : remaining x₁ ⊆ remaining x₀ := by
  intro i t
  exact remains_iff.mpr ((remains_iff.mp t).imp
    (fun z e => z (Nat.eq_zero_of_le_zero ((b.lower i).trans e.le))) (fun q => b.ask q))

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
