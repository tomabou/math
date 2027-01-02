import NR15.Root.MdOutcomes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby

open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root NR15.Root.Slice NR15.Root.Weave Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n N H a b i j k m p q s : ℕ}
  {χ ψ : Fin n → Bool} {L U V : Set (Fin n)} {v : Bool} {ζ : Fin n}
  {μ ν : Replace.Packet F} {c d : Upper (Fin n)}

/-- A price test independent of the identity of the central axis. -/
def score (N H : ℕ) (χ : Fin n → Bool) (L : Set (Fin n)) (j : Bool) : ℤ :=
  N*(dark χ L - if j then 1 else -1) +
    ∑ i : Fin n, if i ∈ L then (↑(H*H):ℤ) else 0

/-- In addition to large slots, record every slot meeting the specified
part of the previous hidden region. -/
def charged (N H x : ℕ) (χ : Fin n → Bool) (U L : Set (Fin n)) (j : Bool) : Prop :=
  (↑(N*x):ℤ) < score N H χ L j ∨ ¬Disjoint L U

theorem score_at : score N H χ L (χ ζ) = sizeAt N H χ L ζ := rfl

theorem charged_marked [NeZero n] :
    charged N H b χ U (Old.area n μ k) (χ (Old.pin n μ k)) ↔
    Weave.marked N H b χ μ k ∨ ¬Disjoint (Old.area n μ k) U := by rfl

theorem charged_mono (h : a ≤ b) (w : U ⊆ V) (e : charged N H b χ U L v) :
    charged N H a χ V L v := by
  rcases e with e | e
  · exact .inl (lt_of_le_of_lt (by exact_mod_cast Nat.mul_le_mul_left N h) e)
  · exact .inr fun z => e (z.mono_right w)

theorem charged_match [NeZero n] (e : Weave.Match χ μ i ψ ν j) :
    charged N H b χ U (Old.area n μ i) (χ (Old.pin n μ i)) ↔
      charged N H b ψ U (Old.area n ν j) (ψ (Old.pin n ν j)) := by
  rw [charged_marked,charged_marked,e.exact,e.area]


end NR15.Flag.Lobby
