import FastLDMI.Blocking.Pipe.Tier.Interval

/-! Pure input contract used by the compressed dynamic algorithm. Width refers to a difference between any two regular nested supports. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]
  {A B C D E : Matrix V V K} {W X Y Q S T H : Finset V} {i j u v : V}

def Block (g : V → V) (A : Matrix V V K) (S T Q : Finset V) : Prop :=
  Reg A Q ∧ ∃ F ⊆ S, ∃ H ⊆ T, Whole g H ∧ Q = F ∪ H

structure Segmented (g : V → V) (A : Matrix V V K) (S T : Finset V) (s : Latch V)
    (peak : Finset V → ℕ) (c : ℕ) : Prop where
  sound : s.Sound A univ
  paid : ∀ i ∈ S, s.paid i
  plain : ∀ i ∈ S, s.lock i = false
  partial_size : ∃ F ⊆ T, (∀ i ∈ T, s.lock i → i ∈ F) ∧
      ∀ Q ⊆ T, Whole g Q → Q.card = 2*(F ∩ Q).card
  monotone : Monotone peak
  bounded : ∀ Q, peak Q ≤ c
  width : ∀ X Y, X ⊆ Y → Block g A S T X → Block g A S T Y →
    (s.trim (Y \ X)).card ≤ (s.fees (Y \ X)).card + 2*peak Y

variable {g : V → V}

theorem Block.nil (g : V → V) (A : Matrix V V K) (S T : Finset V) :
    Block g A S T ∅ := by
  exact ⟨reg_empty _,∅,empty_subset _,∅,empty_subset _,fun _ h => (notMem_empty _ h).elim,
    (empty_union ∅).symm⟩

theorem Block.sub (m : Block g A S T X) : X ⊆ S ∪ T := by
  obtain ⟨_,_,h,_,u,_,rfl⟩ := m
  exact union_subset_union h u

end
end FastLDMI.Blocking.Tree.Tier
