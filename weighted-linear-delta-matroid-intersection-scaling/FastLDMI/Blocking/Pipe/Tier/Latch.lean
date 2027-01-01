import FastLDMI.Blocking.Pipe.Tier.Partial

/-! A lock marks the second or later hub in an ordered chain and names its preceding arm. Ordinary coordinates remain chargeable. -/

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

structure Latch (V : Type) where
  lock : V → Bool
  arm : V → V
  paid : V → Bool

omit [Fintype V]
namespace Latch
variable (s : Latch V)

structure Well : Prop where
  separate : ∀ i, s.lock i → s.lock (s.arm i) = false
  injective : ∀ i j, s.lock i → s.lock j → s.arm i = s.arm j → i = j

def fees (Q : Finset V) := Q.filter fun i => s.paid i
def links (Q : Finset V) := Q.filter fun i => s.lock i ∧ s.arm i ∈ Q
def paired (H : Finset V) := H ∪ H.image s.arm
def trim (Q : Finset V) := Q \ s.paired (s.links Q)

structure Sound (A : Matrix V V K) (W : Finset V) : Prop extends s.Well where
  unit : ∀ i ∈ W, s.lock i → s.arm i ∈ W → ∀ j ∈ W, A i j = if j=s.arm i then 1 else 0

theorem mem_fees : i ∈ s.fees Q ↔ i ∈ Q ∧ s.paid i := mem_filter
theorem mem_links : i ∈ s.links Q ↔ i ∈ Q ∧ s.lock i ∧ s.arm i ∈ Q := mem_filter
theorem mem_paired : i ∈ s.paired H ↔ i ∈ H ∨ ∃ j ∈ H, s.arm j = i := by simp [paired]
theorem trim_sub : s.trim Q ⊆ Q := sdiff_subset
theorem fees_sub : s.fees Q ⊆ Q := filter_subset _ _
theorem links_sub : s.links Q ⊆ Q := filter_subset _ _
theorem pairs_sub : s.paired (s.links Q) ⊆ Q := by
  intro i h
  rcases s.mem_paired.mp h with t|⟨j,u,rfl⟩
  · exact (s.mem_links.mp t).1
  exact (s.mem_links.mp u).2.2

end Latch

end
end FastLDMI.Blocking.Tree.Tier
