import FastLDMI.Blocking.Pipe.Tier.LocalRank

/-! A null vector on the retained square extends by filling each deleted lock from its arm equation. The transformed normal is its transpose map. -/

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

namespace Latch
variable {s : Latch V}

variable {f x : V → K}
open Arms.Restore

def bend (s : Latch V) (A : Matrix V V K) (Y : Finset V) (x : V → K) (i : V) :=
  if i ∈ s.links Y then mv A x (s.arm i) else 0

def normal (s : Latch V) (A : Matrix V V K) (Y : Finset V) (f : V → K) (j : V) :=
  f j + ∑ i ∈ s.links Y, f i * A (s.arm i) j

theorem bend_support (s : Latch V) (A : Matrix V V K) (Y : Finset V) (x : V → K) :
    Supp (s.links Y) (s.bend A Y x) := fun _ m => if_neg m

theorem bend_dot (s : Latch V) (A : Matrix V V K) (Y : Finset V) (f x : V → K) :
    s.normal A Y f ⬝ᵥ x = f ⬝ᵥ (x+s.bend A Y x) := by
  have z : f ⬝ᵥ s.bend A Y x = ∑ i ∈ s.links Y, f i * mv A x (s.arm i) := by
    rw [dotProduct,←sum_subset (subset_univ (s.links Y)) (fun i _ g =>
      show f i * s.bend A Y x i = 0 by rw [s.bend_support A Y x i g,mul_zero])]
    exact sum_congr rfl fun i h => by rw [bend,if_pos h]
  rw [dotProduct_add,z]
  simp only [dotProduct,normal,add_mul,sum_add_distrib,sum_mul,mv,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => mul_assoc ..)

theorem bend_injective (m : Supp (s.trim Y) x) (n : x ≠ 0) : x+s.bend A Y x ≠ 0 := by
  intro e
  apply n
  funext i
  by_cases t : i ∈ s.trim Y
  · have z : i ∉ s.links Y := fun p => (mem_sdiff.mp t).2 (mem_union_left _ p)
    simpa [s.bend_support A Y x i z] using congrFun e i
  exact m _ t

end Latch

end
end FastLDMI.Blocking.Tree.Tier
