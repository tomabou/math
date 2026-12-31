import Rank2.Online.Address
import Rank2.Linear

/-! Deterministic order for a scan, including the order of partial
sums for the rational height bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Online

variable {I K : Type} [Fintype I] [Address I] {A : Wire}
  [Field K] [DecidableEq K] {x : A K} {w h : ℕ} {g : Gauge K}

def Code.fixedSum (f : I → Code A Scalar) : Code A Scalar :=
  Code.sumList f (ordered Finset.univ)

omit [DecidableEq K] in
theorem OnlineLocal.sum_ordered (f : I → K) :
    ((ordered Finset.univ).map f).sum = ∑ i, f i := by
  unfold ordered
  rw [List.Perm.sum_eq (List.Perm.map f (Finset.sort_perm_toList Finset.univ Address.before))]
  simp

end Rank2
