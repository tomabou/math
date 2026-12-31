import NR53.TieLabFrontWeight

/-! Private pair charges cancel because every encoded basis uses them all. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable {r p h n : ℕ} {A : Mat F r p} {D : Mat F (r+h+h) (p+h)}
    {J : Selection (p+h)} {W : Fin (p+h) → ℤ} {w : Fin p → ℤ}

theorem private_cost (a : ∀ i : Fin p, W (i.castAdd h) = w i) (K : Selection p) :
    cost W (Extra.encode K univ) =
      cost w K + ∑ i : Fin h, W (Fin.natAdd p i) := by
  rw [cost,Extra.encode,sum_map,sum_disjSum]
  change (∑ i ∈ K, W (i.castAdd h)) + (∑ i : Fin h, W (Fin.natAdd p i)) = _
  simp only [a,cost]

theorem front_best (k : Extension A D) (a : ∀ i : Fin p, W (i.castAdd h) = w i)
    (v : Completed D J ∅) (m : ∀ K, Completed D K ∅ → cost W J ≤ cost W K) :
    BestBasis A w (Extra.front p h J) := by
  have b := full_iff_pairs.mp v
  refine ⟨(k.decode b).1, fun K u => ?_⟩
  have z := m (Extra.encode K univ) (full_iff_pairs.mpr ((k K univ).mpr ⟨u,rfl⟩))
  rw [forced k b,private_cost a,private_cost a] at z
  exact le_of_add_le_add_right z

end NR53.Branched.Rescan.Outer
