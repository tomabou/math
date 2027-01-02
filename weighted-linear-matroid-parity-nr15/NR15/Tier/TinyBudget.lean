import NR15.Tier.TinyBatch
import NR15.Tier.StudyPullCost
import NR53.RapidTicket

/-! Recover the full port test in the same budget as one initial
read plus the indexed run charge. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Front Wedge Classical
open Packing PlateUse Level NR15.Trace NR53.Branched
open Wire.Reader
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {root mate : Fin n → Fin n}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {X : Cabinet F} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}

theorem pull_bound (s : Sound n X) (a : Mem F) : Pull.charge (run X,a) ≤ Wire.Reader.bill X := by
  have l := tall_le s
  change count X + (Print.file X).1 + 1 ≤ bound X at l
  change wideTime (5/2) (Print.file X).1 ((Print.file X).1 + (width X + 1)) ≤ _
  unfold Wire.Reader.bill
  refine le_trans ?_ (le_mul_of_one_le_right (by unfold wideTime;positivity) (Print.search_pos X))
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega))
    (by norm_num)) (Nat.cast_le.mpr (by omega)) (by positivity) (by positivity)

theorem streaks (Z : Depot F) (r : runsReady Z) :
    Tiny.load (clean (start Z 0)) ≤ tickets Z := by
  open Phys.Reader.Collect in
    have q : Tiny.load (clean (start Z 0)) = runs (width (start Z 0)) (unroll Z) := by
      unfold Tiny.load runs
      exact sum_congr rfl (fun i _ => ((piles_same (x:=start Z 0) rfl i).runs_eq _ _).symm)
    rw [q,ticket_value r]
    apply le_min (runs_mass _ _)
    have u : runs (width (start Z 0)) (unroll Z) ≤ funds (width (start Z 0)) (unroll Z) :=
      sum_le_sum (fun _ _ => Nat.le_add_right _ _)
    exact u.trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))

def indexed (Z : Depot F) :=
  1 + ((2*tickets Z+width (start Z 0):ℕ):ℝ) * logFactor (Roll.depth (unroll Z))

theorem indexed_bound {Z : Depot F} (r : runsReady Z) :
    1 + ((2*Tiny.load (clean (start Z 0))+width (clean (start Z 0)):ℕ):ℝ) *
      logFactor (heightSum (clean (start Z 0))) ≤ indexed Z := by
  have e : heightSum (clean (start Z 0)) = Roll.depth (unroll Z) := by
    unfold heightSum Roll.depth totalN
    exact sum_congr rfl fun i _ => (piles_same (x:=start Z 0) rfl i).height.symm
  rw [e]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (streaks Z r)) _)) (by positivity)) _

end NR15.Tier.Study
