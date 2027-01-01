import FastLDMI.Execution.Control.Calibrate

/-! All operands in computing the rounded base fit in the final capacity. This includes the intermediate target before any table is allocated. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Format

theorem calibration_within (h : 0 < r) (p : ℕ) :
    Within (capacity r p) (calibrate r p).record := by
  obtain ⟨q,w,d,g⟩ := scale_room h p
  have s := scale_margin h p
  have a := (Nat.mul_le_mul_left (2^(12*r))
    (show p+1 ≤ target r p by omega)).trans s
  have m := coarse_within (by omega) (Nat.succ_pos p) le_rfl d a
  have k := coarse_within (by omega) (by omega) le_rfl d s
  let c := (coarseRun (12*r) (p+1) (p+1)).value
  have u : 8*(p+1)*(12*r*c+1) = target r p := by
    unfold c
    rw [(coarse_agrees _ _ _).1]
    rfl
  have e : 12*r*c+1 ≤ capacity r p :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 8*(p+1))).trans (u.trans_le w)
  have z := Nat.le_mul_of_pos_left c (by omega : 0 < 12*r)
  have y : 2*(coarseRun (12*r) (target r p) (target r p)).value ≤ capacity r p := by
    rw [(coarse_agrees _ _ _).1]
    exact g
  unfold c at u e z
  simp only [calibrate,within_join,u]
  refine ⟨⟨⟨⟨⟨⟨?_,transfer_bound ?_⟩,m⟩,?_⟩,transfer_bound ?_⟩,k⟩,?_⟩
  all_goals simp [Within];omega

end FastLDMI.Steps.Arithmetic
