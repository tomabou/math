import UElimTables

/-! # Checked uniform rectangular elimination

A successful scan enlarges the pivot minor. The other exit is a zero
residual, so the padded inverse is a generalized inverse of the full
matrix and the minor is maximal. The fuel-zero case is unreachable.
-/

set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform

variable {J K F : Type} [Field F] [Height F] [DecidableEq F]
    [Ix J] [Ix K] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    {s : Tape F} {A : Matrix J K Slot} {M : Matrix J K F} {G : Matrix K J F}
    {N b : ℕ}

namespace Pivoting
variable {w : State J K} {i : J} {j : K}

theorem step_checked (a : s.Mat A M b) (v : Good s w M G (Elim.stageHt N b))
    (nz : Elim.residual M G i j ≠ 0) (hJ : card J ≤ N) (hK : card K ≤ N) :
    Checks s (step w i j) (6 * block N) (hElim N b)
      (fun t z => Good t z M (Elim.update M G i j) (Elim.stageHt N b) ∧
        z.result.r = w.result.r + 1) := by
  have valid := v.pivots.step nz
  have bound : w.result.r + 1 ≤ N := valid.cols.trans hK
  have size := Elim.stage_max N b
  have pivot := v.residual i j
  have x := col v.right j
  have y := row v.left i
  have c := col v.residual j
  have r := row v.residual i
  unfold step
  refine (update_checked true v.inv pivot x y nz size hK hJ).bind'
    (d := 5 * block N) (by omega) le_rfl ?_
  intro t st H inv
  refine (update_checked false (v.left.use st) (pivot.use st) (c.use st) (y.use st)
    nz size hJ hJ).bind' (d := 4 * block N) (by omega) le_rfl ?_
  intro u tu L left
  have su := st.trans tu
  refine (update_checked false (v.right.use su) (pivot.use su) (x.use su) (r.use su)
    nz size hK hK).bind' (d := 3 * block N) (by omega) le_rfl ?_
  intro q uq R right
  have sq := su.trans uq
  refine (update_checked false (v.residual.use sq) (pivot.use sq) (c.use sq) (r.use sq)
    nz size hJ hK).bind' (d := 2 * block N) (by omega) le_rfl ?_
  intro d qd S res
  refine (prepend_checked d i w.result.f bound (hElim N b)).bind'
    (d := block N) (by omega) le_rfl ?_
  rintro e de _ rfl
  refine (prepend_checked e j w.result.g bound (hElim N b)).bind'
    (d := 0) le_rfl le_rfl ?_
  rintro z ez _ rfl
  have dz := de.trans ez
  have qz := qd.trans dz
  have uz := uq.trans qz
  have tz := tu.trans uz
  refine Checks.done ⟨?_,rfl⟩
  apply Good.tighten (H := hElim N b) _ (a.use (st.trans tz)) hJ hK
  exact ⟨valid,inv.use tz,
    (left.use uz).congr (Elim.left_update M G i j).symm,
    (right.use qz).congr (Elim.right_update M G i j).symm,
    (res.use dz).congr (Elim.residual_update M G i j).symm⟩

theorem loop_checked (fuel : ℕ) (a : s.Mat A M b) (v : Good s w M G (Elim.stageHt N b))
    (hJ : card J ≤ N) (hK : card K ≤ N) (room : card K < w.result.r + fuel) :
    Checks s (loop fuel w) (fuel * pass N) (hElim N b) (Success M (hElim N b)) := by
  induction fuel generalizing s w G with
  | zero =>
    have := v.pivots.cols
    omega
  | succ k ih =>
    rw [loop]
    refine (Checks.visit s (hElim N b)).bind' (pass_cost N k) le_rfl ?_
    intro t st _ _
    refine (probe_checked (v.residual.use st) hJ hK (hElim N b)).bind'
      (d := 6 * block N + k * pass N) le_rfl le_rfl ?_
    intro u tu ans out
    have su := st.trans tu
    cases ans with
    | none => exact .done ((v.use su).finish out)
    | some e =>
      refine (step_checked (i := e.1) (j := e.2) (a.use su) (v.use su) out hJ hK).bind'
        (d := k * pass N) le_rfl le_rfl ?_
      rintro q uq next ⟨ok,inc⟩
      exact ih (a.use (su.trans uq)) ok (by omega)

theorem elim_checked (a : s.Mat A M b) (hJ : card J ≤ N) (hK : card K ≤ N) :
    Checks s (Job.elim A) (full N) (hElim N b) (Success M (hElim N b)) := by
  unfold Job.elim
  have bound : Ix.size K ≤ N := by rw [Ix.size_eq]; exact hK
  refine (start_checked a hJ hK).bind' (full_cost bound) le_rfl ?_
  rintro t st w ⟨ok,empty⟩
  exact loop_checked _ (a.use st) ok hJ hK (by rw [Ix.size_eq]; omega)

end Pivoting

open Pivoting

/-- Compute a maximal nonsingular minor and its padded inverse. -/
theorem Checks.elim (a : s.Mat A M b) (hJ : card J ≤ N) (hK : card K ≤ N) :
    Checks s (Job.elim A) (elimFee N) (hElim N b) (fun t ans =>
      ∃ G : Matrix K J F, t.Mat ans.inv G (hElim N b) ∧
        Elim.Valid M G ans.f ans.g ∧ M * G * M = M ∧ M.rank = ans.r) :=
  (elim_checked a hJ hK).mono ((Nat.le_add_right _ _).trans (fee_bound N)) le_rfl

/-- Decide invertibility and, on success, return the inverse. -/
theorem Checks.squareInv {A : Matrix J J Slot} {M : Matrix J J F}
    (a : s.Mat A M b) (hJ : card J ≤ N) :
    Checks s (Job.squareInv A) (elimFee N) (hElim N b) (fun t ans =>
      match ans with
      | none => ¬ IsUnit M
      | some G => IsUnit M ∧ t.Mat G M⁻¹ (hElim N b)) := by
  unfold Job.squareInv
  refine (elim_checked a hJ hJ).bind' (fee_bound N) le_rfl ?_
  rintro t _ z ⟨B,m,_,eq,rnk⟩
  refine (Checks.visit t (hElim N b)).bind' (d := 0) le_rfl le_rfl ?_
  intro u tu _ _
  refine Checks.done ?_
  rw [Ix.size_eq]
  by_cases hit : z.r = card J
  · rw [if_pos hit]
    obtain ⟨yes,inv⟩ := Elim.square eq (rnk.trans hit)
    exact ⟨yes,(m.use tu).congr inv⟩
  · rw [if_neg hit]
    exact fun unit => hit (rnk.symm.trans (Matrix.rank_of_isUnit _ unit))

end SymbolicRank.Uniform
