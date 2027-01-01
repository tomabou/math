import FastLDMI.Former.Series

/-! # The causal system and its uniqueness -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {k : ℕ} {P : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Path P D s} {i : Fin k} {t : ℕ}

theorem row_rule (w : Path P D s) (i : Fin k) (j : V) :
    delta w i j = (rho s * w.L 0) i j + ∑ a : Fin k,
      earlier s i a * delta w a j := by
  rw [delta_eq,partial_sum w i.isLt.le,vecMul_add,Pi.add_apply]
  congr 1
  simp only [vecMul,dotProduct,prefixRows,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [earlier,of_apply,Fin.lt_def]
  split
  · simp [mul_ite]
  · simp

theorem equation (w : Path P D s) :
    system s * delta w = rho s * w.L 0 := by
  rw [system,Matrix.sub_mul,Matrix.one_mul]
  ext i j
  rw [sub_apply,Matrix.mul_apply,sub_eq_iff_eq_add]
  exact row_rule w i j

omit [Fintype V] in
theorem unit (s : Fin k → Event V K) : IsUnit (system s).det := by
  rw [unit_iff]
  intro v h
  rw [system,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at h
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    change v i = 0
    rw [congrFun h i]
    change (∑ j, earlier s i j * v j) = 0
    refine sum_eq_zero fun j _ => ?_
    change earlier s i j * v j = 0
    by_cases l : j < i
    · rw [show v j = 0 from ih j l,mul_zero]
    simp [earlier,l]

omit [Fintype V] in
theorem solution {G : Sq K k} (h : Profile (system s) G) :
    G * system s = 1 := by
  have b := sub_eq_zero.mp h.done
  have c := congrArg ((system s)⁻¹ * ·) b
  dsimp only at c
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (unit s),
    Matrix.one_mul] at c
  exact c.symm

theorem explicit {G : Sq K k} (w : Path P D s) (h : Profile (system s) G) :
    G * (rho s * w.L 0) = delta w := by
  rw [← equation,← Matrix.mul_assoc,solution h,Matrix.one_mul]

end
end FastLDMI.Former
