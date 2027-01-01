import FactorBase

/-! # Correctness of the coordinate tests in a rank pass

The tests use the standard coordinates of the original input arrays.
One successful scalar transfer certifies strict rank increase. Failure of
all scalar transfers implies that the current minor has symbolic maximum
order over an infinite field.
-/

set_option autoImplicit false
noncomputable section
namespace SymbolicRank.RankLoop
variable {I J K F : Type} [Field F] [Fintype I]

theorem shift (A : Matrix J K F) (B : I → Matrix J K F) (x v : I → F) :
    value A B (x + v) = value (value A B x) B v := by
  simp only [value,Pi.add_apply,add_smul,Finset.sum_add_distrib,add_assoc]

variable [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {s : MatUpdate I J K F} {A : Matrix J K F} {B : I → Matrix J K F}
    {G : Matrix K J F} {x v : I → F} {i : J} {j : K}

/-- A successful transfer gives a better point at the actual displacement
returned by the scalar procedure. -/
theorem improve (fac : Factors s (fun i => Matrix.toLin' (B i)))
    (pivot : value A B x * G * value A B x = value A B x)
    (hit : (matEntry s (value A B x) G i j).ScalarTest v) :
    (value A B x).rank < (value A B (x + v)).rank := by
  rw [shift, rank_eq (value A B x), fac.eval_rank (value A B x) v]
  apply (Update.rank_test (s := s) (x := v) (mat_pivot pivot) hit.1).mpr
  intro z
  exact hit.2 ((matEntry_zeros s (value A B x) G v).mp z i j)

/-- Failure of all entries also excludes improvements initially lying on
the singular locus of the transfer representation. -/
theorem maximal [Infinite F] (fac : Factors s (fun i => Matrix.toLin' (B i)))
    (pivot : value A B x * G * value A B x = value A B x)
    (miss : ∀ i j, ¬ (matEntry s (value A B x) G i j).N (fun _ => True)) :
    commRank (pencilMatrix A B) = (value A B x).rank := by
  obtain ⟨y,hy⟩ := comm_attained (pencilMatrix A B)
  rw [pencil_at] at hy
  apply le_antisymm _ (by rw [← pencil_at]; exact point_le_comm _ _)
  by_contra! lt
  have better : rk (Matrix.toLin' (value A B x)) <
      rk (s.pencil (Matrix.toLin' (value A B x)) (y-x)) := by
    rw [← rank_eq, ← fac.eval_rank, ← shift, add_sub_cancel, hy]
    exact lt
  obtain ⟨z,ok,hz⟩ := s.regular_improvement (Matrix.toLin' G) better
  apply (Update.rank_test (mat_pivot pivot) ok).mp hz
  apply (matEntry_zeros s (value A B x) G z).mpr
  intro i j
  by_contra nz
  exact miss i j ⟨z,by simp [On],ok,nz⟩

end SymbolicRank.RankLoop
