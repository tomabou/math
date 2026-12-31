import Rank2.Forest.Mask

/-! Transport of the exterior tests to the rational function field.
The diagonal block resolvent and its feedback variant are both regular
without any additional hypotheses on the numerical entries. -/
set_option autoImplicit false
noncomputable section

namespace Rank2.Forest
open Matrix Pencil Transfer

variable {I J T H K K' : Type} [Field K] [Field K'] [Fintype T] [Fintype H]
    {m : ℕ}

theorem map_additive (f : K →+* K') (E : H → Matrix I J K) :
    (∑ i, E i).map f = ∑ i, (E i).map f := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.map_apply, map_sum]

theorem map_diagonalPart (f : K →+* K') (C : Matrix T T K)
    (E : H → Matrix T T K) :
    (diagonalPart C E).map f = diagonalPart (C.map f) (fun i => (E i).map f) := by
  simp only [diagonalPart,map_additive,Matrix.map_mul]

omit [Fintype H] in
theorem Checks.map {C Q : Matrix T T K} {R : Matrix T J K}
    {E A U : H → Matrix T T K} (h : Checks C R Q E A U) (f : K →+* K') :
    Checks (C.map f) (R.map f) (Q.map f) (fun i => (E i).map f)
      (fun i => (A i).map f) (fun i => (U i).map f) := by
  constructor
  · intro i
    rw [← Matrix.map_mul,h.idem]
  · intro i j hij
    rw [← Matrix.map_mul,h.orth i j hij,Matrix.map_zero f (map_zero f)]
  · intro i
    rw [← Matrix.map_mul,h.outSupport]
  · intro i
    rw [← Matrix.map_mul,h.inSupport]
  · intro i
    rw [← Matrix.map_mul,h.input,Matrix.map_mul]
  · intro i
    simpa only [Matrix.map_mul, Matrix.map_sub f (map_sub f)] using
      congrArg (Matrix.map · f) (h.exterior i)

theorem Checks.symbolic [Fintype J]
    {C F Q : Matrix (Line m) (Line m) K} {R : Matrix (Line m) J K}
    {L : Matrix I (Line m) K} {d : H → Support m}
    {A U : H → Matrix (Line m) (Line m) K} {s : Support m} {t : Fin m → K}
    (h : Checks C R Q (fun i => mask (d i) K) A U)
    (hi : ∀ i, Inside (d i) s)
    (hh : ∀ i, (A i).map (liftHom m K) *
      res (C.map (liftHom m K)) (displacement (d i) t) *
      (U i).map (liftHom m K) = 0)
    (hp : (∑ i, A i) + F + Q = 1) (hl : L * Q = 0) :
    (L.map (liftHom m K) *
      res (C.map (liftHom m K)) (displacement s t) *
      R.map (liftHom m K)).rank ≤ F.rank := by
  let f := liftHom m K
  let E := fun i => mask (d i) K
  let B := diagonalPart C E
  have hz := of_regular (displacement_regular B s t)
  have hw := of_regular (displacement_regular (B + (C-B)*(∑ i, A i)) s t)
  let Y := fun i => res (C.map f) (displacement (d i) t)
  simp only [B,Matrix.map_add f (map_add f),Matrix.map_sub f (map_sub f),Matrix.map_mul,
    map_diagonalPart,map_additive,← show f = liftHom m K from rfl] at hz hw
  rw [← rank_map F f]
  refine (h.map f).rank_le (of_regular (displacement_regular C s t)) hz hw ?_
    (Y := Y) ?_ hh ?_ ?_
  · intro i
    rw [mask_map,mask_comm]
  · intro i
    rw [mask_map,mask_displacement t (hi i)]
    exact of_regular (displacement_regular C (d i) t)
  · simpa only [Matrix.map_add f (map_add f),map_additive,
      Matrix.map_one f (map_zero f) (map_one f)] using congrArg (Matrix.map · f) hp
  · rw [← Matrix.map_mul,hl, Matrix.map_zero f (map_zero f)]

end Rank2.Forest
