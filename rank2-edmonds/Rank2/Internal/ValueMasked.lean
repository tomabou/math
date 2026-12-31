import Rank2.Internal.ValueSorted

/-! The numerical masked reciprocal at the all-ones point. Only its named
square region can be nonzero. The determinant of that region is exactly
the requested coefficient, with its sign. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Pencil Matrix Exponent

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {t : Support m} {y : Primal.Report n p m} {I : Fin r ↪ Fin n} {J : Fin r ↪ Fin p}

abbrev Dim (n m : ℕ) := Fin (side n m)

def sample (a : Data n p m K) (y : Primal.Report n p m) (t : Support m) :
    Matrix (Dim n m) (Dim p m) K :=
  (symbolic (input a y) t).map (MvPolynomial.eval (fun _ => 1))

theorem sample_det (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (a : Data n p m K) (t : Support m) :
    ((sample a y t).submatrix (pick m I) (pick m J)).det =
      MvPolynomial.eval (fun _ => 1) (border a y.2.1 t I J).det := by
  rw [← region hI hJ,RingHom.map_det,← Matrix.det_submatrix_equiv_self (number r m)]
  congr 1
  ext i j
  simp [sample]

theorem sample_outside (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (a : Data n p m K) (t : Support m) :
    (∀ i ∉ Set.range (pick m I), ∀ j, sample a y t i j = 0) ∧
    (∀ j ∉ Set.range (pick m J), ∀ i, sample a y t i j = 0) := by
  rw [range_pick,range_pick]
  constructor
  · intro i hi j
    obtain ⟨z,rfl,hz⟩ := omitted hI i hi
    obtain ⟨x,rfl⟩ := (number p m).surjective j
    rcases x with x | x <;> simp [sample,left_at,constant,hz]
  · intro j hj i
    obtain ⟨z,rfl,hz⟩ := omitted hJ j hj
    obtain ⟨x,rfl⟩ := (number n m).surjective i
    rcases x with x | x <;> simp [sample,right_at,constant,hz]

theorem certificate (hy : Primal.Recorded a y) (ht : Optimal (input a y) t) :
    ∃ (i : Fin (side y.1 m) ↪ Dim n m) (j : Fin (side y.1 m) ↪ Dim p m),
      Ordered (sample a y t) i j ∧
      Certified a y (digit y.2.1 t) ((sample a y t).submatrix i j).det := by
  obtain ⟨I,J,hm,hn,hI,hJ,hd⟩ := sorted_names hy
  have hs := hy.2.1
  have hr := hy.1
  have hu := (sample_det hI hJ a t).trans (coefficient_value hs hr hI hJ hd ht)
  have hz : ((sample a y t).submatrix (pick m I) (pick m J)).det ≠ 0 := by
    rw [hu]
    intro h
    apply second_nonzero hI hJ hd ht
    rw [unique_term hs hr hI hJ hd ht,h,map_zero]
  have ho := sample_outside hI hJ a t
  exact ⟨_,_,⟨pick_mono hm,pick_mono hn,ho.1,ho.2,hz⟩,
    extract hy ht,hz,I,J,hm,hn,hI,hJ,hu⟩

theorem sample_move (a : Data n p m K) (y : Primal.Report n p m)
    (t : Support m) (q u : Line m) :
    sample a y t (number n m (.inl q)) (number p m (.inl u)) =
      if q = u then (if t q.1 then 1 else 0) else 0 := by
  simp only [sample,Matrix.map_apply,moving_at]
  split_ifs <;> simp

theorem sample_fixed (a : Data n p m K) (y : Primal.Report n p m) (t : Support m)
    (x : Axis n m) (z : Axis p m)
    (h : ∀ q u, x ≠ .inl q ∨ z ≠ .inl u) :
    sample a y t (number n m x) (number p m z) = constant a y x z := by
  rcases x with q | i <;> rcases z with u | j
  · exact ((h q u).elim (· rfl) (· rfl)).elim
  · simp [sample,right_at]
  · simp [sample,left_at]
  · simp [sample,left_at]

end Rank2.Value
