import WLMI.PivotBits.Quadrants

/-!
# Repeated tall compression

An ordered summary is uniquely determined by the space of column relations.
One conceptual elimination of the raw prefix thus replaces all the earlier
compressions for height analysis.
-/
noncomputable section
namespace WLMI.PivotBits
open Matrix Gauss Finset
variable {K : Type} [Field K] {m : ℕ} {A B P Q : Sq K m}

theorem dyadic (K : Type) [Field K] (n : ℕ) :
    ∃ f : Sq K (2^n) → Sq K (2^n),
      (∀ X, Full X (f X)) ∧ (∀ X, Sequential X (f X)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨Gauss.scalar,Gauss.scalar_full,Sequential.one⟩
  | succ n ih =>
    rw [pow_succ,mul_two]
    obtain ⟨f,hf,hs⟩ := ih
    exact ⟨Gauss.sweep f,Gauss.sweep_full hf,Sequential.four hs⟩

def Profile (P : Sq K m) : Prop := Upper P ∧ ∀ i, RowZero P i ∨ UnitAt P i

theorem profile_of_proper (h : Proper A B) : Profile (B*A) :=
  ⟨h.upper, fun i => (h.piv i).imp (fun hz => hz.mul A) id⟩

theorem diag_product (hp : Upper P) (hq : Upper Q) (i : Fin m) :
    (P*Q) i i = P i i * Q i i := by
  rw [Matrix.mul_apply]
  refine sum_eq_single_of_mem i (mem_univ _) ?_
  intro u _ hu
  rcases lt_or_gt_of_ne hu with h|h
  · rw [hp _ _ h,zero_mul]
  · rw [hq _ _ h,mul_zero]

theorem profile_unique (hp : Profile P) (hq : Profile Q)
    (hpq : P*Q = P) (hqp : Q*P = Q) : P = Q := by
  have diag (i : Fin m) : P i i = Q i i := by
    calc
      P i i = (P*Q) i i := by rw [hpq]
      _ = (Q*P) i i := by rw [diag_product hp.1 hq.1,diag_product hq.1 hp.1,mul_comm]
      _ = Q i i := by rw [hqp]
  have hu : P*Q = Q := by
    ext i j
    rw [Matrix.mul_apply]
    refine (sum_congr rfl (g:=fun k => (if i = k then 1 else 0) * Q k j) ?_).trans ?_
    · intro k _
      rcases hp.2 k with hz|hu
      · have hqk : Q k j = 0 := by
          rcases hq.2 k with h|h
          · exact h j
          · have hh := diag k; rw [h k,hz k,ite_eq_left rfl] at hh
            exact (zero_ne_one hh).elim
        rw [hqk,mul_zero,mul_zero]
      · rw [hu i]
    · simp [ite_mul]
  exact hpq.symm.trans hu

def SameRelations (A P : Sq K m) : Prop := ∀ x, A *ᵥ x = 0 ↔ P *ᵥ x = 0

theorem profile_fixed (hp : Profile P) : P*P = P := by
  ext i j
  rw [Matrix.mul_apply]
  refine (sum_congr rfl (g:=fun k => (if i = k then 1 else 0) * P k j) ?_).trans ?_
  · intro k _
    rcases hp.2 k with hz|hu
    · rw [hz j,mul_zero,mul_zero]
    · rw [hu i]
  · simp [ite_mul]

theorem eq_of_relations (hp : Profile P) (ha : SameRelations A P)
    (hf : Full A B) : P = B*A := by
  have hx : A * (B*A) = A := (sub_eq_zero.mp hf.done).symm
  have hy : P * P = P := profile_fixed hp
  have eqcol {V W : Sq K m} (hw : V*W = V) (j : Fin m) :
      V *ᵥ (W.col j - (1 : Sq K m).col j) = 0 := by
    rw [mulVec_sub,← Matrix.col_mul_eq_mulVec_col,← Matrix.col_mul_eq_mulVec_col,hw,Matrix.mul_one,sub_self]
  have hpq : P*(B*A) = P := by
    ext i j
    have h := (ha _).mp (eqcol hx j)
    rw [mulVec_sub,← Matrix.col_mul_eq_mulVec_col,← Matrix.col_mul_eq_mulVec_col,Matrix.mul_one,sub_eq_zero] at h
    exact congrFun h i
  have hqp : (B*A)*P = B*A := by
    have h' : A * P = A := by
      ext i j
      have h := (ha _).mpr (eqcol hy j)
      rw [mulVec_sub,← Matrix.col_mul_eq_mulVec_col,← Matrix.col_mul_eq_mulVec_col,Matrix.mul_one,sub_eq_zero] at h
      exact congrFun h i
    rw [Matrix.mul_assoc,h']
  exact profile_unique hp (profile_of_proper hf.toProper) hpq hqp

end WLMI.PivotBits
