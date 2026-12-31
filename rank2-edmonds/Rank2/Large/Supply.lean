import Rank2.Large.Ledger

/-! One input per group consisting of the right endpoint and the
action outside the diagonal block on the preceding level's columns.
Previous inputs do not have to be copied. Their spans are nested. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Transfer
variable {m : ℕ} {K J I U : Type} [Field K] [Fintype J] [Fintype I]
  {G : Finset (Fin m)} {C Z Z' : Matrix (Line m) (Line m) K}
  {R : Matrix (Line m) J K} {V W : Submodule K (Line m → K)}
  {L : Matrix I (Line m) K} {X : Matrix (Line G.card) U K}

def supply (G : Finset (Fin m)) (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K)
    (Z : Matrix (Line m) (Line m) K) :=
  fromCols R ((C-blocked G C)*Z)

def Paid (V : Submodule K (Line m → K)) (G : Finset (Fin m))
    (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K)
    (Z : Matrix (Line m) (Line m) K) :=
  ∀ (I : Type) [Fintype I] (L : Matrix I (Line m) K),
    Passive L C (supply G C R Z) G → Rows (L*proj K G) V

omit [Fintype J] in
theorem Paid.grow (h : Paid V G C R Z) (hV : V ≤ W) : Paid W G C R Z :=
  fun I _ L hl => (h I L hl).mono hV

theorem supply_mono (h : ann Z ≤ ann Z') :
    (supply G C R Z').mulVecLin.range ≤ (supply G C R Z).mulVecLin.range := by
  rw [supply,supply,ranges_cols,ranges_cols,mulVecLin_mul,mulVecLin_mul,LinearMap.range_comp,
    LinearMap.range_comp]
  exact sup_le_sup le_rfl (Submodule.map_mono (ann_le.mp h))

omit [Fintype I] in
theorem Passive.restrict [Fintype U] {R' : Matrix (Line m) U K}
    (h : Passive L C R G) (hr : R'.mulVecLin.range ≤ R.mulVecLin.range) : Passive L C R' G := by
  obtain ⟨Q,rfl⟩ := range_factor hr
  exact h.right Q

omit [Fintype I] in
theorem Passive.base (h : Passive L C (supply G C R Z) G) : Passive L C R G := by
  apply h.restrict
  rw [supply,ranges_cols]; exact le_sup_left

omit [Fintype I] in
theorem Passive.off (h : Passive L C (supply G C R Z) G) (hz : ann Z ≤ ann Z') :
    Passive L C ((C-blocked G C)*Z') G := by
  apply h.restrict
  refine le_trans ?_ (supply_mono hz)
  rw [supply,ranges_cols]; exact le_sup_right

theorem Paid.enlarged (h : Paid V G C R Z') (hz : ann Z ≤ ann Z') :
    Paid V G C R Z :=
  fun I _ L hl => h I L (hl.restrict (supply_mono hz))

omit [Fintype J] in
theorem Rows.lifted [Fintype U] {A : Matrix I (Line G.card) K}
    (h : Rows A X.mulVecLin.range) :
    Rows (A*axis K G) (pushSpace G X) := by
  rw [Rows,Matrix.transpose_mul,mulVecLin_mul,LinearMap.range_comp]
  exact Submodule.map_mono h

omit [Fintype J] in
theorem Paid.of_test [Fintype U]
    {Y : Matrix (Line G.card) (Line G.card) K}
    (ht : Reach.TestMatrix (localM G C) (axis K G * supply G C R Z) Y)
    (hx : X.mulVecLin.range = ann Y) :
    Paid (pushSpace G X) G C R Z := by
  intro I _ L hp
  rw [passive_short,← ht] at hp
  have hr := (rows_ann _ _).mpr hp
  rw [← hx] at hr
  rw [← axis_long,← Matrix.mul_assoc]
  exact hr.lifted

omit [Fintype J] in
theorem push_rows {X : Matrix (Line G.card) (Line G.card) K} :
    (extendM G Xᵀ)ᵀ.mulVecLin.range = pushSpace G X := by
  have ht : (extendM G Xᵀ)ᵀ = extendM G X := by
    simp only [extendM,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hr : (axis K G).mulVecLin.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨(axis K G)ᵀ *ᵥ x,by rw [mulVecLin_apply,Matrix.mulVec_mulVec,axis_short,Matrix.one_mulVec]⟩
  rw [ht,extendM,mulVecLin_mul,LinearMap.range_comp,hr,Submodule.map_top,mulVecLin_mul,
    LinearMap.range_comp]
  rfl

omit [Fintype J] in
theorem push_id :
    pushSpace G (1 : Matrix (Line G.card) (Line G.card) K) =
      (proj K G)ᵀ.mulVecLin.range := by
  rw [← push_rows,Matrix.transpose_one,extendM,Matrix.mul_one,axis_long]

omit [Fintype J] in
theorem proj_fixed (X : Matrix (Line G.card) (Line G.card) K) :
    extendM G X * proj K G = extendM G X := by
  rw [extendM,Matrix.mul_assoc,axis_proj]

theorem Paid.constraints {X : Matrix (Line G.card) (Line G.card) K}
    (h : Paid V G C R Z') (hz : ann Z ≤ ann Z')
    (hp : Passive (extendM G Xᵀ) C (supply G C R Z) G) : pushSpace G X ≤ V := by
  have hh := h _ _ (hp.restrict (supply_mono hz))
  rw [proj_fixed] at hh
  rw [← push_rows]
  exact hh

omit [Fintype J] in
theorem pass_test {X Y : Matrix (Line G.card) (Line G.card) K}
    (ht : Reach.TestMatrix (localM G C) (axis K G * supply G C R Z) Y)
    (hx : X.mulVecLin.range = ann Y) :
    Passive (extendM G Xᵀ) C (supply G C R Z) G := by
  have hr : Rows Xᵀ (ann Y) := by rw [Rows,Matrix.transpose_transpose,hx]
  rw [passive_short,← ht,extendM,Matrix.mul_assoc _ (axis K G),axis_short,Matrix.mul_one,
    Matrix.mul_assoc,(rows_ann _ _).mp hr,Matrix.mul_zero]

end Rank2.Large
