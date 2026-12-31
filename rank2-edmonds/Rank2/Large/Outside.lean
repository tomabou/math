import Rank2.Large.Witness

/-! Oblivious change of coordinate labels for a compact group.
The inherited panel is obtained by zeroing its own columns in
the previously computed action. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Transfer
variable {m a : ℕ} {K J I U T : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
  {G D : Finset (Fin m)} {C Z P M : Matrix (Line m) (Line m) K}
  {R : Matrix (Line m) J K} {L : Matrix I (Line m) K} {p : Zones (Fin m)}
  {V W : Submodule K (Line m → K)} {i j : Fin m}
  {F Y : Finset (Line m)}

def exterior (G : Finset (Fin m)) (C : Matrix (Line m) (Line m) K) :=
  axis K G * (C-blocked G C)

theorem exterior_eq (G : Finset (Fin m)) (C : Matrix (Line m) (Line m) K) :
    exterior G C = axis K G*C - (axis K G*C)*proj K G := by
  rw [exterior,Matrix.mul_sub,blocked,← Matrix.mul_assoc,← Matrix.mul_assoc,axis_proj]

theorem exterior_rows (ha : Rows (axis K G*C) V) (hu : Rows (axis K G) V) :
    Rows (exterior G C) V := by
  rw [exterior_eq,← axis_long,← Matrix.mul_assoc]
  exact ha.sub (hu.mul _)

theorem exterior_fixed (hp : Chart P F V) (hv : Divided p V) (h : p.Valid a)
    (hg : Closed p G) (j : Line m) :
    proj K G *ᵥ Pᵀ.col j = if j.1 ∈ G then Pᵀ.col j else 0 := by
  ext i
  rw [proj_vec]
  by_cases hj : j.1 ∈ G
  · rw [ite_eq_left hj]
    split
    · rfl
    · rename_i hi
      exact (hp.outside hv hg hj hi).symm
  · rw [ite_eq_right hj]
    split
    · rename_i hi
      exact hp.outside hv (h.closed j.1) (h.self _) (fun hu => hj (hg _ hi (h.flip hu)))
    · rfl

theorem exterior_column (hp : Chart P F V) (hv : Divided p V) (h : p.Valid a)
    (hg : Closed p G) (j : Line m) :
    (exterior G C*Pᵀ).col j =
      if j.1 ∈ G then 0 else (axis K G*C*Pᵀ).col j := by
  rw [exterior_eq,Matrix.col_mul_eq_mulVec_col,Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec _ _ (proj K G),exterior_fixed hp hv h hg,Matrix.col_mul_eq_mulVec_col]
  split
  · exact sub_self _
  · rw [Matrix.mulVec_zero,sub_zero]

theorem exterior_span (hp : Chart P F V) (hz : ann Z = V)
    (hm : Chart M Y W) (hw : V ≤ W) (hc : Rows (exterior G C) W) :
    (exterior G C * pick Pᵀ (Y \ F)).mulVecLin.range = (exterior G C*Z).mulVecLin.range := by
  have he := ann_eq.mp (hz.trans hp.ann.symm)
  rw [mulVecLin_mul,mulVecLin_mul,LinearMap.range_comp,LinearMap.range_comp,he]
  refine le_antisymm (Submodule.map_mono ?_) ?_
  · rw [← pick_eq]; exact mul_range _ _
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := hp.compress hw hm.seen hc hx
    exact ⟨_,⟨y,rfl⟩,hy⟩

omit [Fintype J] in
theorem exterior_off (hp : Chart P F V) (hv : Divided p V) (h : p.Valid a)
    (hg : Closed p G) (hz : ann Z = V)
    (hpr : Prior p C R Z) (j : Line m) :
    (exterior G C * Pᵀ).col j = 0 ∨
      j.1 ∈ p.active ∧ Disjoint G (p.group j.1) ∧
      (exterior G C * Pᵀ).col j ∈ (axis K G * C * proj K (p.group j.1) * Z).mulVecLin.range := by
  rw [exterior_column hp hv h hg]
  by_cases hj : j.1 ∈ G
  · rw [ite_eq_left hj]
    exact Or.inl rfl
  rw [ite_eq_right hj]
  have he : proj K (p.group j.1) *ᵥ Pᵀ.col j = Pᵀ.col j := by
    rw [exterior_fixed hp hv h (h.closed _),ite_eq_left (h.self _)]
  by_cases hs : j.1 ∈ p.active
  · have hd := (hg.group_or h j.1).resolve_left fun h' => hj (h' (h.self _))
    refine Or.inr ⟨hs,hd.symm,?_⟩
    have hw : Pᵀ.col j ∈ Z.mulVecLin.range := by
      rw [ann_eq.mp (hz.trans hp.ann.symm)]
      exact cols_range j
    rw [mulVecLin_mul,LinearMap.range_comp,Matrix.col_mul_eq_mulVec_col]
    exact ⟨Pᵀ.col j,hw,by rw [mulVecLin_apply,← Matrix.mulVec_mulVec,he]⟩
  · have hh := hpr.gone hs
    rw [hz,← hp.ann,rows_ann] at hh
    have hx := congrArg (fun A => A.col j) hh
    rw [Matrix.col_mul_eq_mulVec_col,he] at hx
    left
    rw [Matrix.col_mul_eq_mulVec_col,show Pᵀ.col j = 0 from hx,Matrix.mulVec_zero]

end Rank2.Large
