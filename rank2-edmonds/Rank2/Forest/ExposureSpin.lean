import Rank2.Forest.ExposureTurn

/-! One formal coordinate shift preserves every existing edge.
At the opposite end of a chosen edge both terminal directions
change. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (At AM TM Ray Ext inc ind lhs mid rhs ray)
variable {U : Mid m (Ext K)}


theorem pin_support (hk : P k = true) (z : K) : Supported P (spike k z) := by
  intro i hi
  have hn : i ≠ k := fun e => by subst i; simp [hk] at hi
  simp [spike_apply,hn]

theorem spin_vanish (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (hk : P k = true) :
    Vanishes (lhs a C U) (mid C U) (rhs b C U) P 0 :=
  hv.extend_shift le_rfl (inc K) (pin_support hk _) (Pulse.sample_ray h) 0

theorem spin_zero (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (hk : P k = true) :
    a.map (inc K)*U*b.map (inc K) = 0 :=
  hv.test (inc K) _ (pin_support hk _) (Pulse.sample_ray h)

theorem spin_op (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (hk : P k = true) :
    Operation (a.map (inc K)) (C.map (inc K)) (b.map (inc K))
      (lhs a C U) (mid C U) (rhs b C U) k :=
  operation (Pulse.sample_ray h) (spin_zero h hv hk)

theorem row_at (h : Ray C (pin k) U) (a : Left m K) (i : Fin m) :
    AM (row (lhs a C U) i) (row a i) := (h.left a).at_zero.submatrix id (Prod.mk i)

theorem col_at (h : Ray C (pin k) U) (b : Right m K) (i : Fin m) :
    AM (col (rhs b C U) i) (col b i) := (h.right b).at_zero.submatrix (Prod.mk i) id

theorem spin_active (h : Ray C (pin k) U) (ha : Active a b P) :
    Active (lhs a C U) (rhs b C U) P :=
  fun i hi => ⟨trace_ne (row_at h a i) (ha i hi).1,trace_ne (col_at h b i) (ha i hi).2⟩

theorem spin_hit (h : Ray C (pin k) U) (he : hit a C b i j ≠ 0) :
    hit (lhs a C U) (mid C U) (rhs b C U) i j ≠ 0 :=
  (((row_at h a i).mul (h.center.at_zero.submatrix (Prod.mk i) (Prod.mk j))).mul
    (col_at h b j) () ()).nonzero he

theorem spin_pivot (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (ha : Active a b P)
    (hk : P k = true) (hi : P i = true) (hj : P j = true) (he : hit a C b i j ≠ 0) :
    Pivot (lhs a C U) (mid C U) (rhs b C U) i j :=
  raw_left ((spin_vanish h hv hk).local_conditions.framed (spin_active h ha)) hi hj (spin_hit h he)

theorem spin_row (h : Ray C (pin k) U) (ha : Active a b P) (hl : Local a C b P)
    (hu : P u = true) (he : hit a C b k u ≠ 0) :
    Turn (row a u) (col b u) (row (lhs a C U) u) := by
  refine ⟨(ha u hu).1,(ha u hu).2,scalar_eq_zero.mpr (hl.single u hu).first,row_at h a u,?_⟩
  intro hz
  have ht := ((h.left a).submatrix id (Prod.mk u)).mul_right (col b u)
  have heq := ((ht () ()).vanishing (scalar_eq_zero.mp hz)).2.1
  apply he
  rw [← pin_hit]
  change (row (a * (pin k : Mid m K) * C) u * col b u) () () = 0 at heq
  rw [row_eq,col_eq] at heq
  simpa only [pin,Matrix.mul_assoc] using heq

theorem spin_col (h : Ray C (pin k) U) (ha : Active a b P) (hl : Local a C b P)
    (hu : P u = true) (he : hit a C b u k ≠ 0) :
    Turn (col b u)ᵀ (row a u)ᵀ (col (rhs b C U) u)ᵀ := by
  refine ⟨transpose_ne (ha u hu).2,transpose_ne (ha u hu).1,?_,trace_transpose (col_at h b u),?_⟩
  · rw [← Matrix.transpose_mul,transpose_zero]
    exact scalar_eq_zero.mpr (hl.single u hu).first
  intro hz
  change (col (rhs b C U) u)ᵀ * ((row a u).map (inc K))ᵀ = 0 at hz
  rw [← Matrix.transpose_mul,transpose_zero] at hz
  have ht := TM.mul_left (row a u) ((h.right b).submatrix (Prod.mk u) id)
  have heq := ((ht () ()).vanishing (scalar_eq_zero.mp hz)).2.1
  apply he
  rw [← pin_hit]
  change (row a u * col (C * (pin k : Mid m K) * b) u) () () = 0 at heq
  rw [row_eq,col_eq] at heq
  simpa only [pin,Matrix.mul_assoc] using heq

end Rank2.Expose

