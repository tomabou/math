import Rank2.Forest.ExposureSpin

/-! At a nonadjacent vertex a one-site shift can only scale the
terminal directions. This is valid for the raw matrix as given,
with no diagonal modification. -/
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


variable {z : K}

theorem little_zero (hr : Resolves C (scales (spike k z)) S) (hz : a*S*b = 0) :
    row a k * Site.little (block C k k) z * col b k = 0 := by
  rw [Site.solve_eq hr,Site.lift] at hz
  rw [row_eq,col_eq]
  simpa only [Matrix.mul_assoc] using hz

theorem off_col (hr : Resolves C (scales (spike k z)) S) (hz : a*S*b = 0)
    (hl : Local a C b P) (ha : Active a b P) (hk : P k = true) (ht : P t = true)
    (he : hit a C b t k = 0) : row a t * col (moveR C S b) t = 0 := by
  have hh := little_zero hr hz
  rw [Matrix.mul_assoc] at hh
  obtain ⟨c,hc⟩ := span_col (ha k hk).1 (ha k hk).2
    (scalar_eq_zero.mpr (hl.single k hk).first) hh
  rw [Pulse.col_displaced hr,Matrix.mul_add,scalar_eq_zero.mpr (hl.single t ht).first,
    zero_add,Matrix.mul_assoc (block C t k),hc,Matrix.mul_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc,scalar_eq_zero.mpr he,smul_zero]

theorem off_row (hr : Resolves C (scales (spike k z)) S) (hz : a*S*b = 0)
    (hl : Local a C b P) (ha : Active a b P) (hk : P k = true) (ht : P t = true)
    (he : hit a C b k t = 0) : row (moveL C S a) t * col b t = 0 := by
  have hh := little_zero hr hz
  have hs : (col b k)ᵀ * (row a k)ᵀ = 0 := by
    rw [← Matrix.transpose_mul,transpose_zero]
    exact scalar_eq_zero.mpr (hl.single k hk).first
  have hu : (col b k)ᵀ * (row a k * Site.little (block C k k) z)ᵀ = 0 := by
    rw [← Matrix.transpose_mul,transpose_zero]
    exact hh
  obtain ⟨c,hc⟩ := span_col (transpose_ne (ha k hk).2) (transpose_ne (ha k hk).1) hs hu
  have hw := congrArg Matrix.transpose hc
  rw [Matrix.transpose_transpose,Matrix.transpose_smul,Matrix.transpose_transpose] at hw
  rw [Pulse.row_displaced hr,Matrix.add_mul,scalar_eq_zero.mpr (hl.single t ht).first,
    zero_add,hw,Matrix.smul_mul,Matrix.smul_mul,scalar_eq_zero.mpr he,smul_zero]

theorem aligned {A : Row K} {B : Col K} {Y : Col (Ext K)}
    (ha : A ≠ 0) (hb : B ≠ 0) (hd : A*B = 0)
    (hy : AM Y B) (hz : A.map (inc K)*Y = 0) : Parallel B Y := by
  have hu : A.map (inc K)*B.map (inc K) = 0 := by
    rw [← Matrix.map_mul,hd,Matrix.map_zero _ (map_zero _)]
  obtain ⟨c,hc⟩ := span_col (mapped_ne _ ha) (mapped_ne _ hb) hu hz
  exact ⟨c,fun he => trace_ne hy hb (hc.trans (by rw [he,zero_smul])),hc⟩

theorem spin_off_col (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (ha : Active a b P)
    (hk : P k = true) (ht : P t = true) (he : hit a C b t k = 0) :
    Parallel (col b t) (col (rhs b C U) t) := by
  have hl := hv.local_conditions
  refine aligned (ha t ht).1 (ha t ht).2 (scalar_eq_zero.mpr (hl.single t ht).first)
    (col_at h b t) ?_
  apply off_col (Pulse.sample_ray h) (spin_zero h hv hk) (hl.map (inc K)) _ hk ht
  · rw [hit_map,he,map_zero]
  · intro i hi
    exact ⟨mapped_ne (inc K) (ha i hi).1,mapped_ne (inc K) (ha i hi).2⟩

theorem spin_off_row (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (ha : Active a b P)
    (hk : P k = true) (ht : P t = true) (he : hit a C b k t = 0) :
    Parallel (row a t)ᵀ (row (lhs a C U) t)ᵀ := by
  have hl := hv.local_conditions
  refine aligned (transpose_ne (ha t ht).2) (transpose_ne (ha t ht).1) ?_
    (trace_transpose (row_at h a t)) ?_
  · rw [← Matrix.transpose_mul,transpose_zero]
    exact scalar_eq_zero.mpr (hl.single t ht).first
  change (col (b.map (inc K)) t)ᵀ * (row (lhs a C U) t)ᵀ = 0
  rw [← Matrix.transpose_mul,transpose_zero]
  apply off_row (Pulse.sample_ray h) (spin_zero h hv hk) (hl.map (inc K)) _ hk ht
  · rw [hit_map,he,map_zero]
  · intro i hi
    exact ⟨mapped_ne (inc K) (ha i hi).1,mapped_ne (inc K) (ha i hi).2⟩

end Rank2.Expose

