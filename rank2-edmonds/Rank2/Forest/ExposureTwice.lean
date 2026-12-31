import Rank2.Forest.ExposureTrace

/-! Separate both coefficients of the two-by-two remainder.
Collections of equations are kept over the extension field only
for this algebraic proof. -/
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


theorem twice {A : Row K} {B D : Col K}
    {A' : Row (Ext K)} {B' : Col (Ext K)}
    {A'' : Row (Ext (Ext K))} {B'' : Col (Ext (Ext K))}
    {E : Mat2 K}
    (he : Turn A D A') (hf : Parallel B B') (hg : AM A'' A')
    {Q' : Row (Ext K)} (hh : Turn B'ᵀ Q'ᵀ B''ᵀ)
    (h₁ : A'*E.map (inc K)*B' = 0)
    (h₂ : A''*(E.map (inc K)).map (inc (Ext K))*B'' = 0) : E = 0 := by
  by_contra h
  have ht := he.detect h
  have hd := he.stop hf h₁
  have hv := hg.mul (AM.const (E.map (inc K)))
  refine hh.restart hv ht ?_ h₂
  rw [Matrix.mul_assoc,← Matrix.map_mul,hd,Matrix.map_zero _ (map_zero _),Matrix.mul_zero]

theorem sample_fact_row (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (ha : Active a b P)
    (hk : P k = true) (hi : P i = true) (hj : P j = true) (he : hit a C b i j ≠ 0)
    {E : Mat2 K} (hu : Fault a C b i j u t E) (ht : Fault a C b i j k t 0) :
    Fault (lhs a C U) (mid C U) (rhs b C U) i j u t (E.map (inc K)) := by
  have hp : Pivot a C b i j := raw_left (hv.local_conditions.framed ha) hi hj he
  exact (spin_op h hv hk).row (hp.map _) (spin_pivot h hv ha hk hi hj he)
    ((hp.mapped _).mpr hu) ((hp.transmit _).mpr ht)

theorem sample_fact_col (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (ha : Active a b P)
    (hk : P k = true) (hi : P i = true) (hj : P j = true) (he : hit a C b i j ≠ 0)
    {E : Mat2 K} (hu : Fault a C b i j u t E) (ht : Fault a C b i j u k 0) :
    Fault (lhs a C U) (mid C U) (rhs b C U) i j u t (E.map (inc K)) := by
  have hp : Pivot a C b i j := raw_left (hv.local_conditions.framed ha) hi hj he
  exact (spin_op h hv hk).col (hp.map _) (spin_pivot h hv ha hk hi hj he)
    ((hp.mapped _).mpr hu) ((hp.transmit _).mpr ht)

theorem spin_row_preserves (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (ha : Active a b P)
    (hk : P k = true) (hi : P i = true) (hj : P j = true) (he : hit a C b i j ≠ 0)
    (hu : Fault a C b i j u t 0) (ht : Fault a C b i j k t 0) :
    Fault (lhs a C U) (mid C U) (rhs b C U) i j u t 0 := by
  simpa only [Matrix.map_zero _ (map_zero _)] using sample_fact_row h hv ha hk hi hj he hu ht

theorem spin_col_preserves (h : Ray C (pin k) U) (hv : Vanishes a C b P 0) (ha : Active a b P)
    (hk : P k = true) (hi : P i = true) (hj : P j = true) (he : hit a C b i j ≠ 0)
    (hu : Fault a C b i j u t 0) (ht : Fault a C b i j u k 0) :
    Fault (lhs a C U) (mid C U) (rhs b C U) i j u t 0 := by
  simpa only [Matrix.map_zero _ (map_zero _)] using sample_fact_col h hv ha hk hi hj he hu ht

end Rank2.Expose

