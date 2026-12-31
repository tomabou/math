import Rank2.Forest.ExposureAtomic
import Rank2.Forest.Two
import Rank2.Internal.PulseSample

/-! Separating two directions by two formal one-coordinate shifts.
The same calculation applies to the transpose of the opposite
border error. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (AM Ext At inc)

variable {J : Type} {A : Row K} {B B₀ : Col K} {R : Row (Ext K)} {E : Mat2 K}

theorem scalar_eq_zero {T : Matrix Unit Unit K} : T = 0 ↔ T () () = 0 :=
  ⟨fun h => by rw [h];rfl,fun h => Matrix.ext fun _ _ => h⟩

theorem transpose_zero {I J : Type} {T : Matrix I J K} : Tᵀ = 0 ↔ T = 0 := by
  simpa only [Matrix.transpose_zero] using
    (Matrix.transpose_inj (A := T) (B := (0 : Matrix I J K)))

theorem transpose_ne {I J : Type} {T : Matrix I J K} (h : T ≠ 0) : Tᵀ ≠ 0 :=
  mt transpose_zero.mp h

theorem trace_zero {I J : Type} {X : Matrix I J (Ext K)} {Y : Matrix I J K}
    (h : AM X Y) (hx : X = 0) : Y = 0 := by
  subst X
  exact Matrix.ext fun i j => (h i j).unique (At.zero K)

theorem trace_ne {I J : Type} {X : Matrix I J (Ext K)} {Y : Matrix I J K}
    (h : AM X Y) (hy : Y ≠ 0) : X ≠ 0 := mt (trace_zero h) hy

theorem trace_transpose {I J : Type} {X : Matrix I J (Ext K)} {Y : Matrix I J K}
    (h : AM X Y) : AM Xᵀ Yᵀ := fun i j => h j i

theorem span_col (ha : A ≠ 0) (hb : B ≠ 0) (hd : A*B = 0)
    (hv : A*B₀ = 0) : ∃ c : K, B₀ = c • B :=
  (Forest.parallel hb).mp ((Forest.same_kernel ha hb (scalar_eq_zero.mp hd)).mp
    (scalar_eq_zero.mp hv))

theorem separate (ha : A ≠ 0) (hb : B ≠ 0) (hd : A*B = 0) (hv : A*B₀ = 0)
    {D : Row K} (ht : D*B ≠ 0) (hz : D*B₀ = 0) : B₀ = 0 := by
  obtain ⟨c,rfl⟩ := span_col ha hb hd hv
  rw [Matrix.mul_smul] at hz
  rw [(smul_eq_zero.mp hz).resolve_right ht,zero_smul]

structure Turn (A : Row K) (B : Col K) (R : Row (Ext K)) : Prop where
  old : A ≠ 0
  direction : B ≠ 0
  orthogonal : A*B = 0
  trace : AM R A
  new : R*B.map (inc K) ≠ 0

theorem Turn.detect (h : Turn A B R) {T : Matrix (Fin 2) J K} (ht : T ≠ 0) :
    R*T.map (inc K) ≠ 0 := by
  intro hz
  have hu := trace_zero (h.trace.mul (AM.const T)) hz
  apply ht
  ext i j
  let Y := T.submatrix id (fun _ : Unit => j)
  have ha : (A.map (inc K)) * B.map (inc K) = 0 := by
    rw [← Matrix.map_mul,h.orthogonal,Matrix.map_zero _ (map_zero _)]
  have hh : A*Y = 0 := by
    apply scalar_eq_zero.mpr
    simpa only [Y,Matrix.mul_apply,Matrix.submatrix_apply,id,Matrix.zero_apply] using
      congrFun (congrFun hu ()) j
  have hv : A.map (inc K) * Y.map (inc K) = 0 := by
    rw [← Matrix.map_mul,hh,Matrix.map_zero _ (map_zero _)]
  have hs : R * Y.map (inc K) = 0 := by
    apply scalar_eq_zero.mpr
    simpa only [Y,Matrix.mul_apply,Matrix.map_apply,Matrix.submatrix_apply,id,Matrix.zero_apply] using
      congrFun (congrFun hz ()) j
  have hx := separate (mapped_ne _ h.old) (mapped_ne _ h.direction) ha hv h.new hs
  exact congrFun (congrFun (trace_zero (AM.const Y) hx) i) ()

def Parallel (B : Col K) (F : Col (Ext K)) := ∃ c : Ext K, c ≠ 0 ∧ F = c • B.map (inc K)

theorem Turn.stop (h : Turn A B R) {V : Col (Ext K)} (hv : Parallel B₀ V)
    (hz : R*E.map (inc K)*V = 0) : E.map (inc K)*V = 0 := by
  obtain ⟨c,hc,rfl⟩ := hv
  rw [Matrix.mul_smul,Matrix.mul_assoc,← Matrix.map_mul] at hz
  have hh : E*B₀ = 0 := by
    by_contra he
    exact h.detect he ((smul_eq_zero.mp hz).resolve_left hc)
  rw [Matrix.mul_smul,← Matrix.map_mul,hh,Matrix.map_zero _ (map_zero _),smul_zero]

theorem Turn.restart {V : Col (Ext K)} (h : Turn B₀ᵀ Aᵀ Vᵀ) {D : Row (Ext K)}
    {T : Row K} (hh : AM D T) (ht : T ≠ 0) (hz : D*B₀.map (inc K) = 0) :
    D*V ≠ 0 := by
  intro h₁
  have ha : Dᵀ ≠ 0 := transpose_ne (trace_ne hh ht)
  have hc : (B₀ᵀ).map (inc K) * Dᵀ = 0 := by
    change (B₀.map (inc K))ᵀ*Dᵀ = 0
    rw [← Matrix.transpose_mul,hz,Matrix.transpose_zero]
  exact ha (separate (mapped_ne _ h.old) (mapped_ne _ h.direction) (by
    rw [← Matrix.map_mul,h.orthogonal,Matrix.map_zero _ (map_zero _)]) hc h.new
    (by rw [← Matrix.transpose_mul,h₁,Matrix.transpose_zero]))

end Rank2.Expose

