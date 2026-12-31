import Rank2.Internal.Adjoint
import Rank2.Internal.Displacement

/-! Coordinate equations for the state and the scalar output. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer Pencil

variable {K : Type} [Field K] {m : ℕ} {x : Fin m → K} {s : Support m}
    {a : Left m K} {b w : Right m K} {C S : Mid m K} {F G : Frames m K}

abbrev State (m : ℕ) (K : Type) := Fin m → Matrix (Fin 2) Unit K

def state (G : Frames m K) (w : Right m K) : State m K :=
  fun i => G i * col w i

def On (s : Support m) (w : Right m K) : Prop :=
  ∀ i, s i = false → col w i = 0

def StateOn (s : Support m) (u : State m K) : Prop :=
  ∀ i, s i = false → u i = 0

theorem col_scale (x : Fin m → K) (w : Right m K) (i : Fin m) :
    col (scales x * w) i = x i • col w i := by
  ext p l
  simp [scales,Matrix.diagonal_mul]

theorem col_sum (C : Mid m K) (w : Right m K) (i : Fin m) :
    col (C * w) i = ∑ j, block C i j * col w j := by
  ext p l
  simp [Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem row_col_sum (a : Left m K) (w : Right m K) :
    (a * w) () () = ∑ i, (row a i * col w i) () () := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type]

theorem solve_block (h : Resolves C (scales x) S) (b : Right m K) (i : Fin m) :
    col (S*b) i = x i • (col b i + ∑ j, block C i j * col (S*b) j) := by
  have e : S*b = scales x * (b + C*(S*b)) := by
    rw [Matrix.mul_add,← Matrix.mul_assoc _ C,← Matrix.mul_assoc _ S,← Matrix.add_mul,h.left]
  conv_lhs => rw [e,col_scale]
  rw [← col_sum]
  rfl

theorem On.solve (h : Resolves C (scales x) S) (hx : Supported s x) (b : Right m K) :
    On s (S*b) := by
  intro i hi
  rw [solve_block h,hx i hi,zero_smul]

theorem On.state (h : On s w) (G : Frames m K) : StateOn s (Internal.state G w) := by
  intro i hi
  rw [Internal.state,h i hi,Matrix.mul_zero]

theorem Framed.to_state (h : Framed a b s F G) (hw : On s w) (i : Fin m) :
    F i * state G w i = col w i := by
  cases hi : s i
  · rw [hw i hi,hw.state G i hi,Matrix.mul_zero]
  · exact h.reduce hi _

theorem Framed.inputs (h : Framed a b s F G) {i : Fin m} (hi : s i = true) (p : Fin 2) :
    (G i * col b i) p () = if p = 0 then 1 else 0 := by
  have inv : G i * F i = 1 := mul_eq_one_comm.mp (h.inv i hi)
  have e := congrFun (congrFun inv p) 0
  simpa only [Matrix.mul_apply,h.input _ hi, Matrix.one_apply,col_apply] using e

theorem Framed.scalar_output (h : Framed a b s F G) (hw : On s w) :
    (a * w) () () = ∑ i, state G w i 1 () := by
  rw [row_col_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : s i
  · rw [hw i hi,hw.state G i hi,Matrix.mul_zero]; rfl
  · simp only [state,Matrix.mul_apply,h.output i hi,row_apply]

theorem Framed.state_eq (hf : Framed a b s F G) (h : Resolves C (scales x) S)
    (hx : Supported s x) (i : Fin m) (p : Fin 2) :
    let u := state G (S*b)
    let W := cells F C G
    u i p () = x i * ((if p = 0 then 1 else 0) +
      ∑ j, (W i j p 0 * u j 0 () + W i j p 1 * u j 1 ())) := by
  dsimp only
  have hw := On.solve h hx b
  cases hi : s i
  · rw [hw.state G i hi,hx i hi,zero_mul]; rfl
  · have he : state G (S*b) i =
        x i • (G i * col b i + ∑ j, cells F C G i j * state G (S*b) j) := by
      conv_lhs => rw [state,solve_block h,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sum]
      simp only [cells,Matrix.mul_assoc,hf.to_state hw]
    rw [he,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,hf.inputs hi,Matrix.sum_apply]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]

end Rank2.Internal
