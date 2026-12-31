import Rank2.Forest.First

/-! The response to one variable, through first order at the center. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Pencil Transfer

variable {m : ℕ} {K : Type} [Field K]

def onePoint (i : Fin m) : Support m := fun j => decide (j = i)

def dx (t : Fin m → K) (i : Fin m) := disp (onePoint i) t i

def atOne (C : Mid m K) (t : Fin m → K) (i : Fin m) :=
  res (C.map (liftHom m K)) (displacement (onePoint i) t)

def newC (C : Mid m K) (t : Fin m → K) (i : Fin m) :=
  advance (C.map (liftHom m K)) (atOne C t i)

def newB (C : Mid m K) (b : Right m K) (t : Fin m → K) (i : Fin m) :=
  moveR (C.map (liftHom m K)) (atOne C t i) (b.map (liftHom m K))

theorem dx_ne (t : Fin m → K) (i : Fin m) : dx t i ≠ 0 := by
  intro he
  have hp : variableAt (onePoint i) t i = 0 :=
    (IsFractionRing.injective (Pol m K) (FunctionField m K)) (he.trans (map_zero _).symm)
  have e := congrArg (MvPolynomial.eval (fun j => t j+1)) hp
  simp [variableAt,onePoint] at e

theorem dx_pin (t : Fin m → K) (i : Fin m) :
    displacement (onePoint i) t = dx t i • pin i := by
  rw [← scales_disp,pin_eq]
  ext p q
  by_cases he : p = q
  · subst q
    by_cases hp : p.1 = i
    · simp [scales,dx,hp]
    · simp [scales,disp,variableAt,onePoint,hp]
  · simp [scales,he]

theorem pin_map (i : Fin m) :
    (pin (K := K) i).map (liftHom m K) = pin i := by
  rw [pin_eq,pin_eq]
  ext p q
  by_cases he : p = q
  · subst q
    by_cases hp : p.1 = i <;> simp [scales,hp]
  · simp [scales,he]

theorem one_response (C : Mid m K) (t : Fin m → K) (i : Fin m) :
    MatrixFirst t (dx t i) (atOne C t i) 0 (pin i) := by
  let Y := atOne C t i
  let A := C.map (liftHom m K)
  have hy : MatAt t Y 0 := res_origin C (onePoint i) t
  have hp : MatAt t (pin i) (pin i) := by
    rw [← pin_map (K := K) i]
    exact MatAt.const _ _
  have hz := hp.add ((hp.mul (MatAt.const t C)).mul hy)
  rw [Matrix.mul_zero,add_zero] at hz
  have he : Y = dx t i • (pin i + pin i * A * Y) := by
    have e := (of_regular (displacement_regular C (onePoint i) t)).left
    change displacement (onePoint i) t + displacement (onePoint i) t * A * Y = Y at e
    rw [dx_pin, Matrix.smul_mul, Matrix.smul_mul,← smul_add] at e
    exact e.symm
  intro p q
  refine ⟨hy p q,((pin i + pin i * A * Y) : Mid m (FunctionField m K)) p q,?_,hz p q⟩
  change Y p q = _
  rw [Matrix.zero_apply,map_zero,zero_add]
  exact congrArg (fun M => M p q) he

theorem newC_first (C : Mid m K) (t : Fin m → K) (i : Fin m) :
    MatrixFirst t (dx t i) (newC C t i) C (C * pin i * C) := by
  have hc := MatrixFirst.const t (dx t i) C
  have h := hc.add ((hc.mul (one_response C t i)).mul hc)
  simpa only [newC,advance,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,zero_add] using h

theorem newB_first (C : Mid m K) (b : Right m K) (t : Fin m → K) (i : Fin m) :
    MatrixFirst t (dx t i) (newB C b t i) b (C * pin i * b) := by
  have hc := MatrixFirst.const t (dx t i) C
  have hb := MatrixFirst.const t (dx t i) b
  have h := hb.add ((hc.mul (one_response C t i)).mul hb)
  simpa only [newB,moveR,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,zero_add] using h

theorem block_pin (C D : Mid m K) (s i j : Fin m) :
    block (C * pin s * D) i j = block C i s * block D s j := by
  simp only [block_eq,pin,Matrix.mul_assoc]

theorem col_pin (C : Mid m K) (b : Right m K) (s i : Fin m) :
    col (C * pin s * b) i = block C i s * col b s := by
  simp only [col_eq,block_eq,pin,Matrix.mul_assoc]

theorem block_first (C : Mid m K) (t : Fin m → K) (s i j : Fin m) :
    MatrixFirst t (dx t s) (block (newC C t s) i j) (block C i j)
      (block C i s * block C s j) := by
  rw [← block_pin]
  exact (newC_first C t s).on_block i j

theorem col_first (C : Mid m K) (b : Right m K) (t : Fin m → K) (s i : Fin m) :
    MatrixFirst t (dx t s) (col (newB C b t s) i) (col b i)
      (block C i s * col b s) := by
  rw [← col_pin]
  exact (newB_first C b t s).on_col i

end Rank2.Forest
