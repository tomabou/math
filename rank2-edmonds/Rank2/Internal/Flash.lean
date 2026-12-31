import Rank2.Internal.SquareF

/-! Homogenize the fractional update once. Every tested block of
the normalized table is represented by a common scalar denominator
and four numerators of degree at most four. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Flash
open SquareF

abbrev Data := Both (Both Scalar (Both Scalar Scalar)) (Mat (Line 5) (Line 5))
abbrev P := PowerF Data
abbrev Square := SquareF.Form Data

variable {K : Type} [Field K] [DecidableEq K] {u α β t : K} {W Z : Cells 5 K}
    {H : Data K} {M : Mat2 K} {i j : Fin 5}

def data (u α β : K) (W : Cells 5 K) : Data K := ((u,α,β),expand W)
def x : P := .mul (.fixed (.seq (.seq .fst .snd) .fst)) (.sub .variableX (.fixed (.seq .fst .fst)))
def y : P := .sub (.fixed (.lit true))
  (.mul (.fixed (.seq (.seq .fst .snd) .snd)) (.sub .variableX (.fixed (.seq .fst .fst))))
def base (i j : Fin 5) : Square := fun p q => .fixed (.get .snd (i,p) (j,q))
def side (i j : Fin 5) : Square := plus (SquareF.scale y (unit _)) (SquareF.scale x (base i j))

def center (i j : Fin 5) : Square :=
  plus (SquareF.scale y (base i j)) (SquareF.scale x (times (base i 0) (base 0 j)))

def numerator (i j : Fin 5) : Square :=
  SquareF.scale y (times (times (adj (side i 0)) (center i j)) (adj (side 0 j)))
def denominator (i j : Fin 5) : P :=
  .mul (det (side i 0)) (det (side 0 j))

theorem deg_x : x.bound ≤ 1 := le_rfl
theorem deg_y : y.bound ≤ 1 := le_rfl
theorem deg_base (i j : Fin 5) : Deg (base i j) 0 := fun _ _ => le_rfl
theorem deg_side (i j : Fin 5) : Deg (side i j) 1 :=
  ((unit_deg _).scale deg_y).plus ((deg_base i j).scale deg_x)
theorem deg_center (i j : Fin 5) : Deg (center i j) 1 :=
  ((deg_base i j).scale deg_y).plus (((deg_base i 0).times (deg_base 0 j)).scale deg_x)
theorem deg_num (i j : Fin 5) : Deg (numerator i j) 4 :=
  ((((deg_side i 0).adj.times (deg_center i j)).times (deg_side 0 j).adj).scale deg_y)
theorem deg_den (i j : Fin 5) : (denominator i j).bound ≤ 4 :=
  Nat.add_le_add (deg_side i 0).det (deg_side 0 j).det

@[simp] theorem ev_x (u α β : K) (W : Cells 5 K) (t : K) :
    x.atValue (data u α β W) t = α*(t-u) := by
  simp only [x,PowerF.at_mul,PowerF.at_sub,PowerF.at_variable,PowerF.at_fixed]; rfl

@[simp] theorem ev_y (u α β : K) (W : Cells 5 K) (t : K) :
    y.atValue (data u α β W) t = 1-β*(t-u) := by
  simp only [y,PowerF.at_mul,PowerF.at_sub,PowerF.at_variable,PowerF.at_fixed]; rfl

@[simp] theorem ev_base (u α β : K) (W : Cells 5 K) (i j : Fin 5) (t : K) :
    ev (base i j) (data u α β W) t = W i j := by
  ext p q
  rw [← ev_cell,base,PowerF.at_fixed]; rfl

def lval (u α β t : K) := α*(t-u)/(1-β*(t-u))

theorem ev_side (hy : 1-β*(t-u) ≠ 0) (α : K) (W : Cells 5 K) (i j : Fin 5) :
    ev (side i j) (data u α β W) t = (1-β*(t-u)) • tilt (lval u α β t) (W i j) := by
  simp only [side,ev_plus,ev_scale,ev_unit,ev_x,ev_y,ev_base,
    tilt,smul_add,smul_smul,lval,mul_div_cancel₀ _ hy]

theorem ev_center (hy : 1-β*(t-u) ≠ 0) (α : K) (W : Cells 5 K) (i j : Fin 5) :
    ev (center i j) (data u α β W) t = (1-β*(t-u)) •
      (W i j + lval u α β t • (W i 0 * W 0 j)) := by
  simp only [center,ev_plus,ev_scale,ev_times,ev_x,ev_y,ev_base,smul_add,
    smul_smul,lval,mul_div_cancel₀ _ hy]

def Represents (H : Data K) (t : K) (i j : Fin 5) (M : Mat2 K) :=
  (denominator i j).atValue H t ≠ 0 ∧
  ev (numerator i j) H t = (denominator i j).atValue H t • M

def Clean (H : Data K) (t : K) (i j : Fin 5) :=
  (det (side i 0)).atValue H t ≠ 0 ∧ (det (side 0 j)).atValue H t ≠ 0

theorem represent (hy : 1-β*(t-u) ≠ 0) (hd : Clean (data u α β W) t i j)
    (hs : Step W Z 0 (lval u α β t) i j) :
    Represents (data u α β W) t i j (Z i j) := by
  have he :
      (1-β*(t-u)) • ev (center i j) (data u α β W) t =
      ev (side i 0) (data u α β W) t * Z i j * ev (side 0 j) (data u α β W) t := by
    rw [ev_center hy,← show _ = _ from hs,ev_side hy,ev_side hy,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.smul_mul]
  unfold Represents
  rw [denominator,PowerF.at_mul]
  refine ⟨mul_ne_zero hd.1 hd.2,?_⟩
  rw [numerator,ev_scale,ev_y,ev_times,ev_times,ev_adj,ev_adj,ev_det,ev_det,
    ← Matrix.smul_mul,← Matrix.mul_smul,he,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,smul_smul]

@[simp] theorem start_side (u α β : K) (W : Cells 5 K) (i j : Fin 5) :
    (det (side i j)).atValue (data u α β W) u = 1 := by
  simp only [ev_det,ev_side (by simp : 1-β*(u-u) ≠ 0)]
  simp [tilt,lval]

theorem start (u α β : K) (W : Cells 5 K) (i j : Fin 5) :
    Represents (data u α β W) u i j (W i j) :=
  represent (Z := W) (by simp) (by simp only [Clean,start_side,one_ne_zero,ne_eq,not_false_eq_true,and_self]) (by simp [Step,tilt,lval])

end Rank2.Internal.Star.Flash
