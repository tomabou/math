import Rank2.Internal.Chart
import Rank2.Internal.PowerF

/-! Polynomial tests for one chart. The argument t is the new absolute
coordinate, and u the old one. Clearing a single determinant gives
each cell degree at most two, so each interaction has degree at most six. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.ChartPoly
open Surface Transfer

abbrev Payload := Both Scalar (Mat (Ax 3) (Ax 3))
abbrev P := PowerF Payload

def site (p : Fin 2) := vector (m := 3) 0 p
def delta : P := .sub .variableX (.fixed .fst)
def old (p q : Ax 3) : P := .fixed (.get .snd p q)
def divisor (i j : Fin 2) : P :=
  .sub (.fixed (.lit (decide (i=j)))) (.mul delta (old (site i) (site j)))

def detF : P :=
  .sub (.mul (divisor 0 0) (divisor 1 1)) (.mul (divisor 0 1) (divisor 1 0))

def top (q : Ax 3) : P :=
  .sub (.mul (divisor 1 1) (old (site 0) q)) (.mul (divisor 0 1) (old (site 1) q))

def bottom (q : Ax 3) : P :=
  .sub (.mul (divisor 0 0) (old (site 1) q)) (.mul (divisor 1 0) (old (site 0) q))

def numerator (p q : Ax 3) : P :=
  .add (.mul detF (old p q)) (.mul delta
    (.add (.mul (old p (site 0)) (top q)) (.mul (old p (site 1)) (bottom q))))

def scalarF : P := numerator none none
def columnF (j : Fin 3) (p : Fin 2) : P := numerator (vector j p) none
def inner (i j : Fin 3) (p : Fin 2) : P :=
  .add (.mul (numerator (vector i p) (vector j 0)) (columnF j 0))
    (.mul (numerator (vector i p) (vector j 1)) (columnF j 1))
def edgeF (i j : Fin 3) : P :=
  .sub (.mul (columnF i 0) (inner i j 1)) (.mul (columnF i 1) (inner i j 0))

theorem deg_det : detF.bound = 2 := rfl
theorem deg_cell (p q : Ax 3) : (numerator p q).bound = 2 := by
  simp only [numerator,PowerF.bound,deg_det,delta,old,top,bottom,divisor]
  rfl
theorem deg_edge (i j : Fin 3) : (edgeF i j).bound = 6 := by
  simp only [edgeF,columnF,inner,PowerF.bound,deg_cell]
  rfl

variable {K : Type} [Field K] [DecidableEq K] {u t : K} {M : Surface 3 K}

def D (M : Surface 3 K) (x : K) := 1 - M.pivot 0 * Site.probe x

theorem at_old (p q : Ax 3) (u t : K) (M : Surface 3 K) :
    (old p q).atValue (u,M) t = M p q := by rw [old,PowerF.at_fixed]; rfl

theorem at_delta (u t : K) (M : Surface 3 K) :
    delta.atValue (u,M) t = t-u := by rw [delta,PowerF.at_sub,PowerF.at_fixed,PowerF.at_variable]; rfl

theorem at_divisor (i j : Fin 2) (u t : K) (M : Surface 3 K) :
    (divisor i j).atValue (u,M) t = D M (t-u) i j := by
  rw [divisor,PowerF.at_sub,PowerF.at_fixed,PowerF.at_mul,at_delta,at_old,D,Site.probe,
    Matrix.mul_smul,Matrix.mul_one,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [val_lit,decide_eq_true_eq,Matrix.one_apply]
  rfl

theorem at_detF (u t : K) (M : Surface 3 K) :
    detF.atValue (u,M) t = M.det 0 (t-u) := by
  rw [detF,PowerF.at_sub,PowerF.at_mul,PowerF.at_mul,at_divisor,at_divisor,at_divisor,at_divisor,
    Surface.det,Matrix.det_fin_two]
  rfl

omit [DecidableEq K] in
theorem cleared (M : Surface 3 K) (x : K) (h : M.det 0 x ≠ 0) :
    M.det 0 x • M.update 0 x = M.det 0 x • M +
      x • (M.west 0 * ((D M x).adjugate * M.north 0)) := by
  have he : M.det 0 x • (D M x)⁻¹ = (D M x).adjugate := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,show (D M x).det = M.det 0 x from rfl,
      mul_inv_cancel₀ h,one_smul]
  have hu : Site.little (M.pivot 0) x = x • (D M x)⁻¹ := by
    rw [Site.little,res,Site.probe,Matrix.smul_mul,Matrix.one_mul]
    rfl
  rw [Surface.update,Surface.offset,smul_add,hu,← he]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  rw [smul_comm (M.det 0 x) x]

theorem at_numerator (p q : Ax 3) (h : M.det 0 (t-u) ≠ 0) :
    (numerator p q).atValue (u,M) t = M.det 0 (t-u) * M.update 0 (t-u) p q := by
  have hh := congrFun (congrFun (cleared M (t-u) h) p) q
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.adjugate_fin_two,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  rw [hh]
  simp only [numerator,PowerF.at_add,PowerF.at_mul,top,bottom,PowerF.at_sub]
  rw [at_detF,at_delta,at_divisor,at_divisor,at_divisor,at_divisor,
    at_old,at_old,at_old,at_old,at_old]
  simp only [site,west,north,Matrix.submatrix_apply,id_eq]
  ring

theorem at_edge (i j : Fin 3) (h : M.det 0 (t-u) ≠ 0) :
    (edgeF i j).atValue (u,M) t = (M.det 0 (t-u))^3 * (M.update 0 (t-u)).interaction i j := by
  simp only [edgeF,columnF,inner,PowerF.at_sub,PowerF.at_mul,PowerF.at_add,at_numerator _ _ h,
    interaction_eq]
  ring

end Rank2.Internal.ChartPoly
