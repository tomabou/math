import Rank2.UniformMM.Select
import Rank2.UniformMM.Verified

/-! Matrix multiplication from a positive rational tolerance alone.
The selected configuration can be retained and reused for every input. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open OAI.LinearAlgebra.MatrixExponent

def squareRequest (u v : ℕ) (hv : 0 < v) : Request :=
  ⟨4*v,4*v,4*v,9*v+4*u,4*v,by omega⟩

def thinRequest (u v : ℕ) (hv : 0 < v) : Request :=
  ⟨2*v,2*v,v,4*v+2*u,2*v,by omega⟩

variable {u v : ℕ}

private theorem square_price (u v : ℕ) (hv : 0 < v) :
    ((9*v+4*u:ℕ):ℝ) / ((4*v:ℕ):ℝ) = 9/4+(u:ℝ)/v := by
  push_cast
  field_simp

private theorem thin_price (u v : ℕ) (hv : 0 < v) :
    ((4*v+2*u:ℕ):ℝ) / ((2*v:ℕ):ℝ) = 2+(u:ℝ)/v := by
  push_cast
  field_simp
  ring

private theorem half (v : ℕ) (hv : 0 < v) : (v:ℝ) / ((2*v:ℕ):ℝ) = 1/2 := by
  push_cast
  field_simp

theorem square_admissible (hu : 0 < u) (hv : 0 < v) :
    (squareRequest u v hv).Admissible := by
  have he : (0:ℝ) < (u:ℝ)/v := by positivity
  simp only [Request.Admissible, squareRequest, square_price u v hv,
    div_self (by positivity : ((4*v:ℕ):ℝ) ≠ 0)]
  norm_num [Rectangle.U, Rectangle.benchmark]
  linarith

theorem thin_admissible (hu : 0 < u) (hv : 0 < v) :
    (thinRequest u v hv).Admissible := by
  have he : (0:ℝ) < (u:ℝ)/v := by positivity
  simp only [Request.Admissible, thinRequest, thin_price u v hv, half v hv,
    div_self (by positivity : ((2*v:ℕ):ℝ) ≠ 0)]
  norm_num [Rectangle.U, Rectangle.benchmark]
  linarith

def squareConfig (u v : ℕ) (hu : 0 < u) (hv : 0 < v) : Config :=
  (squareRequest u v hv).select (square_admissible hu hv)

def thinConfig (u v : ℕ) (hu : 0 < u) (hv : 0 < v) : Config :=
  (thinRequest u v hv).select (thin_admissible hu hv)

theorem squareConfig_ok (hu : 0 < u) (hv : 0 < v) :
    ∃ C, 0 < C ∧ Solves (squareConfig u v hu hv) C 1 1 1 (9/4+(u:ℝ)/v) := by
  have hh := (squareRequest u v hv).select_ok (square_admissible hu hv)
  change (squareRequest u v hv).Sufficient (squareConfig u v hu hv) at hh
  simpa only [Request.Sufficient, squareRequest, square_price u v hv,
    div_self (by positivity : ((4*v:ℕ):ℝ) ≠ 0)] using hh

theorem thinConfig_ok (hu : 0 < u) (hv : 0 < v) :
    ∃ C, 0 < C ∧ Solves (thinConfig u v hu hv) C 1 1 (1/2) (2+(u:ℝ)/v) := by
  have hh := (thinRequest u v hv).select_ok (thin_admissible hu hv)
  change (thinRequest u v hv).Sufficient (thinConfig u v hu hv) at hh
  simpa only [Request.Sufficient, thinRequest, thin_price u v hv, half v hv,
    div_self (by positivity : ((2*v:ℕ):ℝ) ≠ 0)] using hh

end Rank2.UniformMM
