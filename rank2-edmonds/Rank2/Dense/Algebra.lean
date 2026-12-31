import Rank2.Internal.AuditDense
import Rank2.Large.Test

/-! The rank-two promise makes two scalar pivot eliminations exact.
This argument works with repeated row and column indices and in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open Matrix Run Code
variable {n p m w b : ℕ} {K : Type} [Field K]


abbrev Block (n p : ℕ) (K : Type) := Matrix (Fin n) (Fin p) K
abbrev Corner (n p : ℕ) := Option (Fin n × Fin p)

def column (A : Block n p K) : Corner n p → Fin n → K
  | none, _ => 0
  | some z, i => A i z.2

def row (A : Block n p K) : Corner n p → Fin p → K
  | none, _ => 0
  | some z, j => A z.1 j / A z.1 z.2

def rest (A : Block n p K) (d : Corner n p) : Block n p K :=
  Matrix.of fun i j => A i j - column A d i * row A d j

def U (A : Block n p K) (d e : Corner n p) : Block n 2 K :=
  Matrix.of fun i t => if t = 0 then column A d i else column (rest A d) e i

def V (A : Block n p K) (d e : Corner n p) : Block 2 p K :=
  Matrix.of fun t j => if t = 0 then row A d j else row (rest A d) e j

def Found (A : Block n p K) (d : Corner n p) : Prop :=
  Large.Flow.Hit (fun z : Fin n × Fin p => A z.1 z.2 ≠ 0) d

variable {A : Block n p K} {d e : Corner n p}

private theorem identity (a b c d e f g h i : K) (ha : a ≠ 0) :
    a*((e-d*(b/a))*(i-g*(c/a))-(f-d*(c/a))*(h-g*(b/a))) =
      a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g := by
  field_simp
  ring

/-- The Schur complement has zero two-by-two determinants. -/
theorem two_minor (hA : A.rank ≤ 2) (hd : Found A d)
    (i k : Fin n) (j l : Fin p) :
    rest A d i j * rest A d k l - rest A d i l * rest A d k j = 0 := by
  cases d with
  | none =>
    have hz (u : Fin n) (v : Fin p) : A u v = 0 :=
      not_not.mp (hd (u,v))
    simp [rest,column,row,hz]
  | some z =>
    have hp : A z.1 z.2 ≠ 0 := hd
    let B := A.submatrix ![z.1,i,k] ![z.2,j,l]
    have hz : B.det = 0 := by
      by_contra hn
      have hc : 3 ≤ A.rank :=
        minor_le (A := A) (i := ![z.1,i,k]) (j := ![z.2,j,l]) hn
      omega
    apply (mul_eq_zero.mp (show A z.1 z.2 * _ = 0 from ?_)).resolve_left hp
    rw [← hz, Matrix.det_fin_three B]
    exact identity (A z.1 z.2) (A z.1 j) (A z.1 l) (A i z.2) (A i j) (A i l)
      (A k z.2) (A k j) (A k l) hp

theorem zero_after (hA : A.rank ≤ 2) (hd : Found A d) (he : Found (rest A d) e)
    (i : Fin n) (j : Fin p) :
    rest A d i j = column (rest A d) e i * row (rest A d) e j := by
  cases e with
  | none =>
    have hz : rest A d i j = 0 := not_not.mp (he (i,j))
    simp [column,row,hz]
  | some z =>
    have hp : rest A d z.1 z.2 ≠ 0 := he
    rw [column,row,← mul_div_assoc]
    exact (eq_div_iff hp).mpr (sub_eq_zero.mp (two_minor hA hd i z.1 j z.2))

theorem factors (hA : A.rank ≤ 2) (hd : Found A d) (he : Found (rest A d) e) :
    U A d e * V A d e = A := by
  ext i j
  simp [Matrix.mul_apply,Fin.sum_univ_two,U,V]
  rw [← zero_after hA hd he]
  simp [rest]

end Rank2.Audit.Dense
