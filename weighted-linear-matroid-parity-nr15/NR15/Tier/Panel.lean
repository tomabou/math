import NR15.Tier.WireCost
import NR15.Matrix.Multiply

/-! Rectangular multiplication when the inner bound may be much
smaller than either outer dimension. The bound and both outer
dimensions are numerical inputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Panel
open NR53 NR15.Rect
variable {F : Type} [Field F] [DecidableEq F]

abbrev Box (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) × Grid F × Grid F
abbrev d (x : Box F) := x.1.1.1
abbrev h (x : Box F) := x.1.1.2
abbrev m (x : Box F) := x.1.2.1
abbrev n (x : Box F) := x.1.2.2
abbrev M (x : Box F) := x.2.1
abbrev N (x : Box F) := x.2.2

def rate (a b c : ℕ) := ((a:ℝ)+b)*(c+b)*((b:ℝ)^(1/2:ℝ))
def fee (x : Box F) := rate (d x) (h x) (n x)
def unit (x : Box F) := wideTime (9/4+1/4) (h x) (n x+h x)
def count (x : Box F) := d x/h x+1

def slice (x : Box F) (k : ℕ) : Job F :=
  ((h x,m x),tab (fun _ => 0) (h x) (fun i => M x (k*h x+i)),N x)

def parts (x : Box F) := tab (fun _ _ => 0) (count x)
  (fun k => wide (slice x k) (n x+h x))

theorem parts_eq (x : Box F) (p : 0 < h x) :
    rectangle (d x) (n x) (fun i j => parts x (i/h x) (i%h x) j) =
    multiply (M x) (N x) (d x) (m x) (n x) := by
  apply rectangle_congr
  intro i j u v
  have b : i/h x < count x := Nat.lt_succ_of_le (Nat.div_le_div_right u.le)
  have t := Nat.mod_lt i p
  have e : i/h x*h x+i%h x = i := by rw [mul_comm,add_comm,Nat.mod_add_div]
  rw [parts,tab_in _ _ b,wide]
  dsimp only [slice]
  rw [rectangle_in _ t (v.trans_le (Nat.le_add_right _ _))]
  simp only [dot,tab_in _ _ t,e]

theorem area {a b c : ℕ} (p : 0 < b) :
    ((a:ℝ)+b)*(c+b) ≤ rate a b c :=
  le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by exact_mod_cast p) (by norm_num))

theorem room {a b c : ℕ} (p : 0 < b) :
    (a:ℝ) ≤ rate a b c ∧ (c:ℝ) ≤ rate a b c ∧ (a:ℝ)*c ≤ rate a b c := by
  exact Wire.GridOp.grid (m:=a+b) (t:=c+b) (by omega) (by omega)
    (by push_cast;exact area p) (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem per (x : Box F) (p : 0 < h x) : (h x:ℝ) ≤ unit x := by
  have e : (1:ℝ) ≤ (↑(n x+h x:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n x+h x by omega)
  exact (le_mul_of_one_le_right (by positivity) e).trans (wide_cover p (by norm_num))

theorem combined (x : Box F) (p : 0 < h x) : (count x:ℝ)*unit x ≤ fee x := by
  have b : (count x:ℝ)*h x ≤ d x+h x := by
    exact_mod_cast (show count x * h x ≤ d x+h x by
      rw [count,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have r : (h x:ℝ)^(9/4+1/4-1:ℝ) = h x*(h x:ℝ)^(1/2:ℝ) := by
    rw [show (9/4+1/4-1:ℝ) = 1+1/2 by norm_num,Real.rpow_add (by positivity : (0:ℝ) < h x),
      Real.rpow_one]
  unfold unit wideTime fee rate
  rw [r,Nat.cast_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b
    (show 0 ≤ (n x:ℝ)+h x by positivity)) (by positivity))
  exact le_of_eq (by ring)

end NR15.Tier.Panel
