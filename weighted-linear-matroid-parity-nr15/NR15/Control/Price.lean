import NR15.Control.Sweep
import NR15.Digit.Scale
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
open NR15.Digit
open scoped symmDiff
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}

open Cost 

structure Plan where
  stage : ℕ
  loss : ℝ
  loss_ge : 0 ≤ loss
  degree : ℕ
  constant : ℕ

namespace Plan
variable (v : Plan)

def exponent := beta (v.stage+1)+v.loss
def factor (t : Stage F) :=
  ((v.constant:ℝ)+1)*t.pairs*(logFactor (t.pairs+t.rows):ℝ)^v.degree
def call (t : Stage F) (g : ℕ) :=
  v.factor t * rootRate v.stage v.loss t.rows g
def flip (t : Stage F) := v.factor t*(t.rows:ℝ)^(1/2+v.loss)
def price (t : Stage F) (c : Counts) (l : List ℕ) :=
  (l.map (v.call t)).sum + v.flip t * ((c.added:ℝ)+c.removed)
def up (t : Stage F) := v.factor t * oneScale (v.stage+1) v.loss t.rows
def target (t : Stage F) := Digit.rate v.exponent (v.degree+1) t.rows t.pairs

theorem high : 3/2 < v.exponent := by
  unfold exponent
  linarith [beta_gt (v.stage+1),v.loss_ge]

theorem fac (t : Stage F) : (t.pairs:ℝ) ≤ v.factor t := by
  have q : (1:ℝ) ≤ logFactor (t.pairs+t.rows) := by exact_mod_cast logFactor_pos _
  exact (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left
    (Nat.cast_nonneg (α:=ℝ) v.constant))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ q))

theorem one (t : Stage F) : 1 ≤ v.factor t :=
  (show (1:ℝ) ≤ t.pairs by exact_mod_cast t.bounds.2.2.2.1).trans (v.fac t)

theorem first (t : Stage F) (p : 0 < g) :
    (t.pairs:ℝ)*t.rows ≤ v.call t g := by
  have w : (1:ℝ) ≤ Real.sqrt (g:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow (by exact_mod_cast p) (by norm_num)
  exact mul_le_mul (v.fac t) ((le_mul_of_one_le_right (by positivity) w).trans
    (rate_setup v.stage g t.bounds.2.1 v.loss_ge)) (by positivity) (zero_le_one.trans (v.one t))

theorem enough (t : Stage F) (p : 0 < g) : (t.rows:ℝ) ≤ v.call t g :=
  (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ t.pairs by
    exact_mod_cast t.bounds.2.2.2.1)).trans (v.first t p)

theorem flip_ge (t : Stage F) : 0 ≤ v.flip t := by
  have h := v.one t
  unfold flip;positivity

theorem mapped (t : Stage F) (l : List ℕ) :
    (l.map (v.call t)).sum = v.factor t * rates v.stage v.loss t.rows l := by
  induction l with
  | nil => simp [rates]
  | cons g l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    unfold rates call
    rw [List.map_cons,List.sum_cons,mul_add]

theorem expr (t : Stage F) (c : Counts) (l : List ℕ) :
    v.price t c l = v.factor t*(rates v.stage v.loss t.rows l+marked v.loss t.rows c) := by
  rw [price,v.mapped,flip,marked];ring

theorem append (t : Stage F) (c b : Counts) (l z : List ℕ) :
    v.price t (c.append b) (l++z) = v.price t c l + v.price t b z := by
  simp only [price,List.map_append,List.sum_append,Counts.append,Nat.cast_add]
  ring

theorem total {b : Counts} {l : List ℕ} {y : t.Snapshot}
    (u : High t.array.matrix t.charge t.first y b l) :
    v.price t b l ≤ 135116 * v.up t := by
  rw [v.expr,up]
  linarith only [mul_le_mul_of_nonneg_left (t.total u v.stage v.loss)
    (zero_le_one.trans (v.one t))]

end Plan


end NR15.Control
