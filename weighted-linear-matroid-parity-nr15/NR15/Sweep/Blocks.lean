import NR15.Sweep.Scalars

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sweep

open NR53 NR53.Windows NR53.Nested Finset
open NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Batch F} {i j n m c p : ℕ} {δ : ℝ}

/-- An invocation stores the height allowance at the stride slot.
The actual stride is computed using just the two dimensions and that allowance. -/
def fit (x : Batch F) : Batch F :=
  ((x.1.1,Dimensions.stride (cols x) (rows x) (step x) 1,rank x),x.2)

def side (x : Batch F) := min (cols x) (rows x)

structure Good (x : Batch F) (n c p : ℕ) : Prop extends Interval.Supported x where
  pos : 0 < step x
  width : side x ≤ step x * step x
  inner : rank x ≤ step x
  horizontal : cols x ≤ n
  vertical : rows x ≤ n
  loads : cover x (c+p)

theorem Good.large (a : Good x n c p) (h : step x ≤ side x) :
    Interval.Conditions (fit x) n (step x) 1 c p := by
  refine ⟨⟨a.support,a.interval⟩,⟨a.pos,by decide,?_,a.width⟩,rfl,?_,
      a.horizontal,a.vertical,?_⟩
  · rw [mul_one]; exact h
  · rw [mul_one]; exact a.inner
  · intro i hi; rw [one_mul,one_mul]; exact a.loads i hi

theorem Good.area (a : Good x n c p) (h : ¬ step x ≤ side x) :
    rows x * cols x ≤ n * step x := by
  rcases le_total (cols x) (rows x) with le|le
  · have b := lt_of_not_ge h
    rw [side,min_eq_left le] at b
    exact Nat.mul_le_mul a.vertical b.le
  · have b := lt_of_not_ge h
    rw [side,min_eq_right le] at b
    rw [mul_comm]
    exact Nat.mul_le_mul a.horizontal b.le

def bill (x : Batch F) (n c p : ℕ) :=
  prep x + cost x (c+4) + 2*n*step x*p
def rate (δ : ℝ) (x : Batch F) (n c p : ℕ) :=
  ((step x * step x : ℕ) : ℝ)^δ * (bill x n c p:ℝ)

theorem Good.room (a : Good x n c p) (q : 0 ≤ δ) :
    (bill x n c p:ℝ) ≤ rate δ x n c p :=
  le_mul_of_one_le_left (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos a.pos a.pos)) q)

theorem Good.sparse (a : Good x n c p) (q : 0 ≤ δ) (h : ¬ step x ≤ side x) :
    ((prep x + cost x (c+p):ℕ):ℝ) ≤ rate δ x n c p := by
  refine le_trans (Nat.cast_le.mpr ?_) (a.room q)
  unfold bill cost
  nlinarith [Nat.zero_le (n*step x*p),Nat.zero_le (rows x*cols x),Nat.mul_le_mul_right p (a.area h)]

theorem Good.full (a : Good x n c p) (q : 0 ≤ δ) :
    ((min (cols (fit x)) (rows (fit x)) : ℕ):ℝ)^δ *
      ((cols (fit x)*rows (fit x)*(c+5) + 2*n*step x*p:ℕ):ℝ) ≤ rate δ x n c p := by
  refine mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr a.width) q)
    (Nat.cast_le.mpr ?_) (by positivity) (by positivity)
  change cols x * rows x * (c+5) + _ ≤ _
  unfold bill cost
  nlinarith


end NR15.Sweep
