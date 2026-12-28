import GMP.Reduction.Array

/-!
# Exact costs of stable reduction and recovery of the input labels

All counts are fixed-record costs. The statistics in the formula are
counts of taken branches, obtained from the input and the returned
mask. There is no extra counting pass in the algorithm.
-/

namespace GMP.Reduction.ArrayCode.Exact

open Cost

variable {n m : ℕ}

/-- Number of taken tests among the first n positions. -/
def hits (f : Flag) : ℕ → ℕ
  | 0 => 0
  | i+1 => hits f i + if (f i).1 then 1 else 0

theorem iterations {X : Type} (x : X) (n : ℕ) (body : ℕ → X → Run X)
    (f : Flag) (c d : ℕ)
    (price : ∀ i < n, ∀ y, (body i y).2 = c + if (f i).1 then d else 0) :
    (Cost.loop n body x).2 = 1 + n*(c+2) + hits f n*d := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [loop_succ]
    dsimp only
    rw [ih (fun i hi => price i (by omega)),price n (by omega),hits,Nat.succ_mul,Nat.add_mul]
    cases (f n).1 <;> simp only [ite_true,Bool.false_eq_true,ite_false,Nat.one_mul,Nat.zero_mul]
    all_goals omega

theorem flat {X : Type} (x : X) (n : ℕ) (body : ℕ → X → Run X) (c : ℕ)
    (price : ∀ i, ∀ y, (body i y).2 = c) :
    (Cost.loop n body x).2 = 1 + n*(c+2) := by
  simpa using iterations x n body (fun _ => ret false) c 0 (by intro i _ y; simp [price])

/-- The conditional scatter always pays for the test. Only a positive
answer fetches the destination and pays for the binding and write. -/
theorem mark_cost (n m : ℕ) (f : Flag) (a : Array ℕ) (c : ℕ)
    (hc : ∀ i < m, (f i).2 = c) :
    (mark n m f (pickup a)).2 = 3 + 3*n + m*(c+3) + 3*hits f m := by
  have body (i) (hi : i < m) (t : Array ℕ) :
      (setWhen f (pickup a) i t).2 = (c+1) + if (f i).1 then 3 else 0 := by
    simp only [setWhen,branch,hc i hi,pickup,Cost.bind,Cost.read,Cost.write,ret]
    cases (f i).1 <;> simp
  simp only [mark,Cost.bind,alloc]
  rw [iterations _ _ _ _ _ _ body]
  simp only [Nat.mul_add]
  omega

theorem tab_cost (f : Digit) (n c : ℕ) (hc : ∀ i, (f i).2 = c) :
    (tabulate n f).2 = 3 + n*(c+7) := by
  have body (i) (t : Array ℕ) : (tabStep f i t).2 = c+2 := by
    simp only [tabStep,Cost.bind,Cost.write,hc]
  simp only [tabulate,Cost.bind,alloc]
  rw [flat _ _ _ _ body]
  simp only [Nat.mul_add]
  omega

theorem table_cost (f : Flag) (n c : ℕ) (hc : ∀ i, (f i).2 = c) :
    (booleanTable n f).2 = 3 + n*(c+7) := by
  have body (i) (t : Array Bool) : (booleanStep f i t).2 = c+2 := by
    simp only [booleanStep,Cost.bind,Cost.write,hc]
  simp only [booleanTable,Cost.bind,alloc]
  rw [flat _ _ _ _ body]
  simp only [Nat.mul_add]
  omega

theorem number_cost (a : Array ℕ) :
    (number a).2 = 7 + 12*a.size + 6*hits (isMarked a) a.size := by
  have body (i) (_ : i < a.size) (t : Numbers) :
      (assign a i t).2 = 4 + if (isMarked a i).1 then 6 else 0 := by
    rw [assign,branch]
    cases (isMarked a i).1 <;> rfl
  simp only [number,Cost.bind,size,alloc]
  rw [iterations _ _ _ _ _ _ body]
  omega

end GMP.Reduction.ArrayCode.Exact
