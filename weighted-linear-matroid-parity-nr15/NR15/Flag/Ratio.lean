import NR15.Flag.BlockSpread

/-! Maintain the earliest surviving correction source by accumulating
the transition ratios. A zero ratio is the explicit reset marker. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ratio
open NR53 NR15.Run NR15.Root DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ} {a : ι → ℕ × Mem F}
    {q : ℕ → F} {i j n : ℕ}


def start (q : ℕ → F) : ℕ → ℕ
  | 0 => 0
  | i+1 => if q i = 0 then i+1 else start q i

def factor (q : ℕ → F) : ℕ → F
  | 0 => 1
  | i+1 => if q i = 0 then 1 else factor q i * q i

theorem le (q : ℕ → F) (i : ℕ) : start q i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [start]; split <;> omega

theorem mono (q : ℕ → F) : Monotone (start q) :=
  monotone_nat_of_le_succ fun i => by
    rw [start]; split
    · exact Nat.le_succ_of_le (le q i)
    exact le_rfl

theorem first (q : ℕ → F) (i : ℕ) : start q (start q i) = start q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases t : q i = 0
    · simp [start,t]
    simp [start,t,ih]

theorem invertible (q : ℕ → F) (i : ℕ) : factor q i ≠ 0 := by
  induction i with
  | zero => exact one_ne_zero
  | succ i ih =>
    by_cases h : q i = 0
    · simp [factor,h]
    simp only [factor,ite_eq_right h]
    exact mul_ne_zero ih h

abbrev Row (F : Type) := Mem (ℕ × F)

def step (q : Mem F) (i : ℕ) (m : Row F) :=
  store m (i+1) (if q i = 0 then (i+1,(1:F)) else ((m i).1,(m i).2 * q i))
def table (q : Mem F) (n : ℕ) := scan (fun _ => (0,(1:F))) (step q) n

theorem read (h : i ≤ n) : table q n i = (start q i,factor q i) := by
  induction n generalizing i with
  | zero => rw [Nat.eq_zero_of_le_zero h]; rfl
  | succ n ih =>
    change step q n (table q n) i = _
    unfold step
    by_cases g : i = n+1
    · subst i; rw [store_same,ih le_rfl,start,factor]
      split <;> rfl
    exact (store_other _ _ g).trans (ih (by omega))

theorem paid_table (t : Budget T) (b : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => table (a i).2 (a i).1) T :=
  payScan Fixed.var.fst
    (show Fixed F (fun _ : ℕ × Mem F => fun _ : ℕ => (0,(1:F))) by circuit)
    (show Fixed F (fun z : ((ℕ × Mem F) × ℕ) × Row F => step z.1.1.2 z.1.2 z.2)
      by circuit) t b

end NR15.Flag.Ratio
