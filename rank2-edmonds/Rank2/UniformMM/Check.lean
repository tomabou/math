import Rank2.UniformMM.Table
import Mathlib.Algebra.BigOperators.Fin

/-! A decidable integer test for a tensor coefficient table. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open MM

variable {i j k r : ℕ}

def every (p : Cell i k → Bool) : Bool :=
  (List.finRange i).all fun x => (List.finRange k).all fun y => p (x,y)

theorem every_iff (p : Cell i k → Bool) : every p ↔ ∀ z, p z := by
  simp [every, Cell]

theorem sum_ofFn (f : Fin r → ℤ) : (List.ofFn f).sum = ∑ i, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

def Identity (T : Rules i j k r) : Prop :=
  ∀ (x : Cell i k) (y : Cell k j) (z : Cell i j),
    ∑ l, read T.a l x * read T.b l y * read T.c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

def check (T : Rules i j k r) : Bool :=
  every fun (x : Cell i k) => every fun (y : Cell k j) => every fun (z : Cell i j) =>
    decide ((List.ofFn fun l => read T.a l x * read T.b l y * read T.c l z).sum =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0)

theorem check_iff (T : Rules i j k r) : check T ↔ Identity T := by
  simp only [check, every_iff, decide_eq_true_eq, sum_ofFn, Identity]

theorem check_freeze (F : Formula i j k r) : check (freeze F) := by
  rw [check_iff]
  simpa only [Identity, freeze, read_table] using F.identity

def formula (T : Rules i j k r) (h : check T) : Formula i j k r :=
  ⟨read T.a, read T.b, read T.c, (check_iff T).mp h⟩

theorem table_read (v : Tensor r i k) : table (read v) = v := by
  ext l hl u hu z hz
  simp [table, read]

theorem freeze_formula (T : Rules i j k r) (h : check T) : freeze (formula T h) = T := by
  simp only [freeze, formula, table_read]

end Rank2.UniformMM
