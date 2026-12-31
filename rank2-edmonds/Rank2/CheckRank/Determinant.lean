import Rank2.CheckRank.Expansion

/-! Generate a list of signed products for an arbitrary selected minor of
the input pencil. This is used only while synthesizing the finite tree.
No division or polynomial evaluation on a field grid is needed. -/
set_option autoImplicit false
namespace Rank2.Synth.CheckRank
open MvPolynomial

variable {n p m r : ℕ} {K : Type} [Field K]

def entry (a : Data n p m Tm) (k : Fin m) (i : Fin n) (j : Fin p) : Tm :=
  .add (.mul (a.2.1 k i 0) (a.2.2 k 0 j)) (.mul (a.2.1 k i 1) (a.2.2 k 1 j))

def symbolic (a : Data n p m Tm) (s : Support m) (i : Fin n) (j : Fin p) :
    Expansion m :=
  constant (a.1 i j) ++ sumFin m fun k =>
    if s k then times (variableX k) (constant (entry a k i j)) else []

def sign : ℕ → Tm
  | 0 => .one
  | t + 1 => .neg (sign t)

/-- First-row Laplace expansion with the inherited column ordering. -/
def det : (r : ℕ) → (Fin r → Fin r → Expansion m) → Expansion m
  | 0, _ => constant .one
  | r + 1, a =>
    sumFin (r + 1) fun j =>
      times (times (constant (sign j.val)) (a 0 j))
        (det r fun h k => a h.succ (j.succAbove k))

def minor (n p m r : ℕ) (s : Support m)
    (i : Fin r → Fin n) (j : Fin r → Fin p) : Expansion m :=
  det r fun h k => symbolic (table n p m Tm.var) s (i h) (j k)

theorem eval_entry (x : ℕ → K) (k : Fin m) (i : Fin n) (j : Fin p) :
    (entry (table n p m Tm.var) k i j).eval x = Pencil.entry (table n p m x) k i j := by
  rw [Pencil.entry, Fin.sum_univ_two]
  rfl

theorem interpret_symbolic (x : ℕ → K) (s : Support m) (i : Fin n) (j : Fin p) :
    interpret x (symbolic (table n p m Tm.var) s i j) =
      Pencil.symbolic (table n p m x) s i j := by
  simp only [symbolic, interpret_add, interpret_constant, interpret_sum,
    Pencil.symbolic, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  cases h : s k <;>
    simp [interpret_times, interpret_variable, interpret_constant, eval_entry, interpret]

theorem eval_sign (x : ℕ → K) (t : ℕ) : (sign t).eval x = (-1) ^ t := by
  induction t with
  | zero => simp [sign, Tm.eval]
  | succ _ ih => simp [sign, Tm.eval, ih, pow_succ]

theorem interpret_det (x : ℕ → K) (r : ℕ) (a : Fin r → Fin r → Expansion m) :
    interpret x (det r a) =
      (Matrix.of fun i j => interpret x (a i j)).det := by
  induction r with
  | zero => simp [det, interpret_constant, Tm.eval]
  | succ r ih =>
    rw [det, interpret_sum, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [interpret_times, interpret_times, interpret_constant, eval_sign,
      map_pow, map_neg, map_one, ih]
    rfl

theorem interpret_minor (x : ℕ → K) (s : Support m)
    (i : Fin r → Fin n) (j : Fin r → Fin p) :
    interpret x (minor n p m r s i j) =
      ((Pencil.symbolic (table n p m x) s).submatrix i j).det := by
  simp only [minor, interpret_det, interpret_symbolic]
  rfl

end Rank2.Synth.CheckRank
