import FastLDMI.Audit.MatrixLoops.Compact
import FastLDMI.Audit.MatrixLoops.Startup
import FastLDMI.MM.CompressedCount

/-! # Conversion costs inside nested elimination and pivot calls

The recurrence counts the copies of the integral table conversion in
the exact cost of recursive Schur elimination. Its argument is the
height returned by the dimension stack. These expressions occur only
in proofs of lower bounds. The program never evaluates the counts.
-/

namespace FastLDMI.Audit.MatrixLoops
open MM MM.Schur
open Coefficients (fee)

variable {F : Type} [Field F] {m n : ℕ} {s : Seed} {d : Bank}

def loads : ℕ → ℕ
  | 0 => 0
  | h+1 => 4 * loads h + 24

theorem loads_formula (h : ℕ) : loads h + 8 = 8 * 4^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [loads,pow_succ]; omega

theorem work_paid (s : Seed) (F : Type) [Field F] (N m n k : ℕ) :
    fee s.tables < s.work F N m n k := by
  have u := seed_paid s N (fun (_ : Fin m) (_ : Fin k) => (0 : F))
    (fun (_ : Fin k) (_ : Fin n) => (0 : F))
  rw [Seed.run_eq] at u
  exact u

def lookup (d : Bank) (N k : ℕ) :=
  let i := Bank.choose d.steps N k
  i.cost + 3 + fee (d.seeds i.value).tables

theorem time_paid (d : Bank) (F : Type) [Field F] (N m n k : ℕ) :
    lookup d N k < d.time F N m n k := by
  have u := bank_paid d N (fun (_ : Fin m) (_ : Fin k) => (0 : F))
    (fun (_ : Fin k) (_ : Fin n) => (0 : F))
  rw [Bank.run_cost] at u
  exact u

theorem recursive_paid (s : Seed) (F : Type) [Field F] (h : ℕ) :
    loads h * fee s.tables < recCost s F h := by
  induction h with
  | zero => simp [loads,recCost]
  | succ h ih =>
    have u : fee s.tables < squareTime s F (width (h+1)) := work_paid _ _ _ _ _ _
    rw [loads,Nat.add_mul,Nat.mul_assoc,recCost]
    omega

theorem report_paid (s : Seed) (F : Type) [Field F] (m n h : ℕ) :
    (loads h + 2) * fee s.tables < reportTime s F m n h := by
  have u := recursive_paid s F h
  have v := work_paid s F (width h) m m n
  have w := work_paid s F (width h) n n m
  rw [Nat.add_mul,reportTime,solveTime]
  omega

variable [DecidableEq F]

theorem generalized_paid (hs : Good s) (X : Rect F m n) :
    loads (depth m n) * fee s.tables < (generalized s X).cost := by
  have h := recursive_paid s F (depth m n)
  rw [generalized_cost hs,solveTime]
  omega

theorem eliminate_paid (hs : Good s) (X : Rect F m n) :
    (loads (depth m n) + 2) * fee s.tables < (eliminate s X).cost := by
  have h := report_paid s F m n (depth m n)
  rw [eliminate_cost hs]
  omega

theorem principal_paid (hs : Good s) (b : Flags m) (X : Sq F m) :
    (loads (depth m m) + 2) * fee s.tables < (principal s b X).cost := by
  have u := recursive_paid s F (depth m m)
  have v := work_paid s F (width (depth m m)) m m m
  rw [Nat.add_mul,principal_cost hs,pivotTime,solveTime]
  omega

/-- Two bank products use the same choice, each with its own charge.
The square elimination uses the selected size and its own fixed seed. -/
theorem compressed_paid (hs : Good s) (hd : d.Good) (b : Flags m) (X : Sq F m) :
    let k := (mask b).card
    (compact b).cost + (loads (depth k k) + 2) * fee s.tables +
      2 * lookup d (m+1) k < (compressed s d b X).cost := by
  let k := (mask b).card
  have u := report_paid s F k k (depth k k)
  have v := time_paid d F (m+1) k m k
  have w := time_paid d F (m+1) m m k
  rw [compressed_cost hs hd]
  unfold innerWork
  dsimp only [k] at u v w ⊢
  omega

end FastLDMI.Audit.MatrixLoops
