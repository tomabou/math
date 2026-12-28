import GMP.Queries.Bounds.Regimes
import GMP.Queries.Channels.Column
import GMP.Near.Fixed.Bound

/-!
# Direct evaluation of a comparison formula

A query for the actual value on one row need not depend on the
index for discovering a row. Each comparison and each binary
addition is issued separately. Arity is fixed by the program.
-/

namespace GMP.Queries.Ranks

open GMP.Cost GMP.Structures
open Levels Channels
open Anchor (Item Tuple tokens Within)
open Keys (Bit)

variable {R E V : Type} {d b c t L h : ℕ} {v : Kind}

def sum (x y : Run Bit) :=
  Cost.bind x fun p => Cost.bind y fun q => Cost.fadd p q

theorem sum_expr {X : Type} {p q : X → Run Bit}
    (a : Expr Bit p) (b : Expr Bit q) :
    Expr Bit (fun x => sum (p x) (q x)) := by
  unfold sum
  certify_cost

def single : (d : ℕ) → Tuple d × ℕ → Run Bit
  | 0, z => branch (Cost.lt z.1 z.2) (fun _ => ret 1) (fun _ => ret 0)
  | d+1, z => sum (single d (z.1.1,z.2)) (single d (z.1.2,z.2))

def product (d : ℕ) : (b : ℕ) → Tuple d × Tuple b → Run Bit
  | 0, z => single d z
  | b+1, z => sum (product d b (z.1,z.2.1)) (product d b (z.1,z.2.2))

def detect (d b : ℕ) (z : Tuple d × Tuple b) :=
  Cost.bind (product d b z) fun a => Cost.bind (Cost.isZero a) Cost.neg

theorem single_expr (d : ℕ) : Expr Bit (single d) := by
  induction d with
  | zero =>
    change Expr Bit (fun z : ℕ × ℕ =>
      branch (Cost.lt z.1 z.2) (fun _ => ret (1 : Bit)) (fun _ => ret 0))
    certify_cost
  | succ d ih =>
    change Expr Bit (fun z : Tuple (d+1) × ℕ =>
      sum (single d (z.1.1,z.2)) (single d (z.1.2,z.2)))
    exact sum_expr (.input (.pair (.fst (.fst .arg)) (.snd .arg)) ih)
      (.input (.pair (.snd (.fst .arg)) (.snd .arg)) ih)

theorem product_expr (d b : ℕ) : Expr Bit (product d b) := by
  induction b with
  | zero => exact single_expr d
  | succ b ih =>
    change Expr Bit (fun z : Tuple d × Tuple (b+1) =>
      sum (product d b (z.1,z.2.1)) (product d b (z.1,z.2.2)))
    exact sum_expr (.input (.pair (.fst .arg) (.fst (.snd .arg))) ih)
      (.input (.pair (.fst .arg) (.snd (.snd .arg))) ih)

theorem detect_expr (d b : ℕ) : Expr Bit (detect d b) := by
  unfold detect
  certify_cost [product_expr d b]

theorem single_value (d : ℕ) (x : Tuple d) (k : ℕ) :
    (single d (x,k)).1 = Tour.test false id (tokens d x) k := by
  induction d with
  | zero =>
    change ℕ at x
    change (branch (Cost.lt x k) (fun _ => ret (1 : Bit)) (fun _ => ret 0)).1 =
      Tour.test false id [x] k
    by_cases lt : x < k <;> simp [branch,Cost.lt,ret,Tour.test,Tour.cmp,lt]
  | succ d ih =>
    simp only [single,sum,Cost.bind,Cost.fadd,ih]
    simp [Tour.test,tokens,Keys.leaves]

theorem product_value (d b : ℕ) (x : Tuple d) (y : Tuple b) :
    (product d b (x,y)).1 = contacts (tokens d x) (tokens b y) := by
  induction b with
  | zero =>
    change ℕ at y
    change (single d (x,y)).1 = contacts (tokens d x) [y]
    simp [single_value,contacts,Tour.query]
  | succ b ih =>
    simp only [product,sum,Cost.bind,Cost.fadd,ih]
    simp [contacts,Tour.query,tokens,Keys.leaves]

theorem detect_value (d b : ℕ) (x : Tuple d) (y : Tuple b) :
    (detect d b (x,y)).1 = true ↔ contacts (tokens d x) (tokens b y) ≠ 0 := by
  simp [detect,Cost.bind,Cost.isZero,Cost.neg,product_value]

end GMP.Queries.Ranks
