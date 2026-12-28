import GMP.Queries.Ranks.Console

/-!
# Evaluating one live row

Opening an older index and checking the answer are distinct tasks.
Even at the coarsest dates in the last regime the second uses the
two current tours.
-/

namespace GMP.Queries.Ranks

open GMP.Cost GMP.Structures
open Levels Channels
open Anchor (Item Tuple tokens Within)
open Keys (Bit)

variable {R E V : Type} {d b c t L h : ℕ} {v : Kind}
open GMP.Panels.Dispatch (Request)
open GMP.Structures.Generation (WithState)
variable {a h' k : ℕ}

def tree : ℕ → ℕ → ℕ
  | 0, n => n
  | d+1, n => 2*tree d n+3

theorem single_cost (d : ℕ) (x : Tuple d) (k : ℕ) :
    (single d (x,k)).2 = tree d 2 := by
  induction d with
  | zero =>
    change ℕ at x
    change (branch (Cost.lt x k) (fun _ => ret (1 : Bit)) (fun _ => ret 0)).2 = 2
    by_cases lt : x < k <;> simp [branch,Cost.lt,ret,lt]
  | succ d ih =>
    simp only [single,sum,Cost.bind,Cost.fadd,ih,tree]; omega

theorem product_cost (d b : ℕ) (x : Tuple d) (y : Tuple b) :
    (product d b (x,y)).2 = tree b (tree d 2) := by
  induction b with
  | zero => exact single_cost d x y
  | succ b ih =>
    simp only [product,sum,Cost.bind,Cost.fadd,ih,tree]; omega

def basic (d b : ℕ) := tree b (tree (d+1) 2)+4

theorem detect_cost (d b : ℕ) (x : Tuple (d+1)) (y : Tuple b) :
    (detect (d+1) b (x,y)).2 = basic d b := by
  simp only [detect,Cost.bind,Cost.neg,Cost.isZero,product_cost,basic]

namespace Port
variable (p : Port R E d b)

def direct (s : Env E × Item R) :=
  Cost.bind (p.label .pair s) fun u =>
  Cost.bind (frame p.key (u.2,u.1,u.1.2.2.1.2)) fun w =>
  Cost.bind (detect (d+1) b (w.1,w.2.2.2)) fun x => ret (w.2.1,x)

theorem direct_checked : Checked Bit p.direct := by
  unfold direct
  certify_cost [p.label_checked .pair,p.key_checked,detect_expr (d+1) b]

def reader : Net.Reader (Env E) (Item R) :=
  fun s => branch (Cost.eq s.1.1 s.2.1) (fun _ => p.direct s) (fun _ => ret (s.1,false))

theorem reader_checked : Checked Bit p.reader := by
  unfold reader
  certify_cost [p.direct_checked]

def fee (h : ℕ) := 2*p.rate h+basic d b+6

theorem fee_poly : Poly p.fee :=
  (((Poly.const 2).mul p.poly).add (Poly.const _)).add (Poly.const 6)

end Port
end GMP.Queries.Ranks
