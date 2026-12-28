import GMP.Cluster.Restrict
import GMP.Cluster.CheckRead

/-!
# Indexing finite boundary patterns

There is one binary digit for each candidate boundary vertex. The
length is a fixed parameter of the scalar expression, at most eleven
in the application. Indexing and evaluating a pattern are unrolled
into arithmetic and individual Boolean operations.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Reduction.ArrayCode

def prepend (a : Bool) (v : ℕ) : Run ℕ :=
  Cost.bind (Cost.mul 2 v) fun u =>
  branch (ret a) (fun _ => Cost.add u 1) (fun _ => ret u)

def low (v : ℕ) : Run Bool :=
  Cost.bind (Cost.mod v 2) fun a => Cost.eq a 1

def scalar (a b : ℕ) : Run Bool :=
  Cost.bind (low a) fun x =>
  Cost.bind (low b) fun y => conj x y

def dot : ℕ → ℕ → ℕ → Run Bool
  | 0, _, _ => ret false
  | k+1, a, b =>
    Cost.bind (scalar a b) fun p =>
    Cost.bind (Cost.div a 2) fun u =>
    Cost.bind (Cost.div b 2) fun v =>
    Cost.bind (dot k u v) fun tail =>
    Cluster.xor p tail

def index (r : Mask) : (k : ℕ) → Names k → Run ℕ
  | 0, _ => ret 0
  | k+1, t =>
    Cost.bind (r t.1) fun b =>
    Cost.bind (index r k t.2) fun z =>
    prepend b z

def active (x : ℕ) : Run Bool := Cost.lt 0 x

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {r : E → Mask}

theorem exprPrepend : Expr F (fun z : Bool × ℕ => prepend z.1 z.2) := by certify_cost
theorem exprLow : Expr F low := by certify_cost
theorem exprScalar : Expr F (fun z : ℕ × ℕ => scalar z.1 z.2) := by certify_cost
theorem exprActive : Expr F active := by certify_cost

theorem exprDot (k : ℕ) : Expr F (fun z : ℕ × ℕ => dot k z.1 z.2) := by
  induction k with
  | zero => exact .value .bit (.lit .bit false)
  | succ k ih =>
    unfold dot
    apply letExpr
    · exact exprScalar
    apply letExpr
    · certify_cost
    apply letExpr
    · certify_cost
    apply letExpr
    · exact .input (.pair (.snd (.fst .arg)) (.snd .arg)) ih
    certify_cost

theorem exprIndex (rds : Reads F r) (k : ℕ) :
    Expr F (fun z : E × Names k => index (r z.1) k z.2) := by
  induction k with
  | zero => exact .value .index (.lit .index 0)
  | succ k ih =>
    unfold index
    apply letExpr
    · exact .input (.pair (.fst .arg) (.fst (.snd .arg))) rds
    apply letExpr
    · exact .input (.pair (.fst (.fst .arg)) (.snd (.snd (.fst .arg)))) ih
    exact .input (.pair (.snd (.fst .arg)) (.snd .arg)) exprPrepend

theorem exprActiveIndex (k : ℕ) : Expr F (index active k) := by
  have a : Reads F (fun _ : Unit => active) := Expr.input (.snd .arg) exprActive
  exact Expr.input (p := fun v : Names k => ((),v)) (q := fun z : Unit × Names k => index active k z.2)
    (.pair (.lit .unit ()) .arg) (exprIndex a k)

end Syntax

theorem prepend_spec (a : Bool) (v : ℕ) :
    (prepend a v).1 / 2 = v ∧ (low (prepend a v).1).1 = a ∧
      (prepend a v).1 ≤ 2*v+1 ∧ (prepend a v).2 ≤ 4 := by
  cases a <;> simp [prepend,low,Cost.bind,Cost.mul,Cost.mod,Cost.eq,Cost.add,ret,branch]
  omega

theorem dot_le (k a b : ℕ) : (dot k a b).2 ≤ 17*k := by
  induction k generalizing a b with
  | zero => exact le_rfl
  | succ k ih =>
    have tail := ih (a/2) (b/2)
    have price := (Cluster.xor_spec (scalar a b).1 (dot k (a/2) (b/2)).1).2
    change 9+(1+(1+((dot k (a/2) (b/2)).2 +
      (Cluster.xor (scalar a b).1 (dot k (a/2) (b/2)).1).2+1)+1)+1)+1 ≤ _
    omega

theorem scalar_prepend (a b : Bool) (u v : ℕ) :
    value (scalar (prepend a u).1 (prepend b v).1) = flag (a = true) * flag (b = true) := by
  rw [scalar]
  simp only [Cost.bind,conj,value,(prepend_spec _ _).2.1]
  cases a <;> cases b <;> simp [flag]

theorem dot_prepend (a b : Bool) (u v k : ℕ) :
    value (dot (k+1) (prepend a u).1 (prepend b v).1) =
      flag (a = true) * flag (b = true) + value (dot k u v) := by
  rw [dot]
  simp only [Cost.bind,Cost.div,(prepend_spec _ _).1]
  exact (xor_value _ _).trans (congrArg (· + _) (scalar_prepend a b u v))

theorem index_lt (r : Mask) (k : ℕ) (t : Names k) : (index r k t).1 < 2^k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have := ih t.2
    have := (prepend_spec (r t.1).1 (index r k t.2).1).2.2.1
    simp only [index,Cost.bind,pow_succ]
    omega

theorem index_le {r : Mask} {c k : ℕ} {t : Names k}
    (cost : ∀ x ∈ Tuple.names k t, (r x).2 ≤ c) :
    (index r k t).2 ≤ k*(6+c) := by
  induction k with
  | zero => simp [index,ret]
  | succ k ih =>
    rw [Tuple.names,Finset.forall_mem_insert] at cost
    have := ih cost.2
    have := (prepend_spec (r t.1).1 (index r k t.2).1).2.2.2
    simp only [index,Cost.bind,Nat.succ_mul]
    omega

end GMP.Search.Geometry
