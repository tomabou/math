import GMP.Panels.Filed

/-!
# Advancing the numerical rectangles after all erasures

The runtime argument contains the lower depth, two high-exit
indicators and the realized upper and lower identifiers. The two
columns and the two rows always use their actual contacts here.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n h d : ℕ} (q : Directory S)

abbrev Updates (S : Type) := (Buffer × Book) × S

def flag (b : Book) (x : ℕ) : Bool := decide (3 ≤ (b.info x).kind) && !b.row x

def high (z : Book × ℕ) : Run Bool :=
  Cost.bind (Cost.read z.1.1.1 z.2 Meta.blank) fun m =>
  Cost.bind (Cost.mod z.2 2) fun bit =>
  Cost.bind (Cost.eq bit 0) fun first =>
  Cost.bind (Cost.conj m.entranceHigh first) fun low =>
  Cost.bind (Cost.neg low) fun upper =>
  Cost.bind (Cost.le 3 m.kind) fun shell =>
  Cost.conj shell upper

def descriptor (b : Book) (p : Positions (Fin n)) (d : ℕ) : Dispatch.Advance :=
  let top := both Fin.val (p (d+1))
  let row := both Fin.val (p d)
  (d,(flag b top.1,flag b top.2),top,row)

def describe (z : (Buffer × Book) × ℕ) : Run Dispatch.Advance :=
  Cost.bind (Cost.add z.2 1) fun j =>
  Cost.bind (Cost.read z.1.1 j (0,0)) fun top =>
  Cost.bind (Cost.read z.1.1 z.2 (0,0)) fun row =>
  Cost.bind (high (z.1.2,top.1)) fun l =>
  Cost.bind (high (z.1.2,top.2)) fun r =>
  ret (z.2,(l,r),top,row)

def shift (z : ℕ × Updates S) : Run (Updates S) :=
  Cost.bind (describe (z.2.1,z.1)) fun key =>
  frame q.advance.run (z.2.1,z.2.2,key)

def advance (z : ℕ × Updates S) : Run (Updates S) := bounded (shift q) z

theorem high_expr : Expr Bit high := by certify_cost
theorem describe_expr : Expr Bit describe := by certify_cost [high_expr]
theorem shift_checked : Checked Bit (shift q) := by
  certify_cost [describe_expr,Checked.frame (W := Buffer × Book) q.advance.checked]
theorem advance_checked : Checked Bit (advance q) := bounded_checked (shift_checked q)

variable {q} {b : Book} {p : Positions (Fin n)} {a : Buffer}

theorem high_eq (b : Book) (x : ℕ) : high (b,x) = (flag b x,13) := rfl

theorem describe_eq (b : Book) (stored : Holds a p h) (lt : d < h) :
    describe ((a,b),d) = (descriptor b p d,34) := by
  simp only [describe,Cost.bind,Cost.add,Cost.read,stored _ lt,stored _ lt.le,Option.getD_some,
    high_eq]
  rfl

theorem shift_eq (q : Directory S) (b : Book) (stored : Holds a p h) (lt : d < h) (s : S) :
    let u := q.advance.run (s,descriptor b p d)
    shift q (d,(a,b),s) = (((a,b),u.1),u.2+35) := by
  simp only [shift,Cost.bind,describe_eq b stored lt,frame,Prod.mk.injEq,true_and]
  omega

/-- The local interface for numerical changes. The current front
has already lost every unavailable row. It stays fixed across
these calls, while the rectangles change one at a time. -/
structure Moves (C C' : Catalog q n) (v : Front (Fin n)) (b : Book)
    (p : Positions (Fin n)) (h cap : ℕ) where
  valid : ℕ → S → Prop
  credit : ℕ → S → ℕ
  fee : ℕ → ℕ
  beginAt : ∀ s, C.valid v s → valid 0 s ∧ credit 0 s ≤ C.credit v s
  endAt : ∀ s, valid h s → C'.valid v s ∧ C'.credit v s ≤ credit h s
  step : ∀ d < h, ∀ s, valid d s →
    let z := q.advance.run (s,descriptor b p d)
    valid (d+1) z.1 ∧ z.2 + credit (d+1) z.1 ≤ credit d s + fee d
  amount : ∑ i ∈ Finset.range h, fee i ≤ cap

end GMP.Panels.Commit
