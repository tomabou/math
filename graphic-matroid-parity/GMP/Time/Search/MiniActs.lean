import GMP.Time.Search.MiniScan

/-!
# Boolean operations, generators and transpose
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Data := ℕ × ℕ × ℕ
abbrev Test := Data × ℕ

def lin (z : ℕ × ℕ × ℕ) :=
  Cost.bind (Cost.mul z.1 z.2.1) fun p => Cost.add p z.2.2

def xy (z : ℕ × ℕ) :=
  Cost.bind (Cost.div z.2 z.1) fun i =>
  Cost.bind (Cost.mod z.2 z.1) fun j => ret (i,j)

def point (z : Test) :=
  Cost.bind (xy (z.1.1,z.2)) fun q =>
  Cost.bind (Cost.eq q.1 z.1.2.1) fun b =>
  Cost.bind (Cost.eq q.2 z.1.2.2) fun c => Cost.conj b c

def earlier (z : Test) :=
  Cost.bind (xy (z.1.1,z.2)) fun q => Cost.lt q.1 q.2

def next (z : Test) :=
  Cost.bind (xy (z.1.1,z.2)) fun q =>
  Cost.bind (Cost.add q.1 1) fun i => Cost.eq i q.2

def equal (z : Test) :=
  Cost.bind (xy (z.1.1,z.2)) fun q => Cost.eq q.1 q.2

def transpose (z : Test) :=
  Cost.bind (xy (z.1.1,z.2)) fun q =>
  Cost.bind (lin (z.1.1,q.2,q.1)) fun i =>
  bit (z.1.2.1,i)

def meet (z : Test) :=
  Cost.bind (bit (z.1.2.1,z.2)) fun a =>
  Cost.bind (bit (z.1.2.2,z.2)) fun b => Cost.conj a b

def join (z : Test) :=
  Cost.bind (bit (z.1.2.1,z.2)) fun a =>
  Cost.bind (bit (z.1.2.2,z.2)) fun b => Cost.disj a b

def minus (z : Test) :=
  Cost.bind (bit (z.1.2.1,z.2)) fun a =>
  Cost.bind (bit (z.1.2.2,z.2)) fun b =>
  Cost.bind (Cost.neg b) fun c => Cost.conj a c

theorem lin_expr : Expr Bit lin := by certify_cost
theorem xy_expr : Expr Bit xy := by certify_cost
theorem point_expr : Expr Bit point := by certify_cost [xy_expr]
theorem earlier_expr : Expr Bit earlier := by certify_cost [xy_expr]
theorem next_expr : Expr Bit next := by certify_cost [xy_expr]
theorem equal_expr : Expr Bit equal := by certify_cost [xy_expr]

theorem transpose_checked : Checked Bit transpose := by certify_cost [xy_expr,lin_expr,bit_checked]
theorem meet_checked : Checked Bit meet := by certify_cost [bit_checked]
theorem join_checked : Checked Bit join := by certify_cost [bit_checked]
theorem minus_checked : Checked Bit minus := by certify_cost [bit_checked]

theorem lin_eq (k i j : ℕ) : lin (k,i,j) = (cell k i j,3) := rfl

theorem xy_eq (k t : ℕ) : xy (k,t) = ((t/k,t%k),4) := rfl

end GMP.Search.Mini

