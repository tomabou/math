import GMP.Time.Search.MiniTable

/-!
# Scalar operations on the little graphs

Only the preparation loop ever sees structural digits. Every operation
below uses ordinary arithmetic and a single read of a precomputed row.
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Request := Kit × ℕ × ℕ

def inspect (z : Request) : Run Sheet :=
  Cost.bind (lin (z.1.1.2,z.2)) fun i => Cost.read z.1.2 i none

def both (z : Request) := Cost.bind (inspect z) fun t => ret t.1.1.2.1
def either (z : Request) := Cost.bind (inspect z) fun t => ret t.1.2.1.2.1
def exclude (z : Request) := Cost.bind (inspect z) fun t => ret t.1.2.2.2.1
def times (z : Request) := Cost.bind (inspect z) fun t => ret t.2.1.1.2.1
def reverse (z : Kit × ℕ) := Cost.bind (inspect (z.1,z.2,z.2)) fun t => ret t.2.1.2.1.2.1
def unit (z : Request) := Cost.bind (inspect z) fun t => ret t.2.1.2.2.2.1
def strict (t : Kit) := Cost.bind (inspect (t,0,0)) fun a => ret a.2.2.1.2.1
def step (t : Kit) := Cost.bind (inspect (t,0,0)) fun a => ret a.2.2.2.1.2.1
def diag (t : Kit) := Cost.bind (inspect (t,0,0)) fun a => ret a.2.2.2.2.2.1

def pick (z : Kit × ℕ) : Run (Bool × ℕ × ℕ) :=
  Cost.bind (inspect (z.1,z.2,z.2)) fun t =>
  Cost.bind (Cost.sub t.1.1.2.2 1) fun i =>
  Cost.bind (xy (z.1.1.1,i)) fun p =>
  Cost.bind (Cost.lt 0 t.1.1.2.2) fun f => ret (f,p)

theorem inspect_expr : Expr Bit inspect := by
  unfold inspect
  exact Expr.bind (p:=fun z : Request => lin (z.1.1.2,z.2))
    (q:=fun q : Request × ℕ => Cost.read q.1.1.2 q.2 none)
    (.input (.pair (.snd (.fst (.fst .arg))) (.snd .arg)) lin_expr)
    (.read sheet_scalar (.snd (.fst (.fst .arg))) (.snd .arg) (.lit sheet_scalar none))

theorem both_expr : Expr Bit both := by certify_cost [inspect_expr]
theorem either_expr : Expr Bit either := by certify_cost [inspect_expr]
theorem exclude_expr : Expr Bit exclude := by certify_cost [inspect_expr]
theorem times_expr : Expr Bit times := by certify_cost [inspect_expr]
theorem reverse_expr : Expr Bit reverse := by certify_cost [inspect_expr]
theorem unit_expr : Expr Bit unit := by certify_cost [inspect_expr]
theorem strict_expr : Expr Bit strict := by certify_cost [inspect_expr]
theorem step_expr : Expr Bit step := by certify_cost [inspect_expr]
theorem diag_expr : Expr Bit diag := by certify_cost [inspect_expr]
theorem pick_expr : Expr Bit pick := by certify_cost [inspect_expr,xy_expr]

end GMP.Search.Mini

