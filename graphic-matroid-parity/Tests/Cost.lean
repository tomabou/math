import GMP.Structures.Auto
import GMP.Time.Copy
import Mathlib.Algebra.Field.ZMod

/-!
The negative tests make sure the compiler does not derive free copies,
a free arithmetic calculation or an uncharged implicit loop.
-/

namespace GMP.Tests.Cost
open GMP.Cost

abbrev B := ZMod 2

example : View B (fun x : (Array ℕ × ℕ) × Array B => (x.1.1,x.1.2,x.2,x.2)) := by
  certify_cost
example : Move B (fun x : (Array ℕ × ℕ) × Array B => (x.2,x.1,x.1.2)) := by
  certify_cost
example : Move B (fun x : (Array ℕ × ℕ) × Array B => (x.1.1,x.2)) := by
  certify_cost
example : Checked B (fun x : ℕ × Array ℕ =>
    bind (read x.2 x.1 0) fun y => bind (add y 1) fun z => edit x x.1 z) := by
  certify_cost
example : Checked B (fun x : ℕ × Array ℕ =>
    loop x.1 (fun i s => bind (read s.2 i 0) fun y =>
      bind (add y i) fun z => edit s i z) x) := by
  certify_cost
example : Expr B (fun x : B × Array B =>
    bind (read x.2 0 0) fun y => branch (isZero y) (fun _ => ret y)
      (fun _ => fadd y x.1)) := by
  certify_cost
example {A : Type} (s : Scalar B A) (d : A) : Checked B (copy d) := by
  certify_cost
example {A : Type} (s : Scalar B A) (d : A) : Checked B (copy d) := by
  certify_cost [copyCell_checked s d]
example : True := by
  fail_if_success
    have bad : Move B (fun x : Array B => (x,x)) := by certify_cost
  fail_if_success
    have bad : Checked B (fun i : ℕ => ret (i+1)) := by certify_cost
  fail_if_success
    have bad : Checked B (fun a : Array ℕ => (a.sum,1)) := by certify_cost
  trivial

end GMP.Tests.Cost
