import GMP.Queries.Supply.Admission
import GMP.Queries.Stack.Delta

/-!
# Computing an entire opening from the live input

The first routine supplies the scale from the current date.
The second enumerates the old scalar thresholds, possibly none.
The final routine is called once per current row.
-/

namespace GMP.Queries.Supply

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item Entry Guide Tuple)
open Keys (Bit)
open Ordered (Table)

abbrev Dimensions (Z : Type) := Z → Run (Z × ℕ × Anchor.Scale)

variable {A Z : Type} {d c u n : ℕ} {z : Z} {f : Item A → Tuple (d+1)} {P : Item A → Prop}
  {g : Guide A d} {E : Bridge.Config} {q : Table} {size : Dimensions Z}
  {gen : Stack.Generate Z} {p : Labeler Z A d}

def context (size : Dimensions Z) (gen : Stack.Generate Z) : Context Z :=
  fun z =>
  Cost.bind (size z) fun v =>
  Cost.bind (frame gen (v.2,v.1)) fun r =>
  let q := frame sort ((r.2.1,r.1),(r.1.1,r.1.2.1),r.2.2)
  ((q.1.1.1,q.1.1.2.1,q.1.1.2.2,q.1.2),q.2)

theorem context_checked (a : Checked Bit size) (h : Checked Bit gen) :
    Checked Bit (context size gen) := by certify_cost [sort_checked]

def amount (h u n : ℕ) := u+2+(n+1)*Ordered.cost h 6

structure Allocated (size : Dimensions Z) (gen : Stack.Generate Z) (z : Z)
    (E : Bridge.Config) (g : Guide A d) (u n : ℕ) : Prop where
  fields : (size z).1 = (z,E.h,g.scale)
  back : (gen z).1.1 = z
  count : (gen z).1.2.1 ≤ n
  cost : (size z).2 + (gen z).2 ≤ u
  past : Past g E.h (gen z).1.2

theorem Allocated.opens (a : Allocated size gen z E g u n) :
    ∃ q, Ready g E.h q ∧ Opens (context size gen) z E g q (amount E.h u n) := by
  obtain ⟨r,tm⟩ := a.past.sort
  refine ⟨_,r,?_⟩
  have b := tm.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right a.count 1))
  have c := a.cost
  constructor
  · simp only [context,Cost.bind,frame,a.fields,a.back,Guide.scale]
  · simp only [context,Cost.bind,frame,a.fields,amount,Guide.scale]
    omega

def run (blank : A) (size : Dimensions Z) (gen : Stack.Generate Z) (p : Labeler Z A d) :=
  prepare blank (context size gen) p

theorem checked (sc : Scalar Bit A) (a : Checked Bit size) (h : Checked Bit gen)
    (s : Checked Bit p) (blank : A) : Checked Bit (run blank size gen p) :=
  prepare_checked sc (context_checked a h) s blank

theorem run_spec (a : Allocated size gen z E g u n) (read : Covers p z f P c)
    (ad : Admissible E g P f) (blank : A) :
    Stack.Provides (run blank size gen p) blank z E P g (fee (amount E.h u n) c) := by
  obtain ⟨_,r,h⟩ := a.opens
  exact provides h read (ad.admission r) blank

end GMP.Queries.Supply
