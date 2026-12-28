import GMP.Near.Aggregate.Ordinary

/-!
# Combining ordinary lookups with direct small lists

The mutable small lists occupy their own part of the state.
The external payload, including activity and global names, is
passed to a small lookup by reference and retained by that lookup.
-/

namespace GMP.Near.Aggregate

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit GMP.Near.Bins

abbrev Ask (Q : Type) := Choice × Q
abbrev Joint (E T : Type) := Active E × T
abbrev Message (E Q : Type) := (Ask Q × E) × Entry
abbrev Task (E Q T : Type) := (Ask Q × Entry) × Joint E T

structure Small (E Q T : Type) where
  call : Message E Q × T → Run (T × ℕ)
  checked : Checked Bit (fun z => keep z.1.1 (call z))

variable {E Q T : Type}

def normal (a : Access E) (z : Task E Q T) : Run (Joint E T × ℕ) :=
  let y := single a ((z.1.1.1,z.1.2),z.2.1)
  (((y.1.1,z.2.2),y.1.2),y.2)

def direct (t : Small E Q T) (z : Task E Q T) : Run (Joint E T × ℕ) :=
  let y := t.call (((z.1.1,payload z.2.1),z.1.2),z.2.2)
  (((z.2.1,y.1.1),y.1.2),y.2)

def inspect (z : Task E Q T) := Cost.read z.2.1.1.2.1 z.1.2.1 false

def dispatch (a : Access E) (t : Small E Q T) (z : Task E Q T) :=
  Cost.branch (inspect z) (fun _ => direct t z) (fun _ => normal a z)

theorem checkedNormal (a : Access E) :
    Checked Bit (fun z : Task E Q T => keep z.1.1 (normal a z)) := by
  have mv : Move Bit (fun z : Task E Q T =>
      ((z.1.1.2,z.2.2),(z.1.1.1,z.1.2),z.2.1)) := by certify_cost
  have out : Move Bit (fun v : (Q × T) × Choice × Active E × ℕ =>
      ((v.2.1,v.1.1),(v.2.2.1,v.1.2),v.2.2.2)) := by certify_cost
  exact .output (.input mv (.frame (checkedSingle a))) out

def change {F : Type} (v : Active E) (f : F) : Active F :=
  (v.1,((v.2.1.1.1,((v.2.1.1.2.1.1,f),v.2.1.1.2.2)),v.2.1.2),v.2.2)

theorem checkedDirect (t : Small E Q T) :
    Checked Bit (fun z => keep z.1.1 (direct t z)) := by
  have mv : Move Bit (fun z : Task E Q T =>
      (change z.2.1 (0 : ℕ),((z.1.1,payload z.2.1),z.1.2),z.2.2)) := by
    unfold change payload
    certify_cost
  have out : Move Bit (fun v : Active ℕ × (Ask Q × E) × T × ℕ =>
      (v.2.1.1,(change v.1 v.2.1.2,v.2.2.1),v.2.2.2)) := by
    unfold change
    certify_cost
  exact .output (.input mv (.frame t.checked)) out

theorem checkedDispatch (a : Access E) (t : Small E Q T) :
    Checked Bit (fun z => keep z.1.1 (dispatch a t z)) := by
  have test : Expr Bit (inspect (E := E) (Q := Q) (T := T)) := by
    unfold inspect
    certify_cost
  exact branchKeep test (checkedDirect t) (checkedNormal a)

def hybrid (a : Access E) (t : Small E Q T) : Handler (Ask Q) (Joint E T) :=
  ⟨dispatch a t,checkedDispatch a t⟩

end GMP.Near.Aggregate
