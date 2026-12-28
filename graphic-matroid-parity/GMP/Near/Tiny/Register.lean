import GMP.Near.Tiny.Loop

/-!
# The mutable array of owner words

A successful inspection, or one returning no candidate, terminates
the loop. One write installs the final state of the requested owner.
All other lists and the read-only payload are retained.
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Words := Array ℕ
abbrev Register := Shelf × Words
abbrev Start (E : Type) := Incoming E × Words
abbrev Prepared (E : Type) := Start E × ℕ × Filter

variable {E : Type}

def readState (z : Prepared E) := Cost.read z.1.2 (owner z.1.1) 0

def saveState (x : Incoming E) (w : Words) (u : Pair) :=
  let a := Cost.write w (owner x) u.1
  ((a.1,u.2),a.2)

def runPage (b : Bins.Access E) (v : Prepared E) :=
  Cost.bind (readState v) fun s =>
  Cost.bind (loop b ((v.1.1,v.2),s,0)) (saveState v.1.1 v.1.2)

def runOne (k : ℕ) (rev : Bool) (b : Bins.Access E) (v : Start E) :=
  Cost.bind ((pageFormula k rev E).run v.1) fun p => runPage b (v,p)

theorem checkedSaveState (E : Type) :
    Checked Bit (fun v : Words × Page E × Pair =>
      keep v.2.1.1 (saveState v.2.1.1 v.1 v.2.2)) := by
  have retain : Move Bit (fun v : Words × Page E × Pair =>
      ((v.2.1.1,v.2.2.2),v.1)) := by certify_cost
  have pos : View Bit (fun v : Words × Page E × Pair => owner v.2.1.1) := by
    unfold owner
    certify_cost
  have val : View Bit (fun v : Words × Page E × Pair => v.2.2.1) := by certify_cost
  have out : Move Bit (fun v : (Incoming E × ℕ) × Words => (v.1.1,v.2,v.1.2)) := by
    certify_cost
  exact .output (.update .index retain pos val) out

theorem checkedRunPage (b : Bins.Access E) :
    Checked Bit (fun v => keep v.1.1 (runPage b v)) := by
  have read : Expr Bit (readState (E := E)) := by
    unfold readState owner
    certify_cost
  have pre : Move Bit (fun v : Prepared E × ℕ =>
      (v.1.1.2,(v.1.1.1,v.1.2),v.2,(0:ℕ))) := by certify_cost
  exact .bind read (.pipe (.input pre (.frame (checkedLoop b))) (checkedSaveState E))

theorem checkedRunOne (k : ℕ) (rev : Bool) (b : Bins.Access E) :
    Checked Bit (fun v => keep v.1 (runOne k rev b v)) :=
  .bind (.input (.fst .arg) (pageFormula k rev E).check) (checkedRunPage b)

def packed (f : Start E → Run (Words × ℕ))
    (v : Aggregate.Message E Short.Columns × Register) :=
  let z := f ((v.1,v.2.1),v.2.2)
  (((v.2.1,z.1.1),z.1.2),z.2)

theorem checkedPacked {f : Start E → Run (Words × ℕ)}
    (h : Checked Bit (fun v => keep v.1 (f v))) :
    Checked Bit (fun v => keep v.1.1 (packed f v)) := by
  have out : Move Bit (fun z : Incoming E × Words × ℕ => (z.1.1.1,(z.1.2,z.2.1),z.2.2)) := by
    certify_cost
  exact .output (.input .unassoc h) out

def direct (k : ℕ) (rev : Bool) (b : Bins.Access E) : Aggregate.Small E Short.Columns Register :=
  ⟨packed (runOne k rev b),checkedPacked (checkedRunOne k rev b)⟩

end GMP.Near.Tiny
