import GMP.Near.Virtual.Meet

/-!
# Scattering the two child links per sampled fork
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Sample

abbrev Rows := Store × Tape × Journal

def child (c : Tape) (u : ℕ) (d : Bool) := if d then (item c u).2 else (item c u).1

def replace (x : Token) (d : Bool) (v : ℕ) : Token :=
  if d then (x.1,v) else (v,x.2)

def populate (s : Store) (a : Tape) (z : Journal) (c : Tape) (v : ℕ) : Tape :=
  let u := parent z v
  if idAt a v = 0 ∨ u = 0 then c else c.setIfInBounds u (replace (item c u) (side s a u v) v)

def readSide (s : Store) (i j : ℕ) :=
  Cost.bind (treeNode s i) fun u =>
  Cost.bind (treeNode s u.right) fun p =>
  Cost.bind (treeNode s j) fun v =>
  Cost.le p.first v.first

def scatterCell (v : ℕ) (x : Rows) (c : Tape) :=
  Cost.bind (Cost.read x.2.1 v (0,0)) fun y =>
  branch (Cost.eq y.2 0) (fun _ => ret c) fun _ =>
  Cost.bind (Cost.mul 2 v) fun e =>
  Cost.bind (Cost.read x.2.2 e (0,0,0)) fun t =>
  branch (Cost.eq t.1 0) (fun _ => ret c) fun _ =>
  Cost.bind (Cost.read x.2.1 t.1 (0,0)) fun w =>
  Cost.bind (readSide x.1 w.2 y.2) fun d =>
  Cost.bind (Cost.read c t.1 (0,0)) fun old =>
  branch (ret d)
    (fun _ => Cost.write c t.1 (old.1,v))
    (fun _ => Cost.write c t.1 (v,old.2))

def scatter (x : Rows) :=
  Cost.bind (size x.2.1) fun n =>
  Cost.bind (alloc n (0,0)) fun c =>
  loop n (fun v => scatterCell v x) c

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprSide : Expr F (fun z : Store × ℕ × ℕ => readSide z.1 z.2.1 z.2.2) := by
  certify_cost

theorem checkedCell : Checked F (fun p : ℕ × Rows × Tape =>
    keep p.2.1 (scatterCell p.1 p.2.1 p.2.2)) := by
  unfold scatterCell
  apply letKeep
  · certify_cost
  apply branchKeep
  · certify_cost
  · exact .value (.comp .fst .snd)
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  apply branchKeep
  · certify_cost
  · exact .value (.comp .fst (.comp .fst (.comp .fst .snd)))
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  have mv : Move F (fun z : ((((((ℕ × Rows × Tape) × Token) × ℕ) × Entry) × Token) × Bool) × Token =>
      z.1.1.1.1.1.1.2) := by certify_cost
  apply branchKeep
  · certify_cost
  · exact .update (.pair .index .index) mv
      (.fst (.snd (.fst (.fst (.fst .arg)))))
      (.pair (.fst (.snd .arg)) (.fst (.fst (.fst (.fst (.fst (.fst (.fst .arg))))))))
  exact .update (.pair .index .index) mv
    (.fst (.snd (.fst (.fst (.fst .arg)))))
    (.pair (.fst (.fst (.fst (.fst (.fst (.fst (.fst .arg))))))) (.snd (.snd .arg)))

theorem checkedScatter : Checked F (fun x => keep x (scatter x)) := by
  have setup := Checked.extend (F := F) (X := Rows × ℕ) (.pair .index .index)
    (.snd .arg) (.lit (.pair .index .index) (0,0))
  have check : Checked F (fun z : ℕ × (Rows × ℕ) × Tape =>
      keep z.2.1 (scatterCell z.1 z.2.1.1 z.2.2)) := by
    have perm : Move F (fun z : ℕ × (Rows × ℕ) × Tape =>
      (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by certify_cost
    have finish : Move F (fun z : ℕ × Rows × Tape => ((z.2.1,z.1),z.2.2)) := by certify_cost
    exact .output (.input perm (.frame checkedCell)) finish
  have work := checkedLoop (n := fun z : Rows × ℕ => z.2)
    (body := fun i z => scatterCell i z.1) (.snd .arg) check
  have done := Checked.output (Checked.pipe setup work) (.split .fst .arg)
  unfold scatter
  apply letKeep
  · certify_cost
  exact done

end Syntax

theorem readSide_eq (s : Store) (a : Tape) (u v : ℕ) :
    readSide s (idAt a u) (idAt a v) = (side s a u v,7) := rfl

theorem cell_spec (s : Store) (a : Tape) (z : Journal) (c : Tape) (v : ℕ) :
    let y := scatterCell v (s,a,z) c
    y.1 = populate s a z c v ∧ y.2 ≤ 25 := by
  have read (t : Tape) (i : ℕ) : Cost.read t i (0,0) = (item t i,1) := rfl
  have atE : Cost.read z (2*v) (0,0,0) = (record z (enter v),1) := rfl
  have ids (i) : (item a i).2 = idAt a i := rfl
  have par : (record z (enter v)).1 = parent z v := rfl
  simp only [scatterCell,populate,Cost.bind,Cost.mul,branch,Cost.eq,read,atE,par,ids,
    readSide_eq,ret,Cost.write]
  by_cases zero : idAt a v = 0 <;> by_cases none : parent z v = 0 <;>
    by_cases right : side s a (parent z v) v = true <;> simp [zero,none,right,replace]

end GMP.Near.Virtual
