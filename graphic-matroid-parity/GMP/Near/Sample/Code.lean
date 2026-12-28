import GMP.Near.Sample.Consecutive

/-!
# Allocating a virtual root per owner and two slots per sample

Inactive slots have physical id zero. The predecessor of sample zero
is read with saturated subtraction. A final missing successor is read
as the zero token and cannot pass the strict rank comparison.
-/

namespace GMP.Near.Sample

open GMP.Cluster GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

def leaves (R j : ℕ) := R+2*j+1

def forks (R j : ℕ) := R+2*j+2

def slots (R L G : ℕ) := R+2*count L G

abbrev Input := (ℕ × ℕ) × Store × Tape

def leafCode (s : Store) (t : Tape) (G j : ℕ) : Token :=
  let a := sample t G j
  let i := (leafNode s a.2).1
  if (j = 0 ∨ sample t G (j-1) ≠ a) ∧ i ≠ (root s).1 then (a.1,i) else (0,0)

def gapCode (s : Store) (t : Tape) (G j : ℕ) : Token :=
  let a := sample t G j
  let b := sample t G (j+1)
  let i := pivot s a.2 b.2
  if a.1 = b.1 ∧ a.2 < b.2 ∧ i ≠ (root s).1 then (a.1,i) else (0,0)

def token (t : Tape) (G j : ℕ) :=
  Cost.bind (Cost.mul j G) fun i =>
  Cost.read t i (0,0)

def distinct (j : ℕ) (p a : Token) :=
  Cost.bind (Cost.eq p.1 a.1) fun r =>
  Cost.bind (Cost.eq p.2 a.2) fun e =>
  Cost.bind (conj r e) fun same =>
  Cost.bind (neg same) fun ne =>
  Cost.bind (Cost.eq j 0) fun first =>
  disj first ne

def save (s : Store) (r i : ℕ) : Run Token :=
  Cost.bind (root s) fun top =>
  branch (Cost.eq i top) (fun _ => ret (0,0)) (fun _ => ret (r,i))

def enterLeaf (s : Store) (t : Tape) (G j : ℕ) (a : Token) :=
  Cost.bind (Cost.sub j 1) fun k =>
  Cost.bind (token t G k) fun p =>
  branch (distinct j p a) (fun _ =>
    Cost.bind (leafNode s a.2) fun i => save s a.1 i) (fun _ => ret (0,0))

def enterFork (s : Store) (t : Tape) (G j : ℕ) (a : Token) :=
  Cost.bind (Cost.add j 1) fun k =>
  Cost.bind (token t G k) fun b =>
  branch (Cost.eq a.1 b.1) (fun _ =>
    branch (Cost.lt a.2 b.2) (fun _ =>
      Cost.bind (leafNode s a.2) fun u =>
      Cost.bind (leafNode s b.2) fun v =>
      Cost.bind (lca s u v) fun i =>
      save s a.1 i) (fun _ => ret (0,0))) (fun _ => ret (0,0))

def entry (z : Input) (u : ℕ) : Run Token :=
  branch (Cost.eq u 0) (fun _ => ret (0,0)) fun _ =>
  branch (Cost.le u z.1.1) (fun _ =>
    Cost.bind (Cost.sub u 1) fun owner =>
    Cost.bind (root z.2.1) fun top => ret (owner,top)) fun _ =>
  Cost.bind (Cost.sub u z.1.1) fun step =>
  Cost.bind (Cost.sub step 1) fun index =>
  Cost.bind (Cost.div index 2) fun j =>
  Cost.bind (Cost.mod index 2) fun bit =>
  Cost.bind (token z.2.2 z.1.2 j) fun a =>
  branch (Cost.eq bit 0)
    (fun _ => enterLeaf z.2.1 z.2.2 z.1.2 j a)
    (fun _ => enterFork z.2.1 z.2.2 z.1.2 j a)

def capacity (z : Input) :=
  Cost.bind (size z.2.2) fun n =>
  Cost.bind (Cost.add n z.1.2) fun top =>
  Cost.bind (Cost.sub top 1) fun upper =>
  Cost.bind (Cost.div upper z.1.2) fun times =>
  Cost.bind (Cost.mul 2 times) fun extra =>
  Cost.bind (Cost.add z.1.1 extra) fun total =>
  Cost.add total 1

def allocate (z : Input) :=
  Cost.bind (capacity z) fun n => fill (0,0) n (entry z)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprEnterLeaf : Expr F (fun z : (Store × Tape) × ℕ × ℕ × Token =>
    enterLeaf z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2) := by certify_cost

theorem exprEnterFork : Expr F (fun z : (Store × Tape) × ℕ × ℕ × Token =>
    enterFork z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold enterFork
  apply letExpr
  · certify_cost
  apply letExpr
  · certify_cost
  apply Expr.branch
  · certify_cost
  · apply Expr.branch
    · certify_cost
    · apply letExpr
      · certify_cost
      apply letExpr
      · certify_cost
      apply letExpr
      · have mv : View F (fun z : (((((Store × Tape) × ℕ × ℕ × Token) × ℕ) × Token) × ℕ) × ℕ =>
            (z.1.1.1.1.1.1,z.1.2,z.2)) := by certify_cost
        exact .input mv exprLca
      certify_cost
    certify_cost
  certify_cost

theorem readsEntry : Reads F entry := by
  unfold Reads entry
  apply Expr.branch
  · certify_cost
  · certify_cost
  apply Expr.branch
  · certify_cost
  · certify_cost
  apply letExpr
  · certify_cost
  apply letExpr
  · certify_cost
  apply letExpr
  · certify_cost
  apply letExpr
  · certify_cost
  apply letExpr
  · certify_cost
  have mv : View F (fun z : (((((Input × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × Token =>
      (z.1.1.1.1.1.1.2,z.1.1.1.1.1.1.1.2,z.1.1.2,z.2)) := by certify_cost
  apply Expr.branch
  · certify_cost
  · exact .input mv exprEnterLeaf
  exact .input mv exprEnterFork

theorem checkedAllocate : Checked F (fun z => keep z (allocate z)) := by
  have work := checkedFill (n := fun p : Input × ℕ => p.2) (d := fun _ => (0,0))
    (.snd .arg) (by certify_cost) ((readsEntry (F := F)).focus (.fst .arg))
  unfold allocate
  apply letKeep
  · certify_cost
  exact .output work (.split .fst .arg)

end Syntax
end GMP.Near.Sample
