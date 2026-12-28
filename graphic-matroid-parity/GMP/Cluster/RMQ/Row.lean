import GMP.Cluster.RMQ.Directory

/-!
# Scalar loops over the sparse table

A level stores minima for all complete blocks of one power-of-two
length. Only complete blocks are read or written in the doubling loop.
-/

namespace GMP.Cluster.RMQ

open GMP.Cost GMP.Reduction.ArrayCode

/-- K, block length, doubled length, old offset, next offset. -/
abbrev Plan := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev State := ℕ × Rows

def plan (K j p : ℕ) : Run Plan :=
  Cost.bind (Cost.mul 2 p) fun width =>
  Cost.bind (Cost.add K 1) fun stride =>
  Cost.bind (Cost.mul j stride) fun base =>
  Cost.bind (Cost.add base stride) fun next =>
  ret (K,p,width,base,next)

def merge (d : Plan) (i : ℕ) (a : Rows) : Run Rows :=
  Cost.bind (Cost.add i 1) fun x =>
  Cost.bind (Cost.add i d.2.2.1) fun last =>
  branch (Cost.le last d.1) (fun _ =>
    Cost.bind (Cost.add d.2.2.2.1 x) fun u =>
    Cost.bind (Cost.add u d.2.1) fun v =>
    Cost.bind (Cost.add d.2.2.2.2 x) fun target =>
    Cost.bind (Cost.read a u (0,0)) fun l =>
    Cost.bind (Cost.read a v (0,0)) fun r =>
    Cost.bind (best l r) fun val =>
    Cost.write a target val) (fun _ => ret a)

def advance (K j : ℕ) (s : State) : Run State :=
  Cost.bind (plan K j s.1) fun d =>
  Cost.bind (loop d.1 (merge d) s.2) fun a =>
  ret (d.2.2.1,a)

def expand (K J : ℕ) (a : Rows) :=
  Cost.bind (loop J (fun j => advance K j) (1,a)) fun z => ret z.2

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedMerge : Checked F (fun z : ℕ × Plan × Rows =>
    keep z.2.1 (merge z.2.1 z.1 z.2.2)) := by
  unfold merge
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  apply branchKeep
  · certify_cost
  · apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    exact editRowsKeep (by certify_cost) (by certify_cost) (by certify_cost)
  exact .value (.comp .fst (.comp .fst .snd))

abbrev Context := ℕ × (ℕ × ℕ) × State

theorem checkedAdvance : Checked F (fun z : Context =>
    keep z.2.1 (advance z.2.1.1 z.1 z.2.2)) := by
  have sweep := checkedLoop (n := fun d : Plan => d.1) (body := fun i d => merge d i)
    (.fst .arg) (checkedMerge (F := F))
  have mv : Move F (fun z : Context × Plan => (z.1.2.1,z.2,z.1.2.2.2)) := by certify_cost
  have finish : Move F (fun z : (ℕ × ℕ) × Plan × Rows => (z.1,z.2.1.2.2.1,z.2.2)) := by
    certify_cost
  unfold advance
  apply letKeep
  · certify_cost
  exact .pipe (.input mv (.frame sweep)) (.value finish)

theorem checkedExpand : Checked F (fun z : (ℕ × ℕ) × Rows =>
    keep z.1 (expand z.1.1 z.1.2 z.2)) := by
  have work := checkedLoop (n := fun t : ℕ × ℕ => t.2)
    (body := fun j t => advance t.1 j) (.snd .arg) (checkedAdvance (F := F))
  have move : Move F (fun z : (ℕ × ℕ) × Rows => (z.1,1,z.2)) := by certify_cost
  exact .pipe (.input move work) (.value (.split .arg .snd))

end Syntax
end GMP.Cluster.RMQ
