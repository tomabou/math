import GMP.Cluster.Rake.Result
import GMP.Cluster.Rake.Width

/-!
# Assigning parent pointers and leaf intervals

Drafts are in bottom-up allocation order. A single reverse scan
therefore visits a parent before either child. It places two records
on each nontrivial visit.
-/

namespace GMP.Cluster.Order

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell GMP.Cluster.Rake

abbrev Data := ℕ × Rake.State
abbrev Table := Array Node
abbrev Job := ℕ × ℕ × Node × Node

def atNode (m : Table) (i : ℕ) := m[i]?.getD nullNode

def placed (u : Draft) (up depth first : ℕ) : Node :=
  (up,depth,u.1,u.2.1,first,first+u.2.2.1,u.2.2.2.1,u.2.2.2.2)

def place (u : Draft) (up depth first : ℕ) : Run Node :=
  Cost.bind (Cost.add first u.2.2.1) fun past =>
  ret (up,depth,u.1,u.2.1,first,past,u.2.2.2.1,u.2.2.2.2)

def seed (d : Data) (i : ℕ) :=
  branch (Cost.eq i d.1)
    (fun _ => Cost.bind (Cost.read d.2.2 i spare) fun u => place u 0 0 1)
    (fun _ => ret nullNode)

def prepare (s : Rake.State) (m : Table) (i : ℕ) (u : Draft) : Run Job :=
  Cost.bind (Cost.read m i nullNode) fun top =>
  Cost.bind (Cost.read s.2 u.1 spare) fun l =>
  Cost.bind (Cost.read s.2 u.2.1 spare) fun r =>
  Cost.bind (Cost.add top.depth 1) fun dep =>
  Cost.bind (place l i dep top.first) fun a =>
  Cost.bind (place r i dep a.past) fun b =>
  ret (u.1,u.2.1,a,b)

def put (z : Job × Table) : Run Table :=
  Cost.bind (Cost.edit (z.1,z.2) z.1.1 z.1.2.2.1) fun t =>
  Cost.write t.2 t.1.2.1 t.1.2.2.2

def step (k : ℕ) (d : Data) (m : Table) :=
  Cost.bind (Cost.sub d.1 k) fun i =>
  Cost.bind (Cost.read d.2.2 i spare) fun u =>
  branch (Cost.eq u.1 0) (fun _ => ret m) fun _ =>
  Cost.bind (prepare d.2 m i u) fun job =>
  put (job,m)

def scan (d : Data) :=
  Cost.bind (Cost.add d.1 1) fun cap =>
  Cost.bind (fill nullNode cap (seed d)) fun m =>
  loop d.1 (fun k => step k d) m

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem readsSeed : Reads F seed := by unfold Reads; certify_cost

theorem exprPrepare : Expr F (fun z : (Rake.State × Table) × ℕ × Draft =>
    prepare z.1.1 z.1.2 z.2.1 z.2.2) := by certify_cost

theorem checkedPut : Checked F put := by certify_cost

abbrev Context := ℕ × Data × Table

theorem checkedStep : Checked F (fun z : Context =>
    keep z.2.1 (step z.1 z.2.1 z.2.2)) := by
  unfold step
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  apply branchKeep
  · certify_cost
  · exact .value (.comp .fst (.comp .fst .snd))
  apply letKeep
  · have v : View F (fun z : (Context × ℕ) × Draft =>
        ((z.1.1.2.1.2,z.1.1.2.2),z.1.2,z.2)) := by certify_cost
    exact .input v exprPrepare
  have mv : Move F (fun z : ((Context × ℕ) × Draft) × Job =>
      (z.1.1.1.2.1,z.2,z.1.1.1.2.2)) := by certify_cost
  exact .input mv (.frame checkedPut)

theorem checkedScan : Checked F (fun d => keep d (scan d)) := by
  have seedAll := checkedFill (n := fun z : Data × ℕ => z.2) (d := fun _ => nullNode)
    (.snd .arg) (by certify_cost) ((readsSeed (F := F)).focus (.fst .arg))
  have sweep := checkedLoop (n := fun d : Data => d.1) (body := step)
    (.fst .arg) (checkedStep (F := F))
  unfold scan
  apply letKeep
  · certify_cost
  exact .pipe (.output seedAll (.split .fst .arg)) sweep

end Syntax
end GMP.Cluster.Order
