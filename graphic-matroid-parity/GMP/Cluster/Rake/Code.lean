import GMP.Cluster.Rake.Book
import GMP.Shell.Fill

/-!
# Scalar code for one contraction

The two arrays contain the current slots and the immutable drafts.
Three individual indexed writes suffice to retire one child slot,
replace the upper slot and append one binary merge to the drafts.
-/

namespace GMP.Cluster.Rake

open GMP.Cost GMP.Reduction.ArrayCode

abbrev State := (ℕ × Array Stub) × Array Draft
abbrev Command := ℕ × ℕ × ℕ × Stub × Draft

def missing : Stub := (0,0,0)
def spare : Draft := (0,0,0,0,0)

def slot (s : State) (i : ℕ) := s.1.2[i]?.getD missing
def draft (s : State) (i : ℕ) := s.2[i]?.getD spare

def scan (s l r : Stub) (b : ℕ) :=
  Cost.bind (Cost.eq s.id 0) fun dead =>
  Cost.bind (Cost.eq s.left 0) fun last =>
  Cost.bind (Cost.le l.id b) fun leftOld =>
  Cost.bind (Cost.le r.id b) fun rightOld =>
  Cost.bind (Cost.eq l.left 0) fun leftLeaf =>
  Cost.bind (Cost.eq r.left 0) fun rightLeaf =>
  branch (disj dead last) (fun _ => ret 0) fun _ =>
  branch (Cost.eq s.right 0)
    (fun _ => branch (ret leftOld) (fun _ => ret s.left) (fun _ => ret 0)) fun _ =>
  branch (conj leftOld leftLeaf) (fun _ => ret s.left) fun _ =>
  branch (conj rightOld rightLeaf) (fun _ => ret s.right) (fun _ => ret 0)

def target (s : State) (x b : ℕ) :=
  Cost.bind (Cost.read s.1.2 x missing) fun v =>
  Cost.bind (Cost.read s.1.2 v.left missing) fun l =>
  Cost.bind (Cost.read s.1.2 v.right missing) fun r =>
  scan v l r b

def update (s t : Stub) (y i : ℕ) : Run Stub :=
  branch (Cost.eq s.right 0) (fun _ => ret (i,t.left,t.right)) fun _ =>
  branch (Cost.eq s.left y) (fun _ => ret (i,s.right,0)) (fun _ => ret (i,s.left,0))

def combine (s t : Stub) (l r : Draft) : Run Draft :=
  Cost.bind (Cost.add l.2.2.1 r.2.2.1) fun span =>
  branch (Cost.eq s.right 0)
    (fun _ => ret (s.id,t.id,span,l.2.2.2.1,r.2.2.2.2))
    (fun _ => ret (s.id,t.id,span,l.2.2.2.1,l.2.2.2.2))

def prepare (s : State) (x y : ℕ) : Run Command :=
  Cost.bind (Cost.read s.1.2 x missing) fun u =>
  Cost.bind (Cost.read s.1.2 y missing) fun v =>
  Cost.bind (Cost.read s.2 u.id spare) fun l =>
  Cost.bind (Cost.read s.2 v.id spare) fun r =>
  Cost.bind (Cost.add s.1.1 1) fun i =>
  Cost.bind (update u v y i) fun row =>
  Cost.bind (combine u v l r) fun cell =>
  ret (x,y,i,row,cell)

def execute (z : State × Command) : Run State :=
  Cost.bind (Cost.edit ((z.1.2,z.2),z.1.1.2) z.2.1 z.2.2.2.2.1) fun a =>
  Cost.bind (Cost.edit a a.1.2.2.1 missing) fun b =>
  Cost.edit ((b.1.2.2.2.1,b.2),b.1.1) b.1.2.2.2.1 b.1.2.2.2.2.2

def contract (s : State) (x y : ℕ) :=
  Cost.bind (prepare s x y) fun job =>
  execute (s,job)

def step (n b i : ℕ) (s : State) :=
  Cost.bind (Cost.sub n i) fun x =>
  Cost.bind (target s x b) fun y =>
  branch (Cost.eq y 0) (fun _ => ret s) (fun _ => contract s x y)

def pass (n : ℕ) (s : State) :=
  loop n (step n s.1.1) s

def run (n t : ℕ) (s : State) :=
  loop t (fun _ => pass n) s

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprTarget : Expr F (fun z : State × ℕ × ℕ => target z.1 z.2.1 z.2.2) := by
  certify_cost

theorem exprPrepare : Expr F (fun z : State × ℕ × ℕ => prepare z.1 z.2.1 z.2.2) := by
  certify_cost

theorem checkedExecute : Checked F execute := by certify_cost

abbrev Stage := ℕ × (ℕ × ℕ) × State

theorem checkedStep : Checked F (fun z : Stage =>
    keep z.2.1 (step z.2.1.1 z.2.1.2 z.1 z.2.2)) := by
  unfold step
  apply letKeep
  · certify_cost
  apply letKeep
  · exact .input (.pair (.snd (.snd (.fst .arg))) (.pair (.snd .arg)
      (.snd (.fst (.snd (.fst .arg)))))) exprTarget
  apply branchKeep
  · certify_cost
  · exact .value (.comp .fst (.comp .fst .snd))
  unfold contract
  apply letKeep
  · exact .input (.pair (.snd (.snd (.fst (.fst .arg))))
      (.pair (.snd (.fst .arg)) (.snd .arg))) exprPrepare
  have mv : Move F (fun z : ((Stage × ℕ) × ℕ) × Command =>
      (z.1.1.1.2.1,z.1.1.1.2.2,z.2)) := by certify_cost
  exact .input mv (.frame checkedExecute)

theorem checkedPass : Checked F (fun z : ℕ × State => keep z.1 (pass z.1 z.2)) := by
  have sweep := checkedLoop (n := fun z : ℕ × ℕ => z.1)
    (body := fun i z => step z.1 z.2 i) (.fst .arg) (checkedStep (F := F))
  have mv : Move F (fun z : ℕ × State => ((z.1,z.2.1.1),z.2)) := by certify_cost
  exact .input mv (.output sweep (.split .fst .arg))

theorem checkedRun : Checked F (fun z : (ℕ × ℕ) × State => run z.1.1 z.1.2 z.2) := by
  have body : Checked F (fun z : ℕ × (ℕ × ℕ) × State =>
      keep z.2.1 (pass z.2.1.1 z.2.2)) := by
    have mv : Move F (fun z : ℕ × (ℕ × ℕ) × State => (z.2.1.2,z.2.1.1,z.2.2)) := by
      certify_cost
    have out : Move F (fun z : ℕ × ℕ × State => ((z.2.1,z.1),z.2.2)) := by certify_cost
    exact .input mv (.output (.frame checkedPass) out)
  exact .output (checkedLoop (n := Prod.snd)
    (body := fun _ (z : ℕ × ℕ) => pass z.1) (.snd .arg) body) .snd

end Syntax
end GMP.Cluster.Rake
