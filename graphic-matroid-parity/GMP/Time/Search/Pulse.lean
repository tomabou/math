import GMP.Time.Search.Landing

/-!
# Reading and writing a grouped address

The encoding walk follows a leaf rank. The decoding walk takes the
next branch from the low digit of the argument. Both implementations
read just one child record and one interval per step.
-/

namespace GMP.Search.Geometry.Stride

open GMP.Cost GMP.Cluster GMP.Queries.Digit

abbrev Cursor := ℕ × ℕ × ℕ × ℕ
abbrev Env := Store × ℕ
abbrev Ticket := (Env × ℕ) × Cursor

def steer (s : Store) (i e j : ℕ) :=
  if e = 0 then decide (j%2 = 1) else turn s i e

def select (s : Store) (i e j : ℕ) :=
  Cost.bind (treeNode s i) fun a =>
  Cost.branch (Cost.eq e 0)
    (fun _ => Cost.bind (Cost.mod j 2) fun z => Cost.eq z 1)
    (fun _ => span s a.right e)

def step (s : Store) (i : ℕ) (b : Bool) :=
  Cost.bind (treeNode s i) fun a =>
  Cost.branch (ret b)
    (fun _ => ret a.right)
    (fun _ => Cost.branch (Cost.eq a.left 0) (fun _ => ret i) (fun _ => ret a.left))

def addDigit (b : Bool) (w z : ℕ) :=
  Cost.branch (ret b) (fun _ => Cost.add w z) (fun _ => ret z)

def pulse (z : Env × Cursor) : Run Cursor :=
  let p := z.2
  Cost.bind (select z.1.1 p.1 z.1.2 p.2.1) fun b =>
  Cost.bind (step z.1.1 p.1 b) fun c =>
  Cost.bind (Cost.div p.2.1 2) fun j =>
  Cost.bind (Cost.mul 2 p.2.2.1) fun w =>
  Cost.bind (addDigit b p.2.2.1 p.2.2.2) fun u =>
  ret (c,j,w,u)

def tick (z : ℕ × Ticket) : Run Ticket :=
  Cost.bind (pulse (z.2.1.1,z.2.2)) fun p => ret (z.2.1,p)

def visit (s : Store) (e i j w z : ℕ) : Cursor :=
  let b := steer s i e j
  (child s i b,j/2,2*w,b.toNat*w+z)

theorem select_checked : Expr Bit (fun z : Store × ℕ × ℕ × ℕ =>
    select z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold select Node.right
  certify_cost [exprSpan (F := Bit)]

theorem step_checked : Expr Bit (fun z : Store × ℕ × Bool => step z.1 z.2.1 z.2.2) := by
  unfold step Node.left Node.right
  certify_cost

theorem pulse_checked : Expr Bit pulse := by
  unfold pulse addDigit
  certify_cost [step_checked,select_checked]

theorem tick_checked : Checked Bit tick := by certify_cost [pulse_checked]

theorem select_spec (s : Store) (i e j : ℕ) :
    (select s i e j).1 = steer s i e j ∧ (select s i e j).2 ≤ 11 := by
  by_cases no : e = 0
  · simp [select,Cost.bind,treeNode,Cost.read,Cost.branch,Cost.eq,Cost.mod,steer,no]
    rfl
  simp only [select,Cost.bind,Cost.branch,Cost.eq,decide_eq_true_eq,no,ite_false,steer,turn]
  exact ⟨rfl,by change 1 + (1+7+1)+1 ≤ _; decide⟩

theorem step_spec (s : Store) (i : ℕ) (b : Bool) :
    (step s i b).1 = child s i b ∧ (step s i b).2 ≤ 5 := by
  cases b <;> by_cases h : (node s i).left = 0 <;>
    simp [step,child,Cost.branch,Cost.eq,ret,Cost.bind,node,treeNode,Cost.read] at h ⊢
  · simp [h]
  · simp [h]

theorem addDigit_spec (b : Bool) (w z : ℕ) :
    (addDigit b w z).1 = b.toNat*w+z ∧ (addDigit b w z).2 ≤ 2 := by
  cases b <;> simp [addDigit,Cost.branch,ret,Cost.add]

theorem tick_spec (s : Store) (e d i j w z r : ℕ) :
    let x := tick (r,((s,e),d),i,j,w,z)
    x.1 = (((s,e),d),visit s e i j w z) ∧ x.2 ≤ 26 := by
  obtain ⟨a,aa⟩ := select_spec s i e j
  obtain ⟨b,bb⟩ := step_spec s i (steer s i e j)
  obtain ⟨f,ff⟩ := addDigit_spec (steer s i e j) w z
  simp only [tick,pulse,Cost.bind,Cost.div,Cost.mul,ret,a,b,f,visit]
  exact ⟨trivial,by omega⟩

end GMP.Search.Geometry.Stride
