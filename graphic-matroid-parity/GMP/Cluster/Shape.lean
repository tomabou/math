import GMP.Cluster.Comb

/-!
# Constant-time access to the binary tree

The table keeps the original ends and the pending-interval tickets.
An individual access uses division by two and a constant number of
scalar index operations, without storing a copy of each subtree.
-/

namespace GMP.Cluster.Comb

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

abbrev Data := ℕ × Array ℕ × Book

def branchName (i : ℕ) :=
  Cost.bind (Cost.mul 2 i) fun k => Cost.add k 3

def info (a : Array ℕ) (t : Book) (i d : ℕ) : Run Cell :=
  Cost.bind (Cost.read a i 0) fun r =>
  Cost.bind (Cost.read t i (0,0)) fun b =>
  Cost.bind (branchName i) fun fork =>
  Cost.bind (branchName r) fun endOld =>
  branch (Cost.eq d 0) (fun _ =>
    Cost.bind (Cost.add fork 1) fun l =>
    Cost.bind (branchName b.2) fun top =>
    branch (Cost.lt r b.2) (fun _ => ret (b.1,l,endOld,top))
      (fun _ => ret (b.1,l,0,top))) fun _ =>
  Cost.bind (Cost.add i 1) fun next =>
  Cost.bind (branchName next) fun left =>
  branch (Cost.lt next r) (fun _ => ret (fork,left,0,endOld))
    (fun _ => ret (fork,0,0,endOld))

def readCell (d : Data) (x : ℕ) : Run Cell :=
  Cost.bind (branchName d.1) fun top =>
  branch (Cost.eq x 1) (fun _ => ret (0,2,0,top)) fun _ =>
  branch (Cost.eq x 2) (fun _ =>
    branch (Cost.lt 0 d.1) (fun _ => ret (1,3,0,top)) (fun _ => ret (1,0,0,top))) fun _ =>
  Cost.bind (Cost.sub x 3) fun offset =>
  Cost.bind (Cost.div offset 2) fun i =>
  Cost.bind (Cost.mod offset 2) fun j =>
  info d.2.1 d.2.2 i j

def setup (x : Input) :=
  Cost.bind (scatter x) fun a =>
  Cost.bind (expand (x.1,a)) fun t =>
  ret (x.1,a,t)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

theorem readsCell : Reads F readCell := by
  unfold Reads
  certify_cost

theorem checkedSetup : Checked F (fun x => keep x (setup x)) := by
  have mv : Move F (fun z : Input × Array ℕ => (z.1,z.1.1,z.2)) := by certify_cost
  have advance := Checked.input mv (Checked.frame (checkedExpand (F := F)))
  have finish : Move F (fun z : Input × (ℕ × Array ℕ) × Book =>
      (z.1,z.2.1.1,z.2.1.2,z.2.2)) := by certify_cost
  exact .pipe checkedScatter (.pipe advance (.value finish))

end Syntax

theorem branchName_spec (i : ℕ) : branchName i = (branchId i,3) := rfl

theorem info_spec (a : Array ℕ) (t : Book) (i d : ℕ) :
    info a t i d =
      (if d = 0 then
        ((ticket t i).1,oldId i,if load a i < stop t i then branchId (load a i) else 0,
          branchId (stop t i))
       else (branchId i,if i+1 < load a i then branchId (i+1) else 0,0,branchId (load a i)),22) := by
  have aa : Cost.read a i 0 = (load a i,1) := rfl
  have tt : Cost.read t i (0,0) = (ticket t i,1) := rfl
  have add : branchId i + 1 = oldId i := rfl
  by_cases even : d = 0
  · by_cases lt : load a i < (ticket t i).2 <;>
      simp [info,Cost.bind,branchName_spec,aa,tt,branch,Cost.eq,Cost.lt,ret,Cost.add,even,
        add,lt,stop]
  by_cases lt : i+1 < load a i <;>
    simp [info,Cost.bind,branchName_spec,aa,tt,branch,Cost.eq,Cost.lt,ret,Cost.add,even,lt]

theorem readCell_spec (d : Data) (x : ℕ) :
    (readCell d x).1 = shape d.1 d.2.1 d.2.2 x ∧ (readCell d x).2 ≤ 36 := by
  by_cases one : x = 1
  · simp [readCell,one,shape,Cost.bind,branchName_spec,branch,Cost.eq,ret]
  by_cases two : x = 2
  · subst x
    by_cases pos : 0 < d.1 <;>
      simp [readCell,shape,Cost.bind,branchName_spec,branch,Cost.eq,Cost.lt,ret,pos]
  simp [readCell,shape,Cost.bind,branchName_spec,branch,Cost.eq,Cost.sub,Cost.div,
    Cost.mod,one,two,info_spec]

variable {n : ℕ} {a : Array Tree.Row} {high : ℕ → ℕ}

theorem setup_spec (h : Tree.Sorted n a high) :
    let z := setup (n,a)
    z.1.1 = n ∧ Rooted (2*n+2) (shape n z.1.2.1 z.1.2.2) ∧
    (∀ i < n, load z.1.2.1 i = high i) ∧ z.2 ≤ 14+28*n+6*a.size := by
  obtain ⟨series,get,c₁⟩ := scatter_spec h
  obtain ⟨progress,c₂⟩ := expand_spec series
  simp only [setup,Cost.bind,ret]
  exact ⟨trivial,rooted series progress,get,by omega⟩

end GMP.Cluster.Comb
