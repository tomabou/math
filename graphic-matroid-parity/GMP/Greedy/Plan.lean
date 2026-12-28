import GMP.Greedy.Lookup
import GMP.Greedy.Components
import GMP.Structures.Auto

/-!
# Planning a pair without a speculative update

Read four representatives, orient the first link by size, and redirect
both endpoints of the second link as if the first link were present.
If either link would close a circuit, no cell is changed.
-/

namespace GMP.Greedy

open GMP.Cost GMP.Reduction.ArrayCode

def choose (weights : Array ℕ) (e : Edge) :=
  Cost.bind (Cost.read weights e.1 0) fun x =>
  Cost.bind (Cost.read weights e.2 0) fun y =>
  branch (Cost.le x y) (fun _ => ret e) (fun _ => ret (e.2,e.1))

def project (e : Edge) (x : ℕ) :=
  branch (Cost.eq x e.1) (fun _ => ret e.2) (fun _ => ret x)

def plan (weights : Array ℕ) (p : Pair) :=
  Cost.bind (choose weights p.1) fun e =>
  Cost.bind (project e p.2.1) fun x =>
  Cost.bind (project e p.2.2) fun y => ret (e,x,y)

def different (e : Edge) :=
  Cost.bind (Cost.eq e.1 e.2) Cost.neg

def passes (p : Pair) :=
  Cost.bind (different p.1) fun a =>
  Cost.bind (different p.2) fun b =>
  Cost.conj a b

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprChoose : Expr F (fun z : Array ℕ × Edge => choose z.1 z.2) := by
  certify_cost

theorem exprPlan : Expr F (fun z : Array ℕ × Pair => plan z.1 z.2) := by
  certify_cost

theorem exprPasses : Expr F passes := by certify_cost

end Syntax

variable {n : ℕ} {d : Cells} {c : Color n} {a b v : Fin n}

def orderBySize (d : Cells) (e : Endpoints n) :=
  if weight d e.1 ≤ weight d e.2 then e else (e.2,e.1)

def arrow (d : Cells) (c : Color n) (e : Endpoints n) :=
  orderBySize d (colors c e)

def joined (d : Cells) (c : Color n) (e : Endpoints n) : Color n :=
  merge c (arrow d c e).1 (arrow d c e).2

def linked (d : Cells) (c : Color n) (e : Endpoints n) : Cells :=
  (attach d (arrow d c e).1.val (arrow d c e).2.val).1

theorem direction (d : Cells) (c : Color n) (e : Endpoints n) :
    Direction (arrow d c e).1 (arrow d c e).2 (c e.1) (c e.2) := by
  unfold arrow orderBySize
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem Valid.linked (h : Valid c d) (e : Endpoints n) (ne : c e.1 ≠ c e.2) :
    Valid (joined d c e) (Greedy.linked d c e) := by
  unfold joined Greedy.linked arrow orderBySize colors
  split
  · next small => exact h.attach (h.fixed _) (h.fixed _) ne small
  · next large => exact h.attach (h.fixed _) (h.fixed _) ne.symm (le_of_not_ge large)

theorem choose_eq (d : Cells) (e : Endpoints n) :
    choose d.2 (edgeIndex e) = (edgeIndex (orderBySize d e),6) := by
  change (Cost.bind (weight d e.1,1) fun x =>
    Cost.bind (weight d e.2,1) fun y =>
    branch (Cost.le x y) (fun _ => ret (edgeIndex e))
      (fun _ => ret ((edgeIndex e).2,(edgeIndex e).1))) = _
  by_cases small : weight d e.1 ≤ weight d e.2 <;>
    simp [Cost.bind,branch,Cost.le,ret,orderBySize,small,edgeIndex]

theorem project_eq (a b v : Fin n) :
    project (edgeIndex (a,b)) v.val = ((redirect a b v).val,2) := by
  by_cases eq : v = a
  · subst v
    simp [project,edgeIndex,branch,Cost.eq,ret,redirect]
  have ne : v.val ≠ a.val := fun h => eq (Fin.ext h)
  simp [project,edgeIndex,branch,Cost.eq,ret,redirect,eq,ne]

def proposed (d : Cells) (c : Color n) (e f : Endpoints n) :=
  pairIndex (arrow d c e,colors (joined d c e) f)

theorem plan_eq (d : Cells) (c : Color n) (e f : Endpoints n) :
    plan d.2 (pairIndex (colors c e,colors c f)) = (proposed d c e f,13) := by
  have eq (x : Fin n) :
      project (edgeIndex (orderBySize d (colors c e))) (c x).val =
        ((joined d c e x).val,2) :=
    project_eq (arrow d c e).1 (arrow d c e).2 (c x)
  rw [plan,pairIndex,choose_eq]
  change (Cost.bind (edgeIndex (orderBySize d (colors c e)),6) fun a =>
    Cost.bind (project a (c f.1).val) fun x =>
    Cost.bind (project a (c f.2).val) fun y => ret (a,x,y)) = _
  simp only [Cost.bind,eq]
  rfl

theorem passes_cost (p : Pair) : (passes p).2 = 9 := rfl

theorem passes_edges (a b x y : ℕ) :
    (passes ((a,b),x,y)).1 = true ↔ a ≠ b ∧ x ≠ y := by
  simp [passes,Cost.bind,Cost.conj,different,Cost.eq,Cost.neg]

theorem passes_iff (d : Cells) (c : Color n) (e f : Endpoints n) :
    (passes (proposed d c e f)).1 = true ↔
      c e.1 ≠ c e.2 ∧ joined d c e f.1 ≠ joined d c e f.2 := by
  rw [← (direction d c e).distinct]
  unfold proposed pairIndex edgeIndex colors
  rw [passes_edges]
  exact and_congr (not_congr Fin.ext_iff.symm) (not_congr Fin.ext_iff.symm)

end GMP.Greedy
