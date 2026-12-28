import GMP.Panels.SeedProof
import GMP.Panels.Columns
import GMP.Panels.Book

/-!
# The registry and the independent permission flags

A color retirement never clears a permitted position. The two
arrays initially have the same activity indicator, then evolve
under the different rules proved for the commitment.
-/

namespace GMP.Panels.Seed

open GMP.Cost GMP.Shell Colors Commit

abbrev Records := Array Meta × Array Bool × Store

def active (z : Array Meta × ℕ) : Run Bool :=
  Cost.bind (Cost.read z.1 z.2 Meta.blank) fun m =>
  Cost.bind (Cost.eq m.kind 0) Cost.neg

theorem active_expr : Expr Bit active := by certify_cost

def enroll (a : Array Meta) : Run Records :=
  Cost.bind (init a) fun r =>
  Cost.bind (Cost.size r.1) fun n =>
  let t := frame (Columns.create active false) (r.2,r.1,n)
  ((t.1.2.1,t.1.2.2,t.1.1),t.2)

theorem enroll_checked : Checked Bit enroll := by
  certify_cost [init_checked,Checked.frame (W := Store)
    (Columns.create_checked active false .bit active_expr)]

variable {n : ℕ} {a : Array Meta} {u : Front (Fin n)}

theorem active_eq (a : Array Meta) (i : ℕ) :
    active (a,i) = ((Fields (Meta.readAt a i) i).1,5) := by
  by_cases h : (a[i]?.getD Meta.blank).kind = 0 <;>
    simp [active,Cost.bind,Cost.read,Cost.eq,Cost.neg,Fields,Meta.readAt,h]

theorem enroll_spec (ok : Fits a u) :
    ∃ flags store k, enroll a = ((a,flags,store),k) ∧ Rep u store ∧
      (∀ i : Fin n, flags[i.val]?.getD false = u.keep i) ∧ k ≤ 14 + 45*n := by
  obtain ⟨same,rep,bound⟩ := init_spec ok
  obtain ⟨eq,mask,paid⟩ := Columns.result (p := active) (x := a) (n := n) (c := 5)
    false (fun i _ => by rw [active_eq])
  simp only [enroll,Cost.bind,Cost.size,same,ok.size,frame,eq]
  refine ⟨_,_,_,rfl,rep,?_,by omega⟩
  intro i
  rw [mask.get i.val i.isLt,active_eq,ok.row]
  rfl

end GMP.Panels.Seed
