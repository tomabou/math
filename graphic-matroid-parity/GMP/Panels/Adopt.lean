import GMP.Panels.ClosureReserve

/-!
# Processing a selected identifier

Disable the selected step, record the greatest step, and scan
the owner's full list if this use closes its shell.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n : ℕ} (q : Directory S)

abbrev Docket (S : Type) := (Policy × Ledger) × Collection S

def release (p : Collection S × ℕ × Bool) : Run (Collection S) :=
  branch (ret p.2.2) (fun _ => close q (p.1,p.2.1)) (fun _ => ret p.1)

def adopt (p : Docket S × ℕ) : Run (Docket S) :=
  let w := p.1.1.1
  let a := p.1.1.2
  let r := p.1.2.1
  let t := p.1.2.2
  Cost.bind (Cost.read t.1.1.1 p.2 Meta.blank) fun m =>
  Cost.bind (frame (disable q) (((w,a),r,m,p.2),t,p.2)) fun u =>
  let y := u.1.2.2
  Cost.bind (frame stamp ((u.1.1.1,(u.1.2.1,u.2),y.1.shell),
    u.1.1.2,u.1.1.1,y)) fun v =>
  frame (release q) ((v.1.1,v.2.1),v.1.2.1,v.1.2.2,v.2.2)

theorem release_checked : Checked Bit (release q) := by certify_cost [close_checked q]

theorem adopt_checked : Checked Bit (adopt q) := by
  certify_cost [Checked.frame (W := (Policy × Ledger) × Groups × Meta × ℕ) (disable_checked q),
    Checked.frame (W := Policy × Collection S × ℕ) stamp_checked,
    Checked.frame (W := Policy × Ledger) (release_checked q)]

variable {q} {u : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b : Book} {r : Groups} {o : Owners n} {x : Fin n} {xs : List (Fin n)}
  {w : Policy} {a : Ledger} {m : Meta}

def released (o : Owners n) (a : Ledger) (w : Policy) (m : Meta) :=
  if fresh a w m then covers o m.shell else ∅

theorem release_spec (fit : Fits C u s) (loc : Located C b)
    (layout : ¬ m.kind < 3 → ListedOwner r o m.shell) (a : Ledger) (w : Policy) :
    Cleared C u (r,b,s) (released o a w m)
      (release q ((r,b,s),m.shell,fresh a w m)) (spend o a w m + 1) := by
  cases e : fresh a w m with
  | false =>
    simp only [release,branch,ret,Bool.false_eq_true,ite_false,released,spend,e]
    exact ⟨rfl,u,fit,.refl _ _,by dsimp only; omega⟩
  | true =>
    obtain ⟨same,v,ok,h,cost⟩ := (layout (fresh_info e).1).close fit loc
    simp only [release,branch,ret,ite_true,released,spend,e]
    refine ⟨same,v,ok,h,?_⟩
    dsimp only at cost ⊢
    omega

theorem adopt_eq (q : Directory S) (w : Policy) (a : Ledger) (r : Groups)
    (b : Book) (s : Desk S) (x : ℕ) :
    let m := b.info x
    let u := disable q ((b,s),x)
    let v := release q ((r,u.1),m.shell,fresh a w m)
    adopt q (((w,a),r,b,s),x) =
      (((w,record a w m x),v.1),u.2+stampCost a m+v.2+4) := by
  simp only [adopt,Cost.bind,Cost.read,frame,stamp_eq,Book.info,Meta.readAt,Prod.mk.injEq,
    true_and]
  omega

end GMP.Panels.Commit
