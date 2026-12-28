import GMP.Panels.Mixed

/-!
# A scalar inspector at either parity of the lower level
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Colors

variable {S : Type} (D : Service S) (H : Tools S)

def orient (x : ℕ × Response S) : Run (S × Alert) :=
  branch (Cost.eq x.1 x.2.1.1)
    (fun _ => ret (x.2.2.1,x.2.2.2,none))
    (fun _ => Short.finish reflect (x.2.2.1,x.2.2.2,none))

def even (p : S × Keys) : Run (S × Alert) :=
  branch (Cost.eq p.2.2.1 p.2.2.2)
    (fun _ => tryOne D.directory (p.1,p.2,0))
    (fun _ => Cost.bind (frame (Dispatch.probe D) (p.2.2.1,p)) orient)

def inspection (p : S × Keys) : Run (S × Alert) :=
  Cost.bind (Cost.mod p.2.1 2) fun a =>
  branch (Cost.eq a 0) (fun _ => even D p) (fun _ => odd D.directory H p)

theorem orient_checked : Checked Bit (orient (S := S)) := by
  certify_cost [Short.finish_checked (S := S) reflect_expr]

theorem even_checked : Checked Bit (even D) := by
  certify_cost [tryOne_checked D.directory,Checked.frame (W := ℕ) (probe_checked D),
    orient_checked (S := S)]

theorem inspection_checked : Checked Bit (inspection D H) := by
  certify_cost [even_checked D,odd_checked D.directory H]

def inspector : Inspect S := ⟨inspection D H,inspection_checked D H⟩

theorem orient_cost (x : ℕ × Response S) : (orient x).2 ≤ 7 := by
  have h := reflect_cost (x.2.2.2,none)
  by_cases e : x.1 = x.2.1.1 <;>
    simp only [orient,branch,Cost.eq,Short.finish,Cost.bind,ret,e,decide_true,decide_false,
      Bool.false_eq_true,ite_false,ite_true] <;> omega

variable {D} {n : ℕ} {B : Board (Fin n)} {L : Guide B} {u : Front (Fin n)}
  {i j : Fin n} {p : Issue → Prop} {z : Signal}

theorem indicates_small {e : Event (Fin n)} (h : Indicates Fin.val e z) : z.1 ≤ 4 := by
  cases e with
  | down => rw [show z = _ from h]
  | _ => simp only [Indicates] at h; omega

theorem orient_safe {C : Catalog D.directory n} {r : Response S}
    (h : Resolved D B u i j C r) (acc : B.Accurate u) (top : u.Request i j)
    (same : B.level i = B.level j) :
    (orient (i.val,r)).1.1 = r.2.1 ∧ Safe L u p i j (orient (i.val,r)).1.2 := by
  obtain ⟨_,a,b,sw,order,e,answer,code⟩ := h
  rcases sw with ⟨left,right⟩|⟨left,right⟩ <;> subst i <;> subst j
  · simp only [orient,branch,Cost.eq,order,decide_true,ite_true,ret]
    exact ⟨trivial,.normal (Plan.answered acc top answer code) (indicates_small code)⟩
  · have ne : b.val ≠ a.val := fun g => top.2.2 (congrArg u.tint (Fin.ext g))
    simp only [orient,branch,Cost.eq,order,ne,decide_false,Bool.false_eq_true,ite_false,
      Short.finish,Cost.bind,ret]
    have decision : Safe L u p a b (r.2.2,none) :=
      .normal (Plan.answered acc top.reverse answer code) (indicates_small code)
    exact ⟨trivial,decision.reverse same.symm⟩

end GMP.Panels.Short
