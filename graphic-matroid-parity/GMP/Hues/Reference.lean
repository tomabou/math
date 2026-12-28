import GMP.Hues.Access
import GMP.Queries.Posts.Name
import GMP.Near.Aggregate.Goal

/-!
# Converting a color exclusion into a permanent row reference

A logical name need not be a row of its class. We translate it through
the bijection and read the first historical member. An absent or empty
class requires no exclusion. The member need not be live.
-/

namespace GMP.Hues

open GMP.Cost GMP.Panels GMP.Queries

def reference (p : State × Classes.Ban) : Run ℕ :=
  Cost.bind (Registry.label (p.1,p.2.2)) fun t =>
  branch (Cost.conj p.2.1 t.1)
    (fun _ =>
      Cost.bind (Cost.read p.1.1.2.2 t.2 (0,0)) fun e =>
      branch (Cost.lt 0 e.2)
        (fun _ => Cost.add e.1 1)
        (fun _ => ret 0))
    (fun _ => ret 0)

theorem reference_expr : Expr Bit reference := by
  certify_cost [Registry.label_expr (S := Bool)]

variable {N : ℕ} {u : Front (Fin N)} {z : State}

theorem reference_cost (p : State × Classes.Ban) : (reference p).2 ≤ 32 := by
  by_cases on : p.2.1 && (Registry.label (p.1,p.2.2)).1.1 <;>
    by_cases full : 0 < (p.1.1.2.2[(Registry.label (p.1,p.2.2)).1.2]?.getD (0,0)).2 <;>
    simp only [reference,Cost.bind,branch,Cost.lt,Cost.conj,Cost.add,Cost.read,
      Registry.label_cost,ret,decide_eq_true_eq,on,full,ite_true,Bool.false_eq_true,ite_false] <;> decide

theorem Valid.reference (ok : Valid u z) (ban : Classes.Ban) :
    let v := Hues.reference (z,ban)
    v.1 ≤ N ∧ (∀ i : Fin N, Near.Aggregate.available (snap u) v.1 i.val ↔
      Posts.Permitted u ban i) ∧ v.2 ≤ 32 := by
  obtain ⟨φ,h⟩ := ok
  refine ⟨?_,?_,reference_cost _⟩
  · by_cases ht : ban.2 < N
    · let j : Fin N := ⟨ban.2,ht⟩
      have label := h.label j
      change Registry.label (z,ban.2) = _ at label
      obtain ⟨x,xs,cl⟩ := h.lists (φ j)
      simp only [Hues.reference,Cost.bind,branch,Cost.conj,Bool.and_true,label,Cost.read,
        cl.header,Option.getD_some,Cost.lt,Cost.add,ret,decide_eq_true_eq]
      split
      · cases cl.linked with
        | nil => simp
        | @cons a _ _ _ _ => simp [a.isLt]
      · exact Nat.zero_le _
    · simp [Hues.reference,h.label_outside (not_lt.mp ht),branch,Cost.conj,Cost.bind,ret]
  · intro i
    simp only [Near.Aggregate.available,snap,active_val,color_val,Posts.Permitted]
    by_cases ht : ban.2 < N
    · let j : Fin N := ⟨ban.2,ht⟩
      have label := h.label j
      change Registry.label (z,ban.2) = _ at label
      obtain ⟨x,xs,cl⟩ := h.lists (φ j)
      simp only [Hues.reference,Cost.bind,branch,Cost.conj,Bool.and_true,label,Cost.read,
        cl.header,Option.getD_some,Cost.lt,Cost.add,ret,decide_eq_true_eq]
      cases ban.1
      · simp
      cases cl.linked with
      | nil =>
        have ne : (u.tint i).val ≠ ban.2 := by
          intro e
          have h1 : u.tint i = j := Fin.ext e
          have h2 := (cl.members i).mpr (congrArg φ h1)
          exact List.not_mem_nil h2
        simp [ne]
      | @cons a _ _ _ _ =>
        have eq : u.tint a = j := φ.injective ((cl.members a).mp List.mem_cons_self)
        simp [eq,j]
    · have ne : (u.tint i).val ≠ ban.2 := by omega
      simp [Hues.reference,h.label_outside (not_lt.mp ht),branch,Cost.conj,Cost.bind,ret,ne]

end GMP.Hues
