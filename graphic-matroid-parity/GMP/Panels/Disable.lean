import GMP.Panels.Deny

/-!
# Disabling a whole selected slot

A direct position or source has just one identifier. For a shell
we disable every sibling, including earlier rejected units. The
static lists can be reused for the remaining positions.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n : ℕ} (q : Directory S)

def disable (z : Ticket S × ℕ) : Run (Ticket S) :=
  Cost.bind (Cost.read z.1.1.1.1 z.2 Meta.blank) fun m =>
  branch (Cost.lt m.kind 3)
    (fun _ => ban q z)
    (fun _ =>
      Cost.bind (Cost.mod z.2 2) fun shift =>
      deny q (z.1,m.zeroId,shift))

theorem disable_checked : Checked Bit (disable q) := by
  certify_cost [ban_checked q,deny_checked q]

variable {q} {u v : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b c : Book} {x : Fin n} {xs : List (Fin n)}
  {X : Finset (Fin n)}

def orbit (b : Book) (x : Fin n) (xs : List (Fin n)) : Finset (Fin n) :=
  if (b.info x.val).kind < 3 then {x} else xs.toFinset

def disableCost (b : Book) (x : Fin n) := 15*b.sizeOfList x.val + 15

theorem disable_direct (q : Directory S) (s : Desk S) (simple : b.simple x.val) :
    let t := ban q ((b,s),x.val)
    disable q ((b,s),x.val) = (t.1,t.2+4) := by
  unfold Book.simple Book.info Meta.readAt at simple
  simp only [disable,Cost.bind,Cost.read,branch,Cost.lt,simple,decide_true,ite_true,
    Prod.mk.injEq,true_and]
  omega

theorem disable_shell (q : Directory S) (s : Desk S) (shell : ¬ b.simple x.val) :
    let t := deny q ((b,s),b.key x.val,x.val%2)
    disable q ((b,s),x.val) = (t.1,t.2+6) := by
  unfold Book.simple Book.info Meta.readAt at shell
  simp only [disable,Cost.bind,Cost.read,branch,Cost.lt,shell,decide_false,Bool.false_eq_true,
    ite_false,Cost.mod,Book.key,Book.info,Meta.readAt,Prod.mk.injEq,true_and]
  omega

theorem disable_spec (fit : Fits C u s) (loc : Located C b)
    (listed : ¬ b.simple x.val → b.Lists x xs) :
    RemovedAll C u (b,s) (orbit b x xs) (disable q ((b,s),x.val)) (disableCost b x) := by
  by_cases small : b.simple x.val
  · obtain ⟨v,good,r,pay⟩ := ban_spec fit loc x
    rw [disable_direct q s small]
    unfold Book.simple at small
    simp only [RemovedAll,orbit,small,ite_true,disableCost,Book.sizeOfList]
    exact ⟨v,good,r,by omega⟩
  have ls : Bucket b (b.key x.val) (x.val%2) xs :=
    ⟨(listed small).length,(listed small).listed⟩
  obtain ⟨v,good,r,pay⟩ := ls.deny fit loc
  rw [disable_shell q s small]
  dsimp only at pay
  have len := (listed small).length
  unfold Book.simple at small
  simp only [RemovedAll,orbit,small,ite_false,disableCost,Book.sizeOfList,len]
  exact ⟨v,good,r,by omega⟩

namespace Restricted

theorem info (h : Restricted u v b c X) (x : ℕ) : c.info x = b.info x := by
  simp only [Book.info,h.layout]

theorem lists (h : Restricted u v b c X) (hs : ¬ b.simple x.val → b.Lists x xs) :
    ¬ c.simple x.val → c.Lists x xs := by
  intro no
  rw [Book.simple,h.info] at no
  obtain ⟨l,a⟩ := hs no
  refine ⟨?_,?_⟩
  · simp only [Book.count,Book.first,Book.key,h.info,h.layout]
    exact l
  · intro j k eq
    simp only [Book.first,Book.key,h.info,h.layout,item,h.siblings]
    exact a j k eq

theorem orbit (h : Restricted u v b c X) (x : Fin n) (xs : List (Fin n)) :
    Commit.orbit c x xs = Commit.orbit b x xs := by simp only [Commit.orbit,h.info]

theorem cost (h : Restricted u v b c X) (x : Fin n) :
    disableCost c x = disableCost b x := by
  simp only [disableCost,Book.sizeOfList,Book.count,Book.first,Book.key,h.info,h.layout]

end Restricted

end GMP.Panels.Commit
