import GMP.Bounded.Place

/-!
# The update rule and its observable events

A rejected update observes only the size test and its guard. For an
accepted update all stores are legal. The trace does not reveal
whether the key was already present.
-/

namespace GMP.Execution.Bounded

open GMP.Cost GMP.Structures.Raw ScalarTrace

def updateEvents (n i : ℕ) : List Event :=
  .compare :: .guard :: (if i < n then placeEvents else [])

variable (F : Type) [Field F] [DecidableEq F] {s : Sparse} {a : Backing}

theorem update_domain (h : s.Models a) (i v : ℕ) :
    (update F).Defined (a,i,v) := by
  refine ⟨trivial,?_⟩
  change if decide (i < a.1) then (place F).Defined (a.2,i,v) else True
  simp only [h.1,decide_eq_true_eq]
  split
  · exact place_domain F h.2.1 ‹_› v
  · trivial

theorem update_run (h : s.Models a) (i v : ℕ) :
    let u := (update F).eval (a,i,v)
    Sparse.Models (Table.write (s,i,v)).1 u.1 ∧ u.2 = updateEvents s.size i := by
  simp only [update,Code.eval,ScalarTerm.eval,ReadView.run,Transfer.run,place_run,
    Index.run,op,pureVal,choose,carry,h.1,decide_eq_true_eq,updateEvents,Table.write]
  by_cases hi : i < s.size
  · simp only [hi,ite_true]
    refine ⟨⟨rfl,h.2.1.store_valid hi v,?_⟩,rfl⟩
    intro j
    rw [h.2.1.store_value hi v j,Sparse.changed_value,h.2.2 j]
    simp only [hi,and_true]
  · simp only [hi,ite_false]
    exact ⟨h,rfl⟩

end GMP.Execution.Bounded
