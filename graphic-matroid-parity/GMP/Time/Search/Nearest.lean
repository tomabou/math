import GMP.Time.Search.NewPort

/-!
# Exact immediate parents in the appended forest

A previously installed link is still minimal. For a newly covered
root there is just one possible parent, the wall at this operation.
The creation indices are strictly increasing along inclusion.
-/

namespace GMP.Search.Cuts.Family

open GMP.Graphic UMP.HI

variable {V : Type} [DecidableEq V] [Fintype V] {t w : State V Bit} {f : Family V}
  {p : Token V} {x z b : V} {xs : List V} {i j : ℕ} {v : Wall V}
  (a : Sound f t) (u : Transfer t w b xs) (eq : v.members = region w b)
include a u eq

theorem add_below (on : (f.add b xs v).active p)
    (e : (f.add b xs v).parent p = some i) :
    i < (f.add b xs v).size ∧ (f.add b xs v).above p i := by
  rcases active_out on with old|rfl
  · rw [above,old_support old]
    by_cases hit : f.Hit b xs p
    · rw [parents_hit old hit] at e
      cases Option.some.inj e
      rw [new_row,eq]
      exact ⟨Nat.lt_succ_self _,(from_hit a u hit).2.2,old_ne old⟩
    rw [parents_out old hit] at e
    obtain ⟨lt,sub,ne⟩ := a.below _ old _ e
    rw [old_row lt]
    exact ⟨Nat.lt_succ_of_lt lt,sub,ne⟩
  rw [new_parent] at e
  contradiction

omit eq in
theorem parent_fixed (on : f.active p) (e : f.parent p = some i) (v : Wall V) :
    (f.add b xs v).parent p = some i := by
  have no : ¬f.Hit b xs p := fun h => Option.some_ne_none _
    (e.symm.trans (from_hit a u h).2.1)
  rw [parents_out on no,e]

theorem add_least (on : (f.add b xs v).active p)
    (hi : i < (f.add b xs v).size) (cover : (f.add b xs v).above p i) :
    ∃ j, (f.add b xs v).parent p = some j ∧
      ((f.add b xs v).row j).members ⊆ ((f.add b xs v).row i).members := by
  obtain ⟨sub,ne⟩ := cover
  rcases active_out on with old|rfl
  · rw [old_support old] at sub
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with past|rfl
    · rw [old_row past] at sub
      obtain ⟨j,link,inc⟩ := a.least _ old _ past ⟨sub,ne⟩
      have lt := (a.below _ old _ link).1
      refine ⟨j,parent_fixed a u old link _,?_⟩
      rw [old_row lt,old_row past]
      exact inc
    rw [new_row,eq] at sub
    cases e : f.parent p with
    | none =>
      exact ⟨_,parents_hit old (to_hit a u old e sub) v,Finset.Subset.refl _⟩
    | some j =>
      obtain ⟨lt,inc,_⟩ := a.below _ old _ e
      obtain ⟨x,hx⟩ := a.nonempty old
      refine ⟨j,parent_fixed a u old e _,?_⟩
      rw [old_row lt,new_row,eq]
      exact u.newAt a j lt (inc hx) (sub hx)
  have lt : i < f.size := (Nat.lt_succ_iff_lt_or_eq.mp hi).resolve_right
    (fun e => ne (congrArg Token.wall e.symm))
  rw [support,new_row,eq,old_row lt] at sub
  exact (u.larger a _ lt sub).elim

theorem add_order (hi : i < (f.add b xs v).size) (hj : j < (f.add b xs v).size)
    (ne : i ≠ j)
    (sub : ((f.add b xs v).row i).members ⊆ ((f.add b xs v).row j).members) :
    i < j := by
  change i < f.size+1 at hi
  change j < f.size+1 at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with pj|rfl
  · rw [old_row pj] at sub
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with pi|rfl
    · rw [old_row pi] at sub
      exact a.order i pi j pj ne sub
    rw [new_row,eq] at sub
    exact (u.larger a _ pj sub).elim
  omega

end GMP.Search.Cuts.Family
