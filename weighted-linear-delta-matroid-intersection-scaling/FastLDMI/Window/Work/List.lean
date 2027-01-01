import FastLDMI.Window.Work.Tape

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

namespace Tape.Correct
variable {r : Tape V} (v : r.Correct p s)
include v

omit [Field K] in
theorem bounded : r.log.length ≤ Fintype.card V := by
  rw [← List.toFinset_card_of_nodup v.nodup]
  exact card_le_univ _

omit [Field K] in
theorem upper (i : V) : (r.lookup p i).length ≤ Fintype.card V :=
  (v.sub i).length_le.trans v.bounded

theorem extend [DecidableEq K] (u : s.Valid M) (z : s.stamp i = 0) :
    (r.push p i).value.Correct p (s.commit D i) := by
  have d (j) (m : j ∈ r.log) : j ≠ i := fun w => z.not_gt ((v.mem i).mp (w ▸ m))
  have a (j) (m : j ∈ r.log) : (s.commit D i).stamp j = s.stamp j := by
    simp [State.commit,d _ m]
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases e : j = i
    · simp [e,push,State.commit]
    simp [push,e,State.commit,v.mem]
  · rw [Tape.push,List.pairwise_cons]
    refine ⟨fun j h => ?_,v.order.imp_of_mem ?_⟩
    · rw [a _ h,State.commit]
      simp only [if_pos rfl]
      exact Nat.lt_succ_of_le (u.book.bound (some j))
    intro j k x y
    rw [a j x,a k y]
    exact id
  intro x
  by_cases k : x = forward p i <;> simp [Tape.push,k,v.index]

end Tape.Correct

end
end FastLDMI.Gliding
