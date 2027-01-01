import FastLDMI.Audit.TrimRows.Loop

/-! The list of search inputs follows the source receipts in order. A final advance may be followed by immediate termination and therefore have no consumer. The cost inequality charges that advance as well. -/

namespace FastLDMI.Audit.TrimRows
open LDMI Blocking MM
open scoped Matrix
noncomputable section

variable {T I K A : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I]
    [Field K] [DecidableEq K]

open FixedFrames

omit [Fintype T] [Fintype I] [DecidableEq K] in
theorem one_paid (c : Device T I) (M : Table T I K) (s : Finset T)
    (r : Result (Fixed.Answer T I)) (h : work c.tt c.ii ≤ r.cost) :
    Paid c M ⟨r,[(M,s)],[]⟩ := by
  exact ⟨⟨[],rfl⟩,by simp,by simpa [debits] using h⟩

omit [Fintype T] [Fintype I] [DecidableEq K] in
theorem more_paid (c : Device T I) (M : Table T I K) (s : Finset T)
    (q : Result (Table T I K)) (z : Log T I K) (r : Result (Fixed.Answer T I))
    (w : work c.tt c.ii + q.cost + z.out.cost ≤ r.cost) (p : Filled q)
    (h : Paid c q.value z) :
    Paid c M ⟨r,(M,s)::z.inputs,q::z.receipts⟩ := by
  obtain ⟨⟨l,e⟩,a,b⟩ := h
  refine ⟨⟨l,congrArg (List.cons M) e⟩,?_,?_⟩
  · intro x u
    rcases List.mem_cons.mp u with rfl|n
    · exact p
    · exact a x n
  · simp only [debits,List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul] at b ⊢
    omega

theorem loop_paid (c : Device T I) (n : ℕ) (M : Table T I K) (s : Finset T) (cap : ℕ) :
    Paid c M (loop c n M s cap) := by
  induction n generalizing M s cap with
  | zero => exact empty_paid _ _ _
  | succ n ih =>
    rw [loop]
    split
    · exact empty_paid _ _ _
    · have b := search_paid c M s cap
      dsimp only
      cases h : (search c M s cap).value with
      | none =>
        apply one_paid
        exact b.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
      | some a =>
        let u := Fixed.advanceState c.g c.tt c.ii M s a
        let z := loop c n u.value.1 u.value.2 (cap-a.p.gains)
        apply more_paid
        · exact (Nat.add_le_add_right (Nat.add_le_add_right b u.cost) z.out.cost).trans
            ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        · exact advance_filled c M s a
        · exact ih _ _ _

end
end FastLDMI.Audit.TrimRows
