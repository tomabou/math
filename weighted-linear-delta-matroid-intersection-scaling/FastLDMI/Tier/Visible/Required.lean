import FastLDMI.Tier.Visible.Scan

/-! # Agreement on each principal restriction and its physical readout rows -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Visible
open Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


open Tier.Trial (restricted ticket descendants)

section
omit [Fintype V]
variable {x₀ : Fin m ⊕ Fin (k+k) → K}

omit [Field K] in
theorem top_or_probe (α : Fin k) (i : Fin m ⊕ Fin (k+k))
    (u : Trial.active (· ∈ restricted e (F α) D) (ticket F α) i) :
    Trial.top F D (finSumFinEquiv i) ∨ i = inr (right α) := by
  simp only [Trial.top,Trial.marks,Equiv.symm_apply_apply,decide_eq_true_eq]
  cases i with
  | inl i =>
    have h := (Trial.mem_restricted ..).mp u
    exact .inl (by simpa using h.1)
  | inr i =>
    change i ∈ ticket F α at u
    rw [Trial.ticket_eq,mem_insert] at u
    rcases u with rfl|h
    · exact .inr rfl
    exact .inl (by simpa using Trial.subset _ _ h)

theorem Ready.principal (z : Ready t e D F 0 G L) (α : Fin k) :
    Trial.EqualOn (Trial.active (· ∈ restricted e (F α) D) (ticket F α))
      (Pending.decode G) (Pending.decode L) := by
  intro i j hi hj
  obtain a|rfl := top_or_probe α i hi
  · exact z.visible _ _ (.inl a)
  obtain b|rfl := top_or_probe α j hj
  · exact z.visible _ _ (.inr (.inl b))
  exact ((Pending.decode_alt z.approx).diag _).trans ((Pending.decode_alt z.full).diag _).symm

theorem Ready.lines (z : Ready t e D F 0 G L) (h : Trial.Lines e F L D) :
    Trial.Lines e F G D := fun α => (z.principal α).line (fun _ u => u) (h α)

theorem Ready.physical (z : Ready t e D F 0 G L) (α : Fin k)
    (p : Supp ((restricted e (F α) D).disjSum (ticket F α)) x₀)
    (c : Trial.region e (F α) i) :
    (Pending.decode G *ᵥ x₀) (inl i) = (Pending.decode L *ᵥ x₀) (inl i) := by
  unfold mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ (restricted e (F α) D).disjSum (ticket F α)
  · have u : Trial.active (· ∈ restricted e (F α) D) (ticket F α) j := by
      cases j <;> simpa [Trial.active] using h
    have v : sight t e D F 0 (finSumFinEquiv (inl i)) (finSumFinEquiv j) := by
      obtain b|rfl := top_or_probe α j u
      · exact .inr (.inl b)
      exact .inr (.inr (.inl ⟨α,rfl,.inl (Nat.zero_le _),e.symm i,c,
        by rw [port,e.apply_symm_apply]; rfl⟩))
    exact congrArg (· * x₀ j) (z.visible _ _ v)
  simp [p j h]

theorem Ready.answers (z : Ready t e D F 0 G L) {W : Rect K k m}
    (a : Trial.Answers e F G D W) : Trial.Answers e F L D W := by
  intro α
  obtain ⟨x,d,g,h⟩ := a α
  refine ⟨x,((z.principal α).kernel (fun _ c => c)).mp d,g,h.trans ?_⟩
  ext i
  by_cases c : Trial.region e (F α) i
  · simp only [Trial.read,if_pos c,readout,z.physical α d.1 c]
  simp [Trial.read,c]

end

end
end FastLDMI.Tier.Visible
