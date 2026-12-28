import GMP.Time.Search.CliffHop

/-!
# Greedy binary decomposition stops at the first branching vertex
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

namespace Strip

def blocked (p : Strip) (i h : ℕ) :=
  ∀ n ≥ i+2^h, n < p.length → (p.score i).1 < (p.score n).1

theorem start (p : Strip) (i : ℕ) : p.blocked i p.columns := by
  intro n a v
  have := p.cap
  omega

variable {p : Strip} {i h : ℕ}

theorem step_mono (p : Strip) (i h : ℕ) : i ≤ p.next i h := by
  unfold next
  split
  · exact Nat.le_add_right ..
  exact le_rfl

theorem step_score (p : Strip) (i h : ℕ) : (p.score i).1 = (p.score (p.next i h)).1 := by
  unfold next
  split
  · rename_i q
    exact q.2
  rfl

theorem blocked.step (q : p.blocked i (h+1)) : p.blocked (p.next i h) h := by
  unfold next
  intro n a v
  by_cases ok : i+2^h < p.length ∧ (p.score i).1 = (p.score (i+2^h)).1
  · rw [ite_eq_left ok] at a ⊢
    rw [← ok.2]
    apply q _ _ v
    rw [pow_succ]
    omega
  rw [ite_eq_right ok] at a ⊢
  have e := p.mono _ _ (Nat.le_add_right i (2^h))
  have le := p.mono _ _ a
  exact lt_of_le_of_ne (e.trans le) (fun eq => ok ⟨a.trans_lt v,le_antisymm e (le.trans eq.ge)⟩)

theorem blocked.finish (q : p.blocked i 0) (a : i+1 < p.length) :
    (p.score i).1 < (p.score (i+1)).1 := q _ le_rfl a

end Strip

end GMP.Search.Cliff

