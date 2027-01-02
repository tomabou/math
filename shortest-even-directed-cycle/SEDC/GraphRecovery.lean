import SEDC.Graph
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Recovering the cycle from the shortest length

Try deleting each entry of the adjacency matrix in row-major order.
After any prefix of the scan, every subgraph with the original optimum
still contains all the retained entries of that prefix. In particular,
the final matrix is inclusion-minimal among subgraphs with the target
length. This also clears diagonal entries and handles the case in which
there is no even cycle.
-/

set_option autoImplicit false

namespace SEDC

variable {n : ℕ} {G H K : Graph n} {σ : Equiv.Perm (Fin n)}

def emptyGraph (n : ℕ) : Graph n := fun _ _ => false

/-- The answer is either the empty matrix certifying absence or the exact
edge set of one shortest simple even directed cycle. -/
def Solves (G H : Graph n) : Prop :=
  ((¬∃ σ, EvenCycle G σ) ∧ H = emptyGraph n) ∨
    ∃ σ, EvenCycle G σ ∧ (∀ τ, EvenCycle G τ → σ.support.card ≤ τ.support.card) ∧
      H = cycleEdges σ

theorem EvenCycle.edges_ne_empty (h : EvenCycle G σ) :
    cycleEdges σ ≠ emptyGraph n := by
  obtain ⟨i, hi⟩ := h.1.nonempty_support
  have he : cycleEdges σ i (σ i) = true :=
    cycleEdges_iff.mpr ⟨Equiv.Perm.mem_support.mp hi, rfl⟩
  intro h0
  rw [h0] at he
  contradiction

theorem Solves.empty_iff (h : Solves G H) :
    H = emptyGraph n ↔ ¬∃ σ, EvenCycle G σ := by
  rcases h with ⟨hn, he⟩ | ⟨σ, hc, _, he⟩
  · exact iff_of_true he hn
  · exact iff_of_false (fun h0 => hc.edges_ne_empty (he.symm.trans h0))
      (fun hn => hn ⟨σ, hc⟩)

def Subgraph (H G : Graph n) : Prop := ∀ i j, H i j = true → G i j = true

theorem Subgraph.trans (h : Subgraph K H) (h' : Subgraph H G) : Subgraph K G :=
  fun i j he => h' i j (h i j he)

theorem Subgraph.antisymm (h : Subgraph H G) (h' : Subgraph G H) : H = G := by
  funext i j
  exact Bool.eq_iff_iff.mpr ⟨h i j, h' i j⟩

theorem Subgraph.length_le (h : Subgraph H G) : shortestLength G ≤ shortestLength H :=
  shortestLength_antitone h

theorem Allowed.subgraph (h : Allowed G σ) : Subgraph (cycleEdges σ) G := by
  intro i j he
  obtain ⟨hi, rfl⟩ := cycleEdges_iff.mp he
  exact h i hi

theorem EvenCycle.own_edges (h : EvenCycle G σ) : EvenCycle (cycleEdges σ) σ :=
  ⟨h.1, h.2.1, fun _ hi => cycleEdges_iff.mpr ⟨hi, rfl⟩⟩

/-- Row-major numbering of all ordered vertex pairs. -/
def arcNumber (i j : Fin n) : ℕ := (finProdFinEquiv (i, j)).val

theorem arcNumber_lt (i j : Fin n) : arcNumber i j < n * n :=
  (finProdFinEquiv (i, j)).isLt

theorem arcNumber_inj {i j a b : Fin n} :
    arcNumber i j = arcNumber a b ↔ i = a ∧ j = b := by
  simp only [arcNumber, Fin.val_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

def eraseEdgeAt (G : Graph n) (k : ℕ) : Graph n :=
  fun i j => if arcNumber i j = k then false else G i j

@[simp] theorem eraseEdgeAt_iff {k : ℕ} {i j : Fin n} :
    eraseEdgeAt G k i j = true ↔ arcNumber i j ≠ k ∧ G i j = true := by
  by_cases h : arcNumber i j = k <;> simp [eraseEdgeAt, h]

theorem eraseEdgeAt_subgraph (G : Graph n) (k : ℕ) : Subgraph (eraseEdgeAt G k) G :=
  fun _ _ he => (eraseEdgeAt_iff.mp he).2

theorem Subgraph.eraseEdgeAt (h : Subgraph H G) {i j : Fin n} (hne : H i j ≠ true) :
    Subgraph H (SEDC.eraseEdgeAt G (arcNumber i j)) := by
  intro a b hab
  refine eraseEdgeAt_iff.mpr ⟨?_, h a b hab⟩
  intro he
  obtain ⟨rfl, rfl⟩ := arcNumber_inj.mp he
  exact hne hab

def recoverStep (oracle : Graph n → ℕ) (target k : ℕ) (G : Graph n) : Graph n :=
  let H := eraseEdgeAt G k
  if oracle H = target then H else G

def recoverSteps (oracle : Graph n → ℕ) (G : Graph n) : ℕ → Graph n
  | 0 => G
  | k + 1 => recoverStep oracle (oracle G) k (recoverSteps oracle G k)

/-- A single pass through the matrix, given a routine for the length. -/
def recover (oracle : Graph n → ℕ) (G : Graph n) : Graph n :=
  recoverSteps oracle G (n * n)

theorem recoverStep_subgraph (oracle : Graph n → ℕ) (target k : ℕ) (G : Graph n) :
    Subgraph (recoverStep oracle target k G) G := by
  simp only [recoverStep]
  split
  · exact eraseEdgeAt_subgraph _ _
  · exact fun _ _ he => he

theorem recoverSteps_subgraph (oracle : Graph n → ℕ) (G : Graph n) (k : ℕ) :
    Subgraph (recoverSteps oracle G k) G := by
  induction k with
  | zero => exact fun _ _ he => he
  | succ k ih => exact (recoverStep_subgraph oracle (oracle G) k _).trans ih

theorem recoverSteps_length (oracle : Graph n → ℕ) (G : Graph n) (k : ℕ) :
    oracle (recoverSteps oracle G k) = oracle G := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [recoverSteps, recoverStep]
    split
    · assumption
    · exact ih

/-- No subgraph realizing the target can omit an entry already tested
and retained. This is an invariant, including when the target is n + 1. -/
theorem recoverSteps_necessary (G : Graph n) (k : ℕ)
    (sub : Subgraph H (recoverSteps shortestLength G k))
    (le : shortestLength H ≤ shortestLength G)
    (i j : Fin n) (tested : arcNumber i j < k)
    (he : recoverSteps shortestLength G k i j = true) :
    H i j = true := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ tested)
  | succ k ih =>
    let A := recoverSteps shortestLength G k
    have hs : Subgraph (recoverSteps shortestLength G (k+1)) A :=
      recoverStep_subgraph shortestLength (shortestLength G) k A
    have sub' := sub.trans hs
    rcases (Nat.le_of_lt_succ tested).lt_or_eq with hlt | hk
    · exact ih sub' hlt (hs _ _ he)
    by_contra hne
    have hdel : Subgraph H (eraseEdgeAt A k) := by
      rw [← hk]
      exact sub'.eraseEdgeAt hne
    have hA : shortestLength A = shortestLength G :=
      recoverSteps_length shortestLength G k
    have heq : shortestLength (eraseEdgeAt A k) = shortestLength G :=
      le_antisymm (hdel.length_le.trans le)
        (hA.ge.trans (eraseEdgeAt_subgraph A k).length_le)
    change recoverStep shortestLength (shortestLength G) k A i j = true at he
    simp [recoverStep, heq, hk] at he

theorem recover_minimal (sub : Subgraph H (recover shortestLength G))
    (le : shortestLength H ≤ shortestLength G) : recover shortestLength G = H := by
  apply Subgraph.antisymm _ sub
  intro i j he
  exact recoverSteps_necessary G (n*n) sub le i j (arcNumber_lt _ _) he

theorem recover_eq_empty (h : shortestLength G = n + 1) :
    recover shortestLength G = emptyGraph n := by
  apply recover_minimal
  · intro i j he
    contradiction
  · rw [h]
    exact shortestLength_le_sentinel _

theorem recover_eq_cycle (h : shortestLength G < n + 1) :
    ∃ σ, EvenCycle G σ ∧ σ.support.card = shortestLength G ∧
      recover shortestLength G = cycleEdges σ := by
  have hlen : shortestLength (recover shortestLength G) = shortestLength G :=
    recoverSteps_length shortestLength G (n*n)
  obtain ⟨σ, hc, he⟩ := exists_shortestCycle (hlen.trans_lt h)
  have he' := he.trans hlen
  refine ⟨σ, hc.mono (recoverSteps_subgraph shortestLength G (n*n)), he', ?_⟩
  exact recover_minimal hc.2.2.subgraph ((shortestLength_le hc.own_edges).trans he'.le)

theorem recover_solves (G : Graph n) : Solves G (recover shortestLength G) := by
  rcases (shortestLength_le_sentinel G).eq_or_lt with h | h
  · exact Or.inl ⟨(shortestLength_eq_sentinel_iff G).mp h, recover_eq_empty h⟩
  obtain ⟨σ, hc, he, hrec⟩ := recover_eq_cycle h
  exact Or.inr ⟨σ, hc, fun _ hτ => he.le.trans (shortestLength_le hτ), hrec⟩

end SEDC
