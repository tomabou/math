import BDWatch
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Score by scalar tests on ordered tuples

The right side of `score_eq` contains no enumeration of order embeddings.
It ranges over every tuple, tests order by comparing pairs of indices, and
evaluates an integer polynomial on the indicated entries. Its outer list of
polynomials and all tuple lengths are fixed before the input dimensions.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
open scoped Classical
variable {F : Type} [Field F] {d n k : ℕ}

/-- A scalar test. Orderedness is checked separately. -/
def nonzero (t : Test d) (D : Data d n F) (f : Fin t.arity → Fin n) : ℕ :=
  if onData (D ∘ push f) t.poly ≠ 0 then 1 else 0

def contribution (t : Test d) (D : Data d n F) (f : Fin t.arity → Fin n) : ℕ :=
  if StrictMono f then nonzero t D f else 0

def tally (t : Test d) (D : Data d n F) : ℕ :=
  ∑ f : Fin t.arity → Fin n, contribution t D f

lemma tally_eq (t : Test d) (D : Data d n F) :
    tally t D = ∑ e : Inc t.arity n, if t.Lit D e then 1 else 0 := by
  unfold tally contribution
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f h => OrderEmbedding.ofStrictMono f (Finset.mem_filter.mp h).2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb eq
    exact congrArg (fun e : Inc t.arity n => (e : Fin t.arity → Fin n)) eq
  · intro e _
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.strictMono⟩, RelEmbedding.ext (fun _ => rfl)⟩
  · intro f h
    by_cases e : onData (D ∘ push f) t.poly = 0 <;> simp [nonzero,Test.Lit,pull,e]

theorem score_eq (s : Budget d) (D : Data d n F) :
    score s D = ∑ t ∈ s.2, tally t D := by
  have e : score s D = ∑ a : Watch s n, if a.lit D then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [score,marks]
  rw [e, Fintype.sum_sigma, ← Finset.sum_coe_sort s.2]
  refine Finset.sum_congr rfl ?_
  intro t _
  simpa only [Watch.lit] using (tally_eq t.val D).symm

theorem sum_tuples_zero (P : (Fin 0 → Fin n) → ℕ) :
    ∑ f, P f = P Fin.elim0 := by
  rw [Fintype.sum_unique]
  exact congrArg P (Subsingleton.elim _ _)

theorem sum_tuples_succ (P : (Fin (k+1) → Fin n) → ℕ) :
    ∑ f, P f = ∑ i : Fin n, ∑ q : Fin k → Fin n, P (Fin.cons i q) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Fin n))
    _ _ (fun _ => rfl)).symm

end BoundedRank.WS
