import GMP.Time.Search.MiniRecord

/-!
# The common table and its preprocessing cost
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

open Finset

def amount (k : ℕ) := limit k * limit k
def price (k : ℕ) := 11 + 4*width k + amount k * (7 + rowPrice k)

structure Kit.Valid (k : ℕ) (t : Kit) : Prop where
  rows : t.1.1 = k
  base : t.1.2 = limit k
  read : ∀ a < limit k, ∀ b < limit k,
    Encoded k a b (Cost.read t.2 (cell (limit k) a b) none).1

theorem price_bound (k : ℕ) :
    (Cost.table record none ((k,limit k),amount k)).2 ≤ 3+amount k*(7+rowPrice k) := by
  rw [table_cost]
  have v : ∑ i ∈ range (amount k), (record ((k,limit k),i)).2 ≤ amount k*rowPrice k := by
    simpa using sum_le_sum (s := range (amount k))
      (g := fun _ => rowPrice k) (fun i _ => (record_spec k (limit k) i).2)
  rw [Nat.mul_add,Nat.mul_comm 7]
  omega

theorem prepare_spec (k : ℕ) : Kit.Valid k (prepare k).1 ∧ (prepare k).2 ≤ price k := by
  have p := price_bound k
  simp only [prepare,Cost.bind,Cost.frame,Cost.mul,radix_eq]
  change Kit.Valid k ((k,limit k),(Cost.table record none ((k,limit k),amount k)).1) ∧
    1 + (3 + 4*width k + (1+(Cost.table record none ((k,limit k),amount k)).2+1)+1)+1 ≤ price k
  refine ⟨⟨rfl,rfl,?_⟩,by unfold price; omega⟩
  intro a ha b hb
  have range : cell (limit k) a b < amount k := cell_lt ha hb
  have r := (record_spec k (limit k) (cell (limit k) a b)).1
  rw [(split_cell hb).1,(split_cell hb).2] at r
  have eq := Cost.table_read record none (k,limit k) (amount k) range
  exact eq.symm ▸ r

end GMP.Search.Mini

