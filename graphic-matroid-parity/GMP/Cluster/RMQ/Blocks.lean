import GMP.Cluster.RMQ.Row

/-!
# The row-by-row invariant of the sparse table
-/

namespace GMP.Cluster.RMQ

open GMP.Cost GMP.Reduction.ArrayCode

def phase (K j : ℕ) : Plan := (K,2^j,2^(j+1),offset K j,offset K (j+1))

def combined (K j x : ℕ) (a : Rows) :=
  (best (cell a (offset K j+x)) (cell a (offset K j+(x+2^j)))).1

structure Partial (K : ℕ) (g w : ℕ → ℕ) (j b : ℕ) (a : Rows) : Prop where
  space : offset K (j+1)+K < a.size
  done : Built K g w a j
  row : Level K g w a (j+1) b

variable {K j b x i : ℕ} {g w : ℕ → ℕ} {a : Rows}

theorem offset_succ (K j : ℕ) : offset K (j+1) = offset K j+(K+1) := Nat.succ_mul _ _

theorem offset_mono (K : ℕ) (le : i ≤ j) : offset K i ≤ offset K j :=
  Nat.mul_le_mul_right _ le

theorem plan_eq (K j : ℕ) : plan K j (2^j) = (phase K j,8) := by
  simp only [plan,Cost.bind,Cost.mul,Cost.add,ret,phase,offset_succ,pow_succ']
  rfl

theorem Built.double (h : Built K g w a j) (hx : Valid K x) (fit : x+2^(j+1) ≤ K+1) :
    Minimum K g w x (x+2^(j+1)) (combined K j x a) := by
  have width : x+2^(j+1) = x+2^j+2^j := by rw [pow_succ']; omega
  have pos : 0 < 2^j := by positivity
  have low := hx.1
  have l := h j le_rfl x hx (by omega)
  have r := h j le_rfl (x+2^j) ⟨by omega,by omega⟩ (by omega)
  rw [width]
  exact l.combine r (by omega) le_rfl (by omega)

theorem Partial.extend (h : Partial K g w j b a) (lt : b < K)
    (_fit : b+2^(j+1) ≤ K) :
    Partial K g w j (b+1) (a.setIfInBounds (offset K (j+1)+(b+1)) (combined K j (b+1) a)) := by
  have room : offset K (j+1)+(b+1) < a.size := (Nat.add_le_add_left lt _).trans_lt h.space
  refine ⟨by rw [Array.size_setIfInBounds]; exact h.space,?_,?_⟩
  · intro i le x hx ready
    have bound := hx.2
    have before := offset_mono K le
    have next := offset_succ K j
    rw [cell_write _ room,ite_eq_right (by omega)]
    exact h.done i le x hx ready
  intro x hx ready
  rw [cell_write _ room]
  rcases hx.2.eq_or_lt with eq|earlier
  · subst x
    rw [ite_eq_left rfl]
    exact h.done.double ⟨hx.1,lt⟩ (by omega)
  rw [ite_eq_right (by omega)]
  exact h.row x ⟨hx.1,Nat.le_of_lt_succ earlier⟩ ready

theorem Partial.skip (h : Partial K g w j b a) (large : ¬ b+2^(j+1) ≤ K) :
    Partial K g w j (b+1) a := by
  refine ⟨h.space,h.done,?_⟩
  intro x hx fit
  exact h.row x ⟨hx.1,by omega⟩ fit

theorem best_cost (l r : Interval) : (best l r).2 = 2 := by
  simp only [best,branchCost,Cost.le,ret,ite_self]

theorem Partial.step (h : Partial K g w j b a) (lt : b < K) :
    Partial K g w j (b+1) (merge (phase K j) b a).1 ∧
      (merge (phase K j) b a).2 ≤ 20 := by
  by_cases fit : b+2^(j+1) ≤ K
  · simp only [merge,phase,Cost.bind,Cost.add,branch,Cost.le,fit,decide_true,ite_true,
      Cost.write,read_eq,best_cost,show offset K j + (b+1) + 2^j =
        offset K j + (b+1 + 2^j) from Nat.add_assoc ..]
    exact ⟨h.extend lt fit,le_rfl⟩
  simp only [merge,phase,Cost.bind,Cost.add,branch,Cost.le,fit,decide_false,
    Bool.false_eq_true,ite_false,ret]
  exact ⟨h.skip fit,by decide⟩

end GMP.Cluster.RMQ
