import FastLDMI.Window.Batched.Cost
import FastLDMI.Arms.Dag.Publish
import FastLDMI.OrderTape.Number

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM MM.Schur TimeSplit
noncomputable section
namespace Batched
variable {K : Type} [Field K] {n p m b : ℕ} {d : MM.Bank}
  {s k r H : ℕ} {Z : Zones k p} {ε C : ℝ} {u N : ℕ}
open Arms.Dag
variable {V : Type} [DecidableEq V] {j i : V}

/-! # Ordered families of supported rank-one updates -/

structure Line (V K : Type) where
  src : V → K
  row : V → K
  zone : Finset V

variable {a b₀ : Line V K} {l r₀ : List (Line V K)}

def Refines (a b : Line V K) :=
  ∀ i j, i ∈ a.zone → j ∈ a.zone → (i ∈ b.zone ↔ j ∈ b.zone)

def contribution (l : List (Line V K)) (i j : V) :=
  (l.map fun a => a.src i * a.row j).sum

def hits (l : List (Line V K)) (j : V) :=
  l.filter fun a => decide (j ∈ a.zone)

def count (l : List (Line V K)) (j : V) := (hits l j).length

structure Regular (l : List (Line V K)) (H : ℕ) : Prop where
  ordered : l.Pairwise (fun a b => Refines b a)
  supported : ∀ a ∈ l, ∀ j, a.row j ≠ 0 → j ∈ a.zone
  bounded : ∀ j, count l j ≤ H

theorem count_cons (a : Line V K) (l : List (Line V K)) (j : V) :
    count (a::l) j = count l j + if j ∈ a.zone then 1 else 0 := by
  by_cases u : j ∈ a.zone <;> simp [count,hits,u]

theorem count_append (l r : List (Line V K)) (j : V) :
    count (l ++ r) j = count l j + count r j := by
  simp [count,hits]

theorem count_reverse (l : List (Line V K)) (j : V) :
    count l.reverse j = count l j := by simp [count,hits]

omit [DecidableEq V] in
theorem contribution_append (l r : List (Line V K)) (i j : V) :
    contribution (l ++ r) i j = contribution l i j + contribution r i j := by
  simp [contribution]

omit [DecidableEq V] in
theorem contribution_reverse (l : List (Line V K)) (i j : V) :
    contribution l.reverse i j = contribution l i j := by simp [contribution]

omit [DecidableEq V] in
theorem contribution_eq (l : List (Line V K)) (i j : V) :
    contribution l i j = ∑ t, (l.get t).src i * (l.get t).row j := by
  unfold contribution
  conv => lhs;rw [← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

theorem count_eq (l : List (Line V K)) (j : V) :
    count l j = ∑ t : Fin l.length, if j ∈ (l.get t).zone then 1 else 0 := by
  have v : count l j = (l.map fun a => if j ∈ a.zone then 1 else 0).sum := by
    induction l with
    | nil => simp [count,hits]
    | cons a l ih => rw [count_cons,ih,List.map_cons,List.sum_cons,Nat.add_comm]
  rw [v]
  conv => lhs;rw [← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

end Batched

end
end FastLDMI.Gliding
