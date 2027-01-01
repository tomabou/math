import FastLDMI.Blocking.Pipe.Scalar.ClimbScan

/-! Cost of a single reservation. Only indices in the current search mask need delayed scalar reads. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

def SortedRows (o : Arms.Dag.Order I) := (highToLow o).Pairwise (· > ·)

theorem numeric_sorted (n : ℕ) : SortedRows (numericOrder n) := by
  unfold SortedRows highToLow
  rw [List.pairwise_reverse]
  change (List.finRange n).Pairwise (· < ·)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.pairwise_cons,List.pairwise_map]
    exact ⟨by intro j h;obtain ⟨i,_,rfl⟩ := List.mem_map.mp h;exact Fin.succ_pos _, 
      ih.imp (fun e => Fin.succ_lt_succ_iff.mpr e)⟩

theorem pathRun_value (s : SortedRows o) (t : Tri A) (q : U ⊆ L \ S) :
    Path A S U x (pathRun o δ A U x).value := by
  simp only [pathRun,invoke_value]
  refine downward_value t q _ s (fun i _ _ => ?_) (fun _ _ j _ => ?_)
  · exact List.mem_reverse.mpr (o.axis.contains _)
  exact List.mem_reverse.mpr (o.axis.contains _)

theorem downward_cost (δ : ℕ) (x : I → K) (A : I → I → K) (U Z : Finset I)
    (xs : List I) :
    (downward δ A U Z xs x).cost ≤ 4+xs.length*50+
      (xs.filter (fun i => decide (i ∈ U))).length*(25*(δ+1)) := by
  induction xs generalizing x with
  | nil => simp only [downward];scalar_charges
  | cons i xs ih =>
    have h := probe_cost δ x i
    have s := ih x
    have t := ih (A i)
    by_cases p : i ∈ U
    · simp [downward,p,Nat.add_mul]
      split <;> scalar_charges
    simp [downward,p];scalar_charges

theorem pathRun_cost (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K)
    (U : Finset I) (x : I → K) :
    (pathRun o δ A U x).cost ≤ (o.axis.len+1)*90+U.card*(25*(δ+1)) := by
  let l := highToLow o
  let f := fun i => decide (i ∈ U)
  have n : l.Nodup := List.nodup_reverse.mpr o.axis.nodup
  have b : (l.filter f).length ≤ U.card := by
    rw [← List.toFinset_card_of_nodup (n.filter f)]
    exact card_le_card fun _ m => of_decide_eq_true (List.mem_filter.mp
      (List.mem_toFinset.mp m)).2
  have k := Nat.mul_le_mul_right (25*(δ+1)) b
  have h := downward_cost δ x A U (invoke (clearCode K o.axis) ()).value (highToLow o)
  have z := invoke_time (clearCode K o.axis) ()
  have a : l.length = o.axis.len := List.length_reverse
  simp only [pathRun]
  dsimp only [l,f] at a k
  scalar_charges

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
