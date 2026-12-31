import Rank2.UniformForest.PhysicalCost
import Rank2.UniformForest.Waiting
import Rank2.Forest.Services

/-! Pay for concrete finite index dictionaries left in the IR. The
component scan uses one dictionary per component, the row update a
constant number of dictionaries for the whole ambient index set. -/
set_option autoImplicit false
namespace Rank2.UniformForest.PhysicalCost
open Online Forest Forest.Epoch Queue
variable {m n p : ℕ} {Y : Memory m p}

/-- The components are disjoint, so even the cost of allocating
separate dictionaries for all of them is linear. -/
theorem componentRanges (Y : Memory m p) :
    (∑ i : Y.nodes, (indices (Line (count (Y.forest.set i)))).work) ≤ 156*m := by
  have hv : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  have hs := total_count_le Y.forest.set Y.cover.apart
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => line_cost (count (Y.forest.set i)))).trans
  simp only [cost,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,smul_eq_mul]
  omega

theorem orderedChecks (v : Layout Y) :
    (sortRun v.bag).work + 256*(m+1) +
      (∑ i : Y.nodes, (indices (Line (count (Y.forest.set i)))).work) ≤ Layout.allowance m := by
  have hs := (sortRun_ok v.bag).2.2.1
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 256 (limit_mono v.nb)) v.nb
  have hh := componentRanges Y
  unfold Layout.allowance
  omega

open QueueOrder
open scoped Classical

/-- The physical ordered queue discards nodes; it never duplicates
them. Its allowance already includes the dictionaries for every trial,
even if no early exit is used. -/
theorem paidWalk (v : Layout Y) (g : Vote m p) (k : ℕ) (single : Bool) :
    let l := (v.wait g k single).map Ref.idx
    (sortRun v.bag).work + 256*(m+1) +
      (l.map (fun i => (indices (Line (count (Y.forest.set i)))).work)).sum ≤
      Layout.allowance m := by
  have hn : ((v.wait g k single).map Ref.idx).Nodup := by
    rw [v.queue]
    exact (@Online.nodup_ordered _ (orderKey Y) Finset.univ).filter _
  dsimp only
  rw [← List.sum_toFinset _ hn]
  exact le_trans (Nat.add_le_add_left (Finset.sum_le_sum_of_subset
    (Finset.subset_univ _)) _) (orderedChecks v)

/-- The two captured masks are subsets of the coordinate set. Allow
the wider column type too, and pay twice for the row dictionaries. -/
theorem movement (j : Design m n p) {I : Type} [Fintype I] (s t : Finset I)
    (hc : Fintype.card I ≤ 4*width m) :
    2*(indices (Line m)).work + (indices (Fin n)).work +
      (indices (Fin p)).work + attachCost s + attachCost t + 128 ≤ 4096*(m+1) := by
  have hn := j.left
  have hp := j.right
  have hu := line_cost m
  have hv := range_cost n
  have hw := range_cost p
  have ha := subset s
  have hb := subset t
  unfold cost at hu
  unfold width at hn hp hc
  omega

theorem mask (m : ℕ) : Fintype.card (Line m) ≤ 4*width m := by
  simp only [Line,Fintype.card_prod,Fintype.card_fin,width]
  omega

end Rank2.UniformForest.PhysicalCost

