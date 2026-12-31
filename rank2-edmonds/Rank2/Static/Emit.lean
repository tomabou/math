import Rank2.Static.Limit
import Rank2.SymbolRun.Deliver

/-! The same bound applies to the longest formal path, irrespective of
whether its accumulated equality and disequality tests are consistent. -/
set_option autoImplicit false
namespace Rank2.Normal
open Audit Code

variable {n p m d : ℕ} {A : Wire}

theorem fetch_longest (a : Address n p m) : (fetch a).longest ≤ 6 := by
  rcases a with ⟨i,j⟩ | ⟨k,i,j⟩ | ⟨k,i,j⟩ <;> simp [fetch,atIdx,longest]

theorem extend_longest {v : Sources A d} (hv : ∀ i, (v i).longest ≤ 6) :
    ∀ i, (extend v i).longest ≤ 6 := by
  intro i
  cases i using Fin.cases with
  | zero => simp [extend,atIdx,longest]
  | succ i => simpa [extend,longest] using hv i

theorem finish_longest (r : Report n p m) : (finish A r).longest = 1+3*m := by
  simp [finish,longest,Nat.mul_comm]

theorem emit_longest (t : Branch n p m d) (v : Sources A d)
    (hv : ∀ i, (v i).longest ≤ 6) : (emit t v).longest ≤ budget t.depth m := by
  induction t generalizing A with
  | ret r => simp [emit,finish_longest,Tree.depth,budget]
  | literal c t ih =>
    rw [emit,Tree.depth,longest]
    apply le_trans _ (pay _ _ .add)
    exact Nat.add_le_add (by simp [longest]) (ih _ (extend_longest hv))
  | binary o i j t ih =>
    rw [emit,Tree.depth,longest]
    apply le_trans _ (pay _ _ o)
    refine Nat.add_le_add ?_ (ih _ (extend_longest hv))
    have hc : o.cost ≤ 2 := by cases o <;> decide
    have := hv i
    have := hv j
    simp [longest]
    omega
  | split i t f ht hf =>
    rw [emit,Tree.depth,longest,longest]
    have hq := ht _ hv
    have hr := hf _ hv
    have := hv i
    unfold budget at *
    omega

end Rank2.Normal

namespace Rank2.Synth
open Rank2.Normal

theorem deliver_longest {n p m : ℕ} (t : Candidate n p m) :
    (deliver t).longest ≤ budget t.depth m :=
  emit_longest _ _ (fun _ => fetch_longest _)

end Rank2.Synth

