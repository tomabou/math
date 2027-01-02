import NR15.Flag.LoomBatch

/-! A target position sees exactly one of its source blocks at
each active time, even at the unaligned end of the row array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

def slice (x : Board F) (w i j : ℕ) :=
  layer x w (i / w) (i % w) j

theorem slice_eq (u : 0 < w) (v : j < cols x) :
    slice x w i j = ∑ t ∈ used (x,w,i/w), value x t i j := by
  by_cases b : i / w < tiles x w
  · rw [slice,layer,tab_in _ _ b,total (i:=i%w) (y:=(x,w,i/w)) (Nat.mod_lt i u) v]
    simp only [first,width,index,add_comm (w * (i / w)),Nat.mod_add_div]
  have y : used (x,w,i/w) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun t h => b (places u (use_iff.mp (mem_filter.mp h).2))
  rw [slice,layer,tab_out _ _ (le_of_not_gt b),y,sum_empty]
  rfl

theorem chosen (a : i < rows x) (t : ℕ) :
    ∃ l ≤ logFactor (rows x), use (x,2^l,i/(2^l)) t ∧
      ∀ k, use (x,2^k,i/(2^k)) t → k = l := by
  let P := equal x t (op x t i).1
  have u : P i := ⟨a,rfl⟩
  obtain ⟨l,m,w⟩ := exists_level u (n:=rows x) (fun _ p => p.1)
  have eq (k : ℕ) : use (x,2^k,i/(2^k)) t = true ↔ Used P i k :=
    use_iff.trans (at_point (i:=i) (here (by dsimp [width]; positivity)))
  exact ⟨l,m,(eq l).mpr w,fun k v => unique_level ((eq k).mp v) w⟩

end NR15.Flag.Loom
