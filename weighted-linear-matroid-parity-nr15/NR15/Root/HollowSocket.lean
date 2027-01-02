import NR15.Root.HollowTap

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

/-- A pending replacement socket remains a unit in the whole table. -/
theorem free_socket (w : Socket K i k) (u : k ∉ Q) : Socket (residual K Q) i k := by
  have z (j : ↥Q) : j.val ≠ k := fun e => u (e ▸ j.property)
  refine ⟨w.ne,fun j => ?_,fun j => ?_⟩
  · simp [Schur.residual,Matrix.mul_apply,Schur.left,Schur.cols,w.row,z]
  simp [Schur.residual,Matrix.mul_apply,Schur.rows,w.col,z]

/-- Replace an arm in an actual response under two tests. The
socket must be invisible to the tests; the old arm may be visible. -/
theorem lift_socket (w : Socket K i k) (d : Disjoint ({i,k} : Finset I) Q)
    (a : Rad K Q x) : ∃ y, Rad K ({i,k} ∪ Q) y ∧
      (∀ g : I → F, g i = 0 → g ⬝ᵥ y = g ⬝ᵥ x) ∧ (y = 0 → x = 0) := by
  let c := (K *ᵥ x) k
  let y := x + Pi.single i c
  have q : i ∈ ({i,k} : Finset I) := mem_insert_self ..
  have r : k ∈ ({i,k} : Finset I) := by simp
  refine ⟨y,⟨(a.1.mono subset_union_right).add ((On.single q c).mono subset_union_left),?_⟩,
    fun g h => ?_,fun h => ?_⟩
  · intro j m
    rw [mulVec_add,Pi.add_apply,w.at_col]
    rcases mem_union.mp m with e|e
    · rcases mem_insert.mp e with rfl|g
      · rw [w.at_row,a.1 k (fun u => disjoint_left.mp d r u),ite_eq_right w.ne,zero_add]
      rw [mem_singleton.mp g,ite_eq_left rfl]
      exact add_neg_cancel _
    rw [a.2 _ e,ite_eq_right (fun z : j = k => disjoint_left.mp d (z.symm ▸ r) e),zero_add]
  · rw [dotProduct_add,dotProduct_single,h,zero_mul,add_zero]
  ext j
  by_cases m : j = i
  · subst j
    exact a.1 _ (fun z => disjoint_left.mp d q z)
  have l := congrFun h j
  unfold y at l
  rwa [Pi.add_apply,Pi.single_eq_of_ne m,add_zero] at l

end NR15.Root.Hollow
