import NR15.Tier.Axes

/-!
Common support for ordinary odd cofactors, including arbitrary dependent
columns, loops, and splittings into disconnected components.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active Sum
variable {F R I : Type} [Field F] [DecidableEq I] [DecidableEq R] [Fintype I] [Fintype R]
  {A : I × Bool → R → F} {s : Label I}

namespace Augment

omit [Fintype I] [Fintype R] in
theorem dual_zero {d : Dual F (Rows R → F)}
    (h : Vanish (matrix A) ((pad I R).lift s) d) (b : Bool) : d (axis F (inr b)) = 0 := by
  rw [← at_anchor A b]
  exact h _ (anchor_pad s) b

omit [Fintype I] [Fintype R] in
theorem project_dual {d : Dual F (Rows R → F)}
    (h : Vanish (matrix A) ((pad I R).lift s) d) : Vanish A s (d.comp (embedRow F R)) := by
  intro i hi b
  have e := h _ (((pad I R).mem_lift _ _).mpr hi) b
  change d (embedRow F R _ + axis F (inr b)) = 0 at e
  rwa [map_add,dual_zero h,add_zero] at e

omit [Fintype I] [Fintype R] in
theorem extend_dual {d : Dual F (R → F)} (h : Vanish A s d) :
    Vanish (matrix A) ((pad I R).lift s) (d.comp (dropRow F R)) := by
  have z (b : Bool) : dropRow F R (axis F (inr b)) = 0 := by ext; simp [dropRow,axis]
  rintro (i|j) n b
  · have f : i ∈ s := ((pad I R).mem_lift _ _).mp n
    rw [LinearMap.comp_apply,matrix,map_add,z,add_zero]
    exact h i f b
  · have e := (in_pad _ _).mp n
    rw [LinearMap.comp_apply,e,at_anchor,z,map_zero]

omit [Fintype I] in
theorem dual_unique {d : Dual F (Rows R → F)}
    (h : Vanish (matrix A) ((pad I R).lift s) d) :
    (d.comp (embedRow F R)).comp (dropRow F R) = d := by
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  apply axis_span
  rintro (i|b)
  · have e : embedRow F R (dropRow F R (axis F (inl i))) = axis F (inl i) := by
      ext j
      cases j <;> simp [axis,dropRow,embedRow]
    simp [LinearMap.mem_ker,e]
  · have e : dropRow F R (axis F (inr b)) = 0 := by ext; simp [dropRow,axis]
    simp [LinearMap.mem_ker,e,dual_zero h]

theorem kernel (A : I × Bool → R → F) (s : Label I) :
    OnKernel (Null A s) (Null (matrix A) ((pad I R).lift s)) pack (unpack F I R) := by
  constructor
  · intro x h
    have g := sparse_lift (R := R) h.sparse
    exact ⟨extend_dual h.dual,g,(primal A g).mpr ⟨h.primal,col_anchor _⟩⟩
  · intro y h
    exact ⟨project_dual h.dual,support h.sparse,((primal A h.sparse).mp h.primal).1⟩
  · exact fun _ _ => left _
  · intro y h
    refine Prod.ext (dual_unique h.dual) ?_
    funext k
    change extendCol (restrict y.2) k = y.2 k
    rcases k with ⟨i|j,b⟩
    · rfl
    · by_cases e : inr j = anchor I R
      · rw [e,col_anchor]
        exact (((primal A h.sparse).mp h.primal).2 b).symm
      · simp [extendCol,e,h.sparse _ (mt (in_pad _ _).mp e)]

end Augment

open Augment

theorem general (A : I × Bool → R → F) (odd : Fintype.card R % 2 = 1) :
    Covered F (vector A) (3 * (Fintype.card R + 1)) := by
  have p := packed A odd
  let := many I R
  have theoremU : Covered F (vector (matrix A)) (3*(Fintype.card R + 1)) := by
    intro k h
    simpa [Rows] using common (matrix A) k h (p.links k) p.full
  refine theoremU.restrict (pad I R) (unpack F I R) ?_
  intro x
  exact (vector_response A x).ratio ((kernel A x).symm.transport (vector_response _ _))

end NR15.Tier.Exterior
