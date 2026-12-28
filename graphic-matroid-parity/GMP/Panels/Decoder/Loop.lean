import GMP.Panels.Decoder.Component

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


variable {F : Forest P.D} {s : Store}

theorem cycle_generator (R : Rep F s) (on : P.eligible F x) (tree : P.tree x = false)
    (sol : Flow F (fun v => incidence P.D v x) u) :
    P.Generator F x (u + one x) := by
  have base_zero (y : Fin p) (e : P.tree y = true) : (u + one x) y = 0 := by
    have ne : x ≠ y := by rintro rfl; simp [tree] at e
    simp [one,ne,sol.1 y (off_forest R (P.dropD y e))]
  have chord : P.chord (u + one x) = u + one x := by
    funext i
    rw [Fragment.chord]
    split
    · next e => exact (base_zero i e).symm
    rfl
  have dark : P.potential (u + one x) = 0 := by
    exact congrArg P.potential chord.symm |>.trans (P.potential_drop _)
  refine ⟨on,P.null_criterion.mpr ⟨?_,?_⟩,?_⟩
  · have eq := route F sol (funext (demand_atom P.D x))
    rw [demand_add,eq]
    funext v
    exact (add_zero_iff _ _).mpr (demand_atom _ _ _).symm
  · rw [dark]
    funext i
    simp [grad]
  intro y hy
  cases e : P.tree y
  · have off : y ∉ F.S := by simpa [eligible,e] using hy
    simp [marker,e,sol.1 _ off]
  have ne : x ≠ y := by rintro rfl; simp [tree] at e
  simp [marker,e,dark,one,ne]

theorem Generator.nonzero {P : Fragment p} {F : Forest P.D}
    (U : P.Generator F x u) : u ≠ 0 := by
  intro zero
  have a := U.exactAt x U.active
  simp [zero,P.marker_zero,one] at a


end Fragment
end GMP.Panels.Decoder

