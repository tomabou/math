import GMP.Hues.Layout

/-!
# Cost and output of the immutable private layout
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Reduction.ArrayCode

theorem layout_spec : ∃ c, ∀ a : Data,
    let y := layout a
    ∃ s g r d, y.1 = (((a,s),g,r),d) ∧ Layout a s g r d ∧ y.2 ≤ c*(a.size+1) := by
  obtain ⟨x,hx⟩ := build_spec
  obtain ⟨y,hy⟩ := sort_spec
  obtain ⟨z,hz⟩ := spans_spec
  refine ⟨x+y+z+2,?_⟩
  intro a
  obtain ⟨same,index,bill₁⟩ := hx a
  let s := (build a).1.2
  obtain ⟨eq,sorted,bill₂⟩ := hy a s index
  let g := (sort (a,s)).1.2.1
  let r := (sort (a,s)).1.2.2
  obtain ⟨same',spans',bill₃⟩ := hz a s g r sorted
  have one : (build a).1 = (a,s) := Prod.ext same rfl
  have two : (sort (a,s)).1 = ((a,s),g,r) := Prod.ext eq rfl
  simp only [layout,Cost.bind]
  rw [one,two]
  refine ⟨s,g,r,_,Prod.ext same' rfl,⟨index,sorted,spans'⟩,?_⟩
  simp only [Nat.add_mul]
  omega

end GMP.Hues.Private
