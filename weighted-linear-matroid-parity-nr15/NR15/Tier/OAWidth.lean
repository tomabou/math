import NR15.Tier.OACapacity
import NR15.Root.WireSide
/-! Every retained row is exposed by a linear test. This
controls the volume of the lists read from the local solver. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Flag.Ordered (outside)
open NR15.Flag.Ordered.TF (emitted)
variable {χ : I → Bool}

theorem visit (u : LinearIndependent F (emitted A)) (j : Fin A.length) :
    ∃ g, Lost g (A.take j.val) ∧ g ⬝ᵥ (A.get j).1 ≠ 0 := by
  obtain ⟨r,m,h⟩ := outside (linearIndependent_iff_notMem_span.mp u j)
  let g := (dotProductEquiv F I).symm r
  have t (x : I → F) : g ⬝ᵥ x = r x := by
    rw [← dotProductEquiv_apply_apply,LinearEquiv.apply_symm_apply]
  refine ⟨g,?_,by rw [t]; exact m⟩
  intro v e
  obtain ⟨k,p,rfl⟩ := List.mem_take_iff_getElem.mp e
  let l : Fin A.length := ⟨k,lt_of_lt_of_le p (min_le_right ..)⟩
  rw [t]
  exact h _ (Submodule.subset_span ⟨l,⟨Set.mem_univ _,ne_of_lt
    (show l < j from show k < j.val from lt_of_lt_of_le p (min_le_left ..))⟩,rfl⟩)

theorem legal (a : LexNormal K h S f ρ A)
    (u : LinearIndependent F (emitted A)) (j : Fin A.length) :
    ∃ g, Won (Realizes K h S f) g (A.get j).2 := by
  obtain ⟨_,q⟩ := a
  obtain ⟨g,m,n⟩ := visit u j
  exact ⟨g,q.ordered.found _ _ _ (Flag.Ordered.TF.split j) _ m n⟩

theorem width (a : LexNormal K h S f ρ A) (u : LinearIndependent F (emitted A))
    (b : Graded K χ Bool.not) (j : Fin A.length) :
    #(Wires.touched h (A.get j).2) ≤ 2 * #(dark χ S) + 2 := by
  obtain ⟨g,m⟩ := legal a u j
  exact (card_le_card (filter_subset _ _)).trans (small b m.hit.2 m.hit.1.1)

end NR15.Tier.OA
