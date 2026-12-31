import NR53.StrandSupport

/-! A vertex not incident to a nonzero direction is isolated, including isolated pivots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs.Strand
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
variable {V : Type} [DecidableEq V] {b : I → V} {a : I}

theorem Partition.alone (g : Partition L b) (h : ¬Endpoint L i) (e : b i = b j) :
    i = j := by
  apply (g.exacts (fun a => i = a) ?_ i j e).mp rfl
  intro x y p
  exact iff_of_false (fun q => h (q.symm ▸ (show Endpoint L x from ⟨y, .inl p⟩)))
    (fun q => h (q.symm ▸ (show Endpoint L y from ⟨x,.inr p⟩)))

theorem Partition.elected_key [Fintype H] (p : Partition L b) (s : Sealed E M L)
    (v : E.Visible) (a : (M k).wide) (q : E.row k i ≠ 0) :
    b i = b (M k).pin := by
  have t := E.atom q
  have h := (s.guide v).group.mpr (E.eqv.symm t)
  exact p.locate s a q (s.board.eq (congrArg R.ofAxis h))

end NR53.Skew.Hubs.Strand
