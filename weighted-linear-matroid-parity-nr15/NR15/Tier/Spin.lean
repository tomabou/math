import NR15.Tier.Trial
import NR15.Tier.Pivot
import NR53.SpinLine

/-!
Connect the ordinary reduction directly to NR53's exterior response.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Matrix Set Module NR53.Skew NR53.Wedge NR53.Wedge.Spin
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A : Matrix I I F} {X : List I} {f : I → F}

theorem spin_response (a : Alt A) (h : X.Nodup) (f : I → F) :
    Response F
      (nullspace (border (A.submatrix (Subtype.val : Chosen X → I) Subtype.val)
        (f ∘ Subtype.val)))
      (oddVector (matrixForm a) X (dotProductEquiv F I f)) := by
  have phys : physical (matrixForm a) = A := model a id
  have e : oddMatrix (matrixForm a) X (dotProductEquiv F I f) =
      border (A.submatrix (Subtype.val : Chosen X → I) Subtype.val) (f ∘ Subtype.val) := by
    rw [oddMatrix, corner, phys]
    congr 1
    exact on_axes f Subtype.val
  rw [← e]
  exact response_of_test odd_alt (odd_test h)

omit [Fintype I] in
theorem spin_full (G : Form F (I → F)) (h : X.Nodup) (d : Dual F (I → F)) :
    gather F (Option.map (Subtype.val : Chosen X → I)) (oddVector G X d) =
      NR53.Skew.cons (vac (rootFlip G X 1)) (response d (rootFlip G X 1)) := by
  ext i
  cases i with
  | none => exact gather_head _ _
  | some i =>
    by_cases hi : i ∈ X
    · exact gather_tag (Option.map_injective (Subtype.val_injective (p := fun x => x ∈ X)))
        (oddVector G X d) (some ⟨i,hi⟩)
    · have miss : some i ∉ Set.range (Option.map (Subtype.val : Chosen X → I)) := by
        rintro ⟨_|j, e⟩
        · cases e
        · have g : j.val = i := Option.some.inj e
          exact hi (g ▸ j.property)
      rw [gather_miss miss]
      exact (blank h hi).symm

namespace Ordinary
variable {B W : Type} [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W]
  {K : Matrix B W F} {w : Bool} {d : B ⊕ W → F} {U : Set B} {q : Prop}
  {L : List (B ⊕ W)} [Fintype (Sel U q (Chosen L))]
  {z : Rows B ⊕ Sel U q (Chosen L) → F}

theorem spin_reduction (allowed : q → w = true)
    (good : Valid U q (Subtype.val : Chosen L → B ⊕ W) w)
    (mono : MonoTrial w d) (nodup : L.Nodup)
    (h : Response F (nullspace (ordinary w K d U q Subtype.val)) z) :
    ∃ t : F, t ≠ 0 ∧
      forgetTrial F _ (readOdd F w U q Subtype.val z) =
      t • response (dotProductEquiv F _ d)
        (rootFlip (matrixForm (bipartite_alt K)) L 1) := by
  obtain ⟨t,tn,ht⟩ := reduction allowed good mono h (spin_response (bipartite_alt K) nodup d)
  rw [spin_full _ nodup] at ht
  exact ⟨t,tn,by rw [ht]; rfl⟩

end Ordinary
end NR15.Tier
