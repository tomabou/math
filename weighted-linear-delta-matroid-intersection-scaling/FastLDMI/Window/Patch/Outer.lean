import FastLDMI.Window.Patch.Levels

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

omit [Fintype V] in
theorem aligned (a : D.Coherent) : Aligned D.group D.forward := by
  intro i j p
  by_cases h : D.group j = i
  · rw [← h,a j]
  by_contra r
  exact p (by simp [Decision.forward,Decision.mix,h,show i ≠ j from fun w => r (w ▸ rfl)])

theorem apply_def (a : D.Coherent) (X : Matrix V V K) :
    Table.inBasis D.forward X = D.transformed X := by rw [Table.inBasis,a.inv]; rfl

theorem remainder_get (e : m i ≠ m j) (X : Matrix V V K) : remainder m X i j = X i j := by
  rw [remainder,Matrix.sub_apply,diagonal_out e,sub_zero]

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem exterior (q : x.B = remainder x.m X) :
    (compose P.mate x D u).B =
      remainder (rename x D) (D.transformed X) := by
  have a : Merges x.m (rename x D) := fun _ _ e => z₀.rename_iff.mpr (refine z₀ e)
  have b : Aligned (rename x D) D.forward :=
    fun _ _ e => z₀.rename_iff.mpr (aligned z₀.consistent e)
  have c := mask_sheet a b X
  rw [← q,apply_def z₀.consistent,apply_def z₀.consistent] at c
  rw [← c]
  change D.outer x.B = _
  ext i j
  by_cases v : rename x D i = rename x D j
  · rw [remainder_between _ _ _ _ v]
    exact of_not_not fun e => z₀.between i j e v
  rw [remainder_get v,Decision.outer,Matrix.sub_apply,Decision.inside,of_apply,
    if_neg fun w => v (z₀.rename_iff.mpr w.1),sub_zero]

theorem base_col (p : D.mode j ≠ .full) (i : V) :
    D.back i j = (1 : Matrix V V K) i j := by
  obtain ⟨_,_,s⟩ := z₀.plan
  simp [Decision.back,Decision.mix,Decision.rate,s.shape.blank p]

theorem bare (p : D.mode i ≠ .full) (X : Matrix V V K) :
    Tier.Trial.EqualOn (clan x.m i) X (D.transformed X) := by
  intro j k a b
  have v : D.mode j ≠ .full := by rw [z₀.same (refine z₀ a)]; exact p
  have w : D.mode k ≠ .full := by rw [z₀.same (refine z₀ b)]; exact p
  simp only [Decision.transformed,Matrix.mul_apply,transpose_apply,base_col z₀ v,base_col z₀ w]
  simp [one_apply]

end Patch

end
end FastLDMI.Gliding
