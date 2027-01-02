import NR15.Tier.StudyQuotient

/-! Alternate presentations with the same basic pairs give
the same graph on the projected coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew Chart Matrix Finset Classical
open NR15.Trace
variable {F : Type} [Field F] {r p h : ℕ}
  {Y : Mat F (r+h+h) (p+h)} {J : Selection p} {C : Chart.Form F p}
  {B : Chart.Form F (p+h)} {U : Change F (p+h)} {d : Marks F}

section
variable {W : Change F p}
theorem pairing (C : Chart.Form F p) (W : Change F p) (x y : Axis p → F) :
    x ⬝ᵥ changed C W *ᵥ y = W.vec.symm x ⬝ᵥ C *ᵥ W.vec.symm y := by
  obtain ⟨y,rfl⟩ := W.vec.surjective y
  obtain ⟨x,rfl⟩ := W.vec.surjective x
  rw [same,W.vec.symm_apply_apply,W.vec.symm_apply_apply,dotProduct_comm,W.pairing,dotProduct_comm]

theorem changed_alt (t : Alt C) (W : Change F p) : Alt (changed C W) := by
  intro x
  rw [pairing]
  exact t _

theorem changed_same (t : SameSide J C) (W : Change F p) :
    SameSide J (changed C W) := by
  have s (i j : Axis p) (b : W.vec.symm (axis F i) j ≠ 0) : i.1 = j.1 := by
    by_contra n
    apply b
    apply W.comes
    intro k g
    have z : k ≠ i := fun h => n ((congrArg Prod.fst h).symm.trans
      (show k.1 = j.1 from (Prod.mk.inj g).1))
    simp [axis,z]
  intro i j e
  have a := pairing C W (axis F i) (axis F j)
  rw [axis_dot,mulVec,dot_axis] at a
  rw [a]
  apply sum_eq_zero
  intro k _
  by_cases u : W.vec.symm (axis F i) k = 0
  · exact mul_eq_zero_of_left u _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro m _
  by_cases v : W.vec.symm (axis F j) m = 0
  · exact mul_eq_zero_of_right _ v
  exact mul_eq_zero_of_left (t k m (by rw [← s i k u,← s j m v];exact e)) _

theorem changed_back (C : Chart.Form F p) (W : Change F p) :
    SameGraph (changed C W.inv) C W := by
  intro x
  have h := NR15.Trace.same W.inv C (W.vec x)
  change changed C W.inv *ᵥ W.vec.symm (W.vec x) = W.cov.symm _ at h
  rw [W.vec.symm_apply_apply] at h
  rw [h,W.cov.apply_symm_apply]

end

theorem connect (v : CompletePairs Y (withExtra J h))
    (s : Chart.Quotient Y J C) (t : SameSide J C) (a : Alt C)
    (r : Represents (rewriteMat Y U) (withExtra J h) B)
    (b : SameSide (withExtra J h) B) (g : Alt B) (q : Shows d U) :
    SameGraph C (B.submatrix (up h) (up h)) (change (shown q) J) := by
  have l : SameSide J (B.submatrix (up h) (up h)) := by
    intro i j e
    exact b _ _ (by simpa [withExtra,up] using e)
  have e := unique v s (project r q) t (changed_same l _) a (changed_alt (g.pull _) _)
  rw [e]
  exact changed_back _ _

end NR15.Tier.Study
