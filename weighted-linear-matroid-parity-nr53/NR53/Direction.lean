import NR53.Board

/-! A candidate uses its own axis and at most one passive axis.
For the static scan the first contact with *all* untouched coordinates
is processed immediately. This permits normalization at issue time. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {M : Table F H I}
  {i : I} {k : H}

theorem Cell.orth (c : Cell F I) (h : c.entry c.pin ≠ 0) (i : I) :
    c.entry ⬝ᵥ c.fix i = 0 := by
  rw [fix,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,
    div_mul_cancel₀ _ h,sub_self]

namespace Board
variable (b : Board E M)
include b

theorem supports (i : I) (j : I) (m : R.ray M i j ≠ 0) :
    M (R.ofAxis j) = M (R.ofAxis i) := by
  by_contra h
  have q : j ≠ i := by rintro rfl; exact h rfl
  have p : j ≠ (M (R.ofAxis i)).pin := fun e => h (by rw [e]; exact b.anchor _)
  exact m (by simp [ray,Cell.fix,axis,q,p])

theorem anchored (i : I) : E.onPart (R.ofAxis i) (R.ray M i) := by
  intro j h
  by_contra q
  exact h (b.same (b.supports _ _ q).symm)

theorem ratio (h : (M k).live) (a : E.full k)
    (j : I) (p : M (R.ofAxis j) = M k) (q : E.row k j ≠ 0) :
    E.proportional k (M k).entry := by
  rw [← p]; exact (b.first _ _ h a q).2.2

theorem orth (h : (M (R.ofAxis i)).live) (a : E.full (R.ofAxis i)) :
    E.row (R.ofAxis i) ⬝ᵥ R.ray M i = 0 := by
  let k := R.ofAxis i
  by_cases w : E.proportional k (M k).entry
  · obtain ⟨d,p,q⟩ := w
    have e := (M k).orth (b.nonzero _ h) i
    rw [Cell.fix,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,
      q i (E.eqv.refl _),q _ (b.refines k)] at e
    change E.row k ⬝ᵥ (M k).fix i = 0
    rw [Cell.fix,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,
      q i (E.eqv.refl _),q _ (b.refines k)]
    apply (mul_eq_zero.mp ?_).resolve_left p
    rw [mul_sub,mul_left_comm]
    exact e
  · have r : E.row k i = 0 := by by_contra m; exact w (b.ratio h a i rfl m)
    have s : E.row k (M k).pin = 0 := by by_contra m; exact w (b.ratio h a _ (b.anchor k) m)
    change E.row k ⬝ᵥ (M k).fix i = 0
    rw [Cell.fix,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,r,s,smul_zero,sub_zero]

theorem issue (u : R.permits M i) : R.ray M i ∈ R.W univ D.c := by
  obtain ⟨h,p⟩ := u
  by_cases a : E.full (R.ofAxis i)
  · exact E.in_space a (b.anchored i) (b.orth h a)
  · have m : ¬ (M (R.ofAxis i)).wide := fun w => a (b.large _ w)
    rw [ite_eq_right m] at p
    have v : (M (R.ofAxis i)).entry i = 0 :=
      (congrArg (M (R.ofAxis i)).entry p).trans (b.narrow _ h m)
    rw [ray,Cell.fix,v,zero_div,zero_smul,sub_zero]
    exact p.symm ▸ E.pivot_member a (b.bright _ h)

end Board
end NR53.Skew.Hubs
