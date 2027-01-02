import NR53.Hubs

/-! P.4.7. An interaction with a part outside a connected component
changes the input on that component by a common scalar multiple. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Filter

variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {t u : U → F} {i j l : U} {a b c : F}

theorem Family.Change.scale (g : D.Change t l a u)
    (e : D.J l *ᵥ D.change t j = b • D.dirAt t l)
    (f : D.J j *ᵥ D.change t l = c • D.dirAt t j) :
    D.change u j = (1+a*c) • (D.change t j + (a*b) • D.change t l) := by
  change D.formAt u *ᵥ D.dirAt u j = _
  rw [g.tangent j _ _ g.form,Family.mixed,e,f,← mulVec_mulVec,← mulVec_mulVec]
  simp only [mulVec_add,mulVec_smul]
  change D.change t j + a • (b • D.change t l + c • D.change t j +
    a • (c • D.formAt t *ᵥ (D.J l *ᵥ D.change t j))) = _
  rw [e,mulVec_smul]
  unfold Family.change
  ext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

namespace Hubs
variable (R : Hubs D H) [Infinite F] (g : D.Generic t)

def ratio (t : U → F) (j : U) (k : H) :=
  D.change t j (R.hub k) / D.row t (R.hub k)

include R g

omit [Infinite F] g in
theorem on_tip (p : D.pair (D.formAt t) (D.row t) i j = 0)
    (f : R.Full t (R.tag i)) :
    D.change t j (R.tip i) = R.ratio t j (R.tag i) * D.row t (R.tip i) := by
  change (D.J i *ᵥ D.row t) ⬝ᵥ D.change t j = 0 at p
  rw [R.dot,sub_eq_zero] at p
  rw [ratio,div_mul_eq_mul_div,eq_div_iff f,mul_comm,p,mul_comm]

omit [Infinite F] g in
theorem on_direction (p : D.pair (D.formAt t) (D.row t) i j = 0)
    (f : R.Full t (R.tag i)) :
    D.J i *ᵥ D.change t j = R.ratio t j (R.tag i) • D.dirAt t i := by
  have z : D.change t j (R.hub (R.tag i)) =
      R.ratio t j (R.tag i) * D.row t (R.hub (R.tag i)) :=
    (div_mul_cancel₀ _ f).symm
  rw [R.act,R.on_tip p f,z,Family.dirAt,R.act,smul_sub,smul_smul,smul_smul]

theorem multiple (p : D.pair (D.formAt t) (D.row t) i j = 0) :
    ∃ c : F, D.J i *ᵥ D.change t j = c • D.dirAt t i := by
  by_cases f : R.Full t (R.tag i)
  · exact ⟨_,R.on_direction p f⟩
  have z := not_ne_iff.mp f
  by_cases nz : D.row t (R.tip i) = 0
  · exact ⟨0,by rw [R.act,g.zero z,g.zero nz,zero_smul,zero_smul,zero_smul,sub_zero]⟩
  · refine ⟨D.change t j (R.tip i) / D.row t (R.tip i),?_⟩
    rw [R.act,g.zero z,Family.dirAt,R.act,z,zero_smul,
      smul_sub,smul_zero,smul_smul,div_mul_cancel₀ _ nz]

theorem full_of_edge (p : D.pair (D.formAt t) (D.row t) i l ≠ 0) :
    R.Full t (R.tag i) := by
  by_contra e
  exact p (R.no_edge g e l)

end Hubs
end NR53.Skew
