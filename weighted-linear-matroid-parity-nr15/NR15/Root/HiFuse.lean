import NR53.ReachDisplay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Tuning
open NR53.Wedge NR53.Wedge.Spin NR53.Skew
variable {F I : Type} [Field F] [DecidableEq I]
  {p q s t r f π : I → ℤ} {w b a : ℤ} {x y z g : Ext F (I → F)}
  {B D E G : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {A H : Form F (I → F)} {X Y Z W : List I}
  {P Q : FamilyOut F I} {α : Spin.Structure I} {k : Bool} {i j : I}

theorem fuse_on (u : Exposure p s w b x y) (h : Exposure 0 t 0 a x z) (m : Finset I) :
    ∃ l, Exposure (p+t) s (w+a) b (push (project m) x) l := by
  induction m using Finset.induction_on generalizing x y z w b a with
  | empty =>
    rw [expand_empty,Algebra.algebraMap_eq_smul_one]
    by_cases e : vac x = 0
    · rw [e,zero_smul]
      exact ⟨_,.zero⟩
    obtain ⟨l,rfl⟩ := u.scalar.1 e
    have q := (h.scalar.1 e).2
    rw [q,add_zero]
    rcases l.eq_or_lt with e|e
    · rw [← e]; exact ⟨_,.scale _ .nil⟩
    exact ⟨_,.up (.scale _ .nil) e⟩
  | @insert i m e ih =>
    rw [step e]
    obtain ⟨_,l⟩ := ih u h
    have t₀ := lower h i
    rw [Pi.zero_apply,neg_zero,add_zero] at t₀
    obtain ⟨_,r⟩ := ih (lower u i) t₀
    exact ⟨_,l.add ((r.left i).change (by rw [Pi.add_apply];omega) (by omega))⟩

variable [Fintype I]
theorem fuse (u : Exposure p s w b x y) (h : Exposure 0 t 0 a x z) :
    ∃ l, Exposure (p+t) s (w+a) b x l := by
  simpa only [expand_univ] using fuse_on u h univ

end Tuning
end NR15.Root.High
