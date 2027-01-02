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

variable [Fintype I]

def FixedOn (α : Spin.Structure I) (f : I → ℤ) :=
  ∀ i j, α.together i j → f i = f j

theorem preserves (u : Built k α π p s P D) (h : FixedOn α f)
    (g : ∀ i ∈ α.zone, t i = s i * f i) : Filters D 0 t 0 t := by
  induction u with
  | void | pair => exact fun {_ _ _ _} x => ⟨_,x⟩
  | merge _ _ _ b c =>
    exact (b (fun i j e => h _ _ (.inl e)) (fun i e => g _ (.inl e))).chain
      (c (fun i j e => h _ _ (.inr e)) (fun i e => g _ (.inr e)))
  | @raise α π p s P D l j v b A child pos held allow legal off small _ _ ih =>
    apply (ih (fun i j e => h _ _ (Spin.Structure.member e)) g).chain
    apply lift_filter _ _ b
    · intro i m e
      have a : i ∈ α.zone := by
        by_contra d
        exact e (by rw [off _ d]; rfl)
      have u : m ∈ α.zone := by
        by_contra d
        exact e (by rw [A.skew,off _ d]; simp)
      refine ⟨le_rfl,?_⟩
      rw [g _ a,g _ u,h i m ⟨a,u⟩,← add_mul,(legal _ _ e).2,zero_mul]
    intro i e
    have u : i ∈ α.zone := by
      by_contra d
      exact e (small _ d)
    exact ⟨le_rfl,by rw [g _ held,g _ u,h j i ⟨held,u⟩,(allow _ e).2]⟩
  | adjust _ _ v ih => exact ih h (fun i e => by rw [g i e,(v i e).2.2])

theorem orient (u : Built k α π p s P D) (h : FixedOn α f) :
    Filters D 0 (s*f) 0 (s*f) := preserves u h (fun _ _ => rfl)

end Tuning
end NR15.Root.High
