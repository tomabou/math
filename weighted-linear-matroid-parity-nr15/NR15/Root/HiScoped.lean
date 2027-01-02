import NR15.Root.HiBoundary
import NR15.Root.HiPriceLift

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
  {M N : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {u v d : ℤ} {P' : FamilyOut F I}

variable {δ : Gap I}


theorem Bounded.exchange (a₀ : Bounded δ p A) (h : Located δ α)
    (v : Legal p s A) (t : Sides s) (o : Built k α π p s P D)
    (e : Exchange α π p s P D A w b x Z W q Q G H)
    (m : W.Nodup) (l : ∀ i ∈ W, i ∉ α.zone)
    (c : w+weight p W = 0) : Bounded δ (twist W q) H := by
  intro i j g
  let r := twist (Z++W) s
  let a := twist W q
  have u := (e.legal i j g).2
  obtain ⟨B,E,X,k,rfl⟩ := e.shifted
  have d := from_site δ i
  have w (f : I → ℤ) (y : Lipschitz δ f) :
      0 ≤ (a+r*f) i + (a+r*f) j :=
    bilateral k o m l c (y.fixed h) (y.adjust a₀ v t) (y.neg.adjust a₀ v t) g
  change r i + r j = 0 at u
  change δ.val i j ≤ a i + a j
  rcases t.reversed (Z++W) i with m'|m'
  · change r i = 1 at m'
    have x := w _ d
    rw [Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,δ.self,m',
      show r j = -1 by omega,neg_one_mul,mul_zero] at x
    omega
  change r i = -1 at m'
  have x := w _ d.neg
  rw [Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,Pi.neg_apply,Pi.neg_apply,
    δ.self,m',show r j = 1 by omega,one_mul,neg_zero,mul_zero] at x
  omega

end Tuning
end NR15.Root.High
