import NR15.Root.HiRewind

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
variable (e : Shifted α π p s P D w b x Z q Q G B E X)
variable (old : Built k α π p s P D) (m : W.Nodup)
    (l : ∀ i ∈ W, i ∉ α.zone) (c : w+weight p W = 0)
    (h₀ : FixedOn α f)

include e old m l c h₀ in
theorem vacuum_price (e₀ : Legal (p+s*f) s A)
    (a₀ : Exposure (twist W q) (twist (Z++W) s) u v z y)
    (b₀ : Exposure 0 (twist (Z++W) s*f) 0 a z g)
    (t₀ : vac (rootStage A B X W z) ≠ 0) :
    0 ≤ u+(a+weight (s*f) (Z++W)) := by
  obtain ⟨_,h⟩ := shifted_price e m l c a₀
  obtain ⟨_,b⟩ := shifted_color e old m l h₀ b₀
  obtain ⟨_,k⟩ := fuse h b
  exact ((k.contract e₀.zero_slack).scalar.1 t₀).1

omit [Fintype I] [DecidableEq I] in
theorem neg_weight (s f : I → ℤ) (Z : List I) : weight (s*(-f)) Z = -weight (s*f) Z := by
  induction Z with
  | nil => rfl
  | cons i l h =>
    rw [weight_cons,weight_cons,h,Pi.mul_apply,Pi.neg_apply,mul_neg,Pi.mul_apply,neg_add]

include e old m l c h₀ in
theorem bilateral (e₀ : Legal (p+s*f) s A) (e₁ : Legal (p+s*(-f)) s A)
    (h : (form (rootStage A B X W)).val (axis F i) (axis F j) ≠ 0) :
    0 ≤ (twist W q + twist (Z++W) s*f) i + (twist W q + twist (Z++W) s*f) j := by
  rw [form_apply] at h
  have y : vac (rootStage A B X W 1) ≠ 0 := fun t => h (by rw [t,div_zero])
  have w₀ : FixedOn α (-f) := fun i j t => congrArg Neg.neg (h₀ _ _ t)
  have b := vacuum_price e old m l c w₀ e₁ .nil .nil y
  rw [neg_weight] at b
  have g : vac (rootStage A B X W (basisElt F i * basisElt F j)) ≠ 0 :=
    fun t => h (by change vac (rootStage A B X W (basisElt F i * basisElt F j)) / vac (rootStage A B X W 1) = 0;rw [t,zero_div])
  have t := vacuum_price e old m l c h₀ e₀
    ((Exposure.atom (F:=F) (twist W q) (twist (Z++W) s) i).product (Exposure.atom _ _ j))
    (((Exposure.atom (F:=F) 0 (twist (Z++W) s*f) i).product (Exposure.atom _ _ j)).change
      (by rw [Pi.zero_apply,Pi.zero_apply,zero_add]) rfl) g
  rw [Pi.add_apply,Pi.add_apply]
  omega

end Tuning
end NR15.Root.High
