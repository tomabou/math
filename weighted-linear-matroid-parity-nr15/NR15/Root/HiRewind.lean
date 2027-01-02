import NR15.Root.HiFuse
import NR15.Root.HiOrientation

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

include e in
theorem shifted_price (m : W.Nodup) (l : ∀ i ∈ W, i ∉ α.zone)
    (c : w+weight p W = 0)
    (h : Exposure (twist W q) (twist (Z++W) s) u v z y) :
    ∃ a, Exposure p s u (v + (b+weight s W)) (rewind B (X++W) z) a := by
  have r : Rule B E.toLinearMap α.zone (twist W q) (twist (Z++W) s)
      (twist (X++W) p) (twist (X++W) s) := by
    apply (e.step.based e.away).change
    · intro i h
      have v : i ∉ W := fun g => l i g h
      exact ⟨by simp [twist,v],twist_old v⟩
    · intro i h
      have v : i ∉ W := fun g => l i g h
      exact ⟨twist_old v,twist_old v⟩
    · intro i h
      have v : i ∉ Z := fun g => h (e.link.subset _ g)
      have f : i ∉ X := fun g => h (e.step.belongs _ g)
      simp [twist,v,f,e.zone i h]
  have a := unturned (r.law h) (append_outside e.step.belongs e.step.nodup m l)
  rw [BlockStep.append_cost,BlockStep.append_cost,e.step.cost,e.step.side,c,
    add_zero] at a
  exact ⟨_,a⟩

omit [Fintype I] in
theorem twist_mul (Z : List I) (p f : I → ℤ) : twist Z p * f = twist Z (p*f) := by
  funext i
  by_cases e : i ∈ Z <;> simp [twist,e]

include e in
theorem shifted_color (old : Built k α π p s P D) (m : W.Nodup)
    (l : ∀ i ∈ W, i ∉ α.zone) (h₀ : FixedOn α f)
    (h : Exposure 0 (twist (Z++W) s*f) 0 a z y) :
    ∃ a', Exposure 0 (s*f) 0 (a+weight (s*f) (Z++W)) (rewind B (X++W) z) a' := by
  have r : Filters G 0 (twist (Z++W) s*f) 0 (twist (Z++W) s*f) :=
    preserves e.build h₀ (fun i b => by
      rw [Pi.mul_apply,← twist_old (show i ∉ W from fun a => l i a b)])
  obtain ⟨y',u⟩ := r.reverse h
  have r₀ : twist (Z++W) (0 : I → ℤ) = 0 := by ext i; simp [twist]
  have r₁ : weight (0 : I → ℤ) (Z++W) = 0 := by
    generalize Z++W = Y
    induction Y <;> simp_all only [weight,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Pi.zero_apply,zero_add]
  rw [twist_mul] at u
  have y : Exposure (twist (Z++W) 0) (twist (Z++W) (s*f)) 0 a (G.symm z) y' := by
    rw [r₀];exact u
  have g := unturned y (append_outside e.link.subset e.link.nodup m l)
  rw [r₁,add_zero] at g
  have q' := orient old h₀ g
  rw [e.link.extendOrder l,G.apply_symm_apply] at q'
  exact q'

end Tuning
end NR15.Root.High
