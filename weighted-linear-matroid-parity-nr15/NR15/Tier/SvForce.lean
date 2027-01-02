import NR15.Tier.SvEigen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}


def Rigid (M : Endo) (L : Set I) (S : Set D) :=
  (∀ p, M (M p) = 0) ∨ ((∀ p, M (M p) = M p) ∧ Spur ((LinearMap.id:Endo)-M) L S)

def Project (g : Spin B) (L : Set I) (S : Set D) (a : I) :=
  Spread L (B '' S) ∧ ∀ p : P, ∀ b ≠ a, (adj g p).1 b = -p.1 b

theorem Project.free {g : Spin B} (z : Project g L S a) (q : Spur M L S) :
    ¬ ∀ x ∈ S, M (cov (vac.toLinearMap.comp B.toLinearMap) x) = 0 := by
  intro n
  obtain ⟨i,j,d,e,h,t⟩ := q
  have r (b) (k : b ∈ L) (v : b ≠ a)
      (m : ∀ x ∈ S, (cov (vac.toLinearMap.comp B.toLinearMap) x).1 b = 0) : False := by
    have l := z.1.ann (coord F b) (by
      rintro _ ⟨x,y,rfl⟩
      have u := z.2 (cov (vac.toLinearMap.comp B.toLinearMap) x) b v
      rw [← cov_natural g,cov_first,m x y,neg_zero] at u
      exact u) b k
    simp [coord,axis] at l
  by_cases b : i = a
  · exact r j e (fun k => h (b.trans k.symm)) (fun _ w => (t _ n _ w).2)
  exact r i d b (fun _ w => (t _ n _ w).1)

theorem Project.moving {g : Spin B} (z : Project g L S a) (q : Spur M L S)
    (h : Joint S) (t : Rigid M L S) (v : ∀ x ∈ S, Guard M x) :
    lower (shift g M) ≠ 0 := by
  intro u
  let f := vac.toLinearMap.comp B.toLinearMap
  have r (x) (e : x ∈ S) := prior g (v x e) (flat_of u)
  rcases t with t | ⟨t,o⟩
  · exact z.free q (fun x e => nil (t _) (r x e).choose_spec)
  have p := h (LinearMap.ker (M.comp (responseMap f)))
    (LinearMap.ker (((LinearMap.id:Endo)-M).comp (responseMap f)))
    (fun x e => eigen_proj (t _) (r x e).choose_spec)
  exact p.elim (z.free q) (z.free o)

end NR15.Radius
