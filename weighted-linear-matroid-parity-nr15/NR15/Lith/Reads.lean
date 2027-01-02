import NR15.Lith.Test
import NR53.PivotColor
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

open NR15.Height
variable {f : Ext F (I → F) →ₗ[F] F} {w' b' : ℤ} {y' : Ext F (I → F)}
variable {d : Ext F (I → F) →ₗ[F] F} {Q : FamilyOut F I}

structure Measures (f : D →ₗ[F] F) (K : Matrix I I F) (X : List I) : Prop where
  base : f 1 = 1
  side : ∀ i ∉ X, ∀ j ∉ X, f (basisElt F i * basisElt F j) = K i j
  test : ∀ Y, (∀ i ∈ Y, i ∉ X) → f (term F Y.reverse) ≠ 0 → Height.Feasible K Y

theorem measure {G : Form F (I → F)} (e : physical G = K)
    (r : ∀ L, (∀ i ∈ X, i ∉ L) → ∀ x, OnAxes L x → f x = run G [] x) :
    Measures f K X := by
  subst K
  refine ⟨?_,?_,?_⟩
  · rw [r ∅ (by simp) _ OnAxes.unit,idle,G.one,map_one]
  · intro i m j k
    have v : OnAxes ({i,j} : Set I) (basisElt F i * basisElt F j) := by
      simpa using OnAxes.left (show i ∈ ({i,j} : Set I) by simp)
        (OnAxes.left (F:=F) (show j ∈ ({i,j} : Set I) by simp) OnAxes.unit)
    rw [r _ (by intro t u; simp;exact ⟨fun e => m (e ▸ u),fun e => k (e ▸ u)⟩) _ v,idle,
      basisElt,basisElt,G.two,map_add,map_mul,vac_gen,zero_mul,zero_add,
      AlgHom.commutes,Algebra.algebraMap_self_apply]
    rfl
  intro Y w v
  have t : OnAxes {i | i ∈ Y} (term F Y.reverse) := term_in (fun i h => List.mem_reverse.mp h)
  rw [r _ (fun i h g => w i g h) _ t,idle] at v
  by_cases l : Y.Nodup
  · refine ⟨l,(criterion (A:=G) l).mp ?_⟩
    rwa [rootFlip,LinearEquiv.trans_apply,pairing_apply,Spin.inverse,
      from_empty (List.nodup_reverse.mpr l)]
  rw [repeat_zero F (X:=Y.reverse) (by simpa using l),map_zero,map_zero] at v
  contradiction

theorem oldMeasure (e : physical A = K) : Measures (run A []) K [] :=
  measure e (fun _ _ _ _ => rfl)


end NR15.Lith
