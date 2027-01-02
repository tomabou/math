import NR15.Height.Physical
import NR53.SpinNormal
import NR53.MaskWedge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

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

open NR15.Height
variable {J : Type} [DecidableEq J] [Fintype J]
  {H₀ : Form F (J → F)} {p₀ s₀ : J → ℤ}
  {f : (I → F) →ₗ[F] (J → F)} {Z₀ : List J}
  {B₀ : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}

def Narrow (f : (I → F) →ₗ[F] (J → F)) (p : I → ℤ) (p₀ : J → ℤ) :=
  ∀ i j, f (axis F i) j ≠ 0 → p₀ j ≤ p i

theorem send (h : Narrow f p p₀) (v : Exposure p 0 w 0 x y) :
    ∃ t, Exposure p₀ 0 w 0 (push f x) t := by
  let g := Matrix.toLin' (Matrix.of fun j i => if p₀ j = p i then f (axis F i) j else 0)
  refine ⟨_,v.transport (g:=g) ?_⟩
  intro i
  apply Exposure.vector (fun j a => ⟨h i j a,rfl⟩)
  intro j
  simp [g,Matrix.toLin'_apply,axis,Matrix.mulVec_single]

def read (H₀ : Form F (J → F)) (H : Form F (I → F))
    (f : (I → F) →ₗ[F] (J → F)) (Z₀ : List J) : D →ₗ[F] F :=
  (observe H₀ Z₀).comp ((pairing H₀).symm.toLinearMap.comp
    ((Wedge.push f).toLinearMap.comp H.C))

theorem receive (a : Legal p₀ s₀ H₀) (b : Legal p s H) (h : Narrow f p p₀)
    (v : read H₀ H f Z₀ (term F X) ≠ 0) :
    0 ≤ weight p X + weight p₀ Z₀ := by
  have r : Filters (pairing H₀) p₀ 0 p₀ 0 := by
    have j : Legal p₀ 0 H₀ := fun i j z => ⟨(a i j z).1,by simp⟩
    exact fun _ _ _ _ e => ⟨_,e.contract j.zero_slack⟩
  obtain ⟨t,w⟩ := send h (((Exposure.of_term (F:=F) p s X).contract b.zero_slack).forget_side)
  obtain ⟨u,c⟩ := r.reverse w
  have m := (((Exposure.of_term (F:=F) p₀ s₀ Z₀.reverse).forget_side.product c).contract
    (show Legal p₀ 0 H₀ from fun i j z => ⟨(a i j z).1,by simp⟩).zero_slack).scalar.1 v
  rw [add_comm]
  simpa [weight] using m.1


end NR15.Bridge
