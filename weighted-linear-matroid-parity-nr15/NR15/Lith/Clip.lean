import NR15.Height.Physical
import NR53.TightUnique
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

structure Clip (p s : I → ℤ) (j : I) (w b : ℤ) (y z : D) : Prop where
  top : focus j z = z
  nil : vac z = if w = 0 ∧ b = 0 then vac y else 0
  pair : ∀ i, response (coord F j) z i =
    if p j + p i = w ∧ s j + s i = b then response (coord F j) y i else 0

theorem clip_self (e : Exposure p s w b x y) (h : focus j y = y) :
    Clip p s j w b y y := by
  refine ⟨h,?_,?_⟩
  · split
    · rfl
    exact not_ne_iff.mp (mt e.read_zero (by assumption))
  intro i
  split
  · rfl
  exact not_ne_iff.mp (mt (e.read_pair j i) (by assumption))

theorem clip_off (e : Exposure p s w' b' x y) (h : ¬(w' = w ∧ b' = b)) (j : I) :
    Clip p s j w b y 0 := by
  refine ⟨map_zero _,?_,?_⟩
  · rw [map_zero]
    split
    next m =>
      symm
      exact not_ne_iff.mp (fun r => h ⟨(e.read_zero r).1.trans m.1.symm,
        (e.read_zero r).2.trans m.2.symm⟩)
    rfl
  intro i
  rw [map_zero,Pi.zero_apply]
  split
  next m =>
    symm
    exact not_ne_iff.mp (fun r => h ⟨(e.read_pair j i r).1.symm.trans m.1,
      (e.read_pair j i r).2.symm.trans m.2⟩)
  rfl

theorem Clip.only (r₁ : Clip p s j w b x y) (r₂ : Clip p s j w b x z) :
    y = z := by
  have h : response (coord F j) y = response (coord F j) z :=
    funext fun i => (r₁.pair i).trans (r₂.pair i).symm
  have v := r₁.nil.trans r₂.nil.symm
  conv_lhs => rw [← r₁.top]
  conv_rhs => rw [← r₂.top]
  rw [focus_def,focus_def,h,v]


end NR15.Lith
