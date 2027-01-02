import NR15.Lith.Scalars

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

theorem Quiet.scale (u : Quiet f α π p s B X) (a : F) :
    Quiet (a • f) α π p s B X := by
  intro x h w b r z t
  rw [LinearMap.smul_apply,u x h w b r z t,smul_zero]

theorem Quiet.root (h : Built b₀ α π p s P B) (u : Legal p s H) (a : Away α Z)
    (m : weight π X + weight p Z ≤ 0) :
    Quiet (run (forestForm H B) (X++Z)) α π p s B X := by
  intro x _ w b c _ v
  have k : OnAxes α.zoneᶜ (term F Z.reverse) :=
    term_in (fun i e => a i (List.mem_reverse.mp e))
  rw [per,← forestForm_vac H h.operator h.confined.one,List.reverse_append,
    show term F (Z.reverse++X.reverse) = _ from word_append _ _ _,mul_assoc,
    h.confined.remote.product k]
  have r := ((Exposure.of_term p s Z.reverse).product v).contract u.zero_slack
  by_contra o
  have i := (r.scalar.1 o).1
  have j : weight p Z.reverse = weight p Z := by simp [weight]
  have t := r.scalar.2
  rw [ite_eq_left (by omega),mul_zero,map_zero,map_zero] at t
  exact o t.symm

theorem old (h : Built b₀ α π p s P B) (u : Legal p s H) :
    Quiet (run (forestForm H B) []) α π p s B [] :=
  Quiet.root (X:=[]) (H:=H) (Z:=[]) h u (by simp [Away]) (by simp [weight])


end NR15.Lith
