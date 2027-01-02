import NR15.Tier.SvSteps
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
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

structure Mark (N : Endo) (L : Set I) (S : Set D) : Prop where
  nz : N ≠ 0
  nil : ∀ p, N (N p) = 0
  spur : Spur N L S

structure Stamp (Y L : Set I) (g : Spin B) (s : I → ℤ) (S : Set D) (d : ℤ) (N : Endo) : Prop where
  inside : Interior g L
  nonneg : 0 ≤ d
  degree : Degree s s (shift g (proj (L ∩ Y))) d N
  loc : Local N L
  guarded : ∀ x ∈ S, Guard N x
  dry : d = 0 → shift g (proj (L ∩ Y)) = proj (L ∩ Y) ∧ N = proj (L ∩ Y)
  wet : 0 < d → Mark N L S

theorem Stamp.source (u : Stamp Y L g s S d N) : Local (shift g (proj (L ∩ Y))) L :=
  ((proj_local _).more Set.inter_subset_left).conj u.inside.slice

theorem Stamp.adjust (u : Stamp Y L g s S d N) (eq : ∀ i ∈ L, s i = t i) :
    Stamp Y L g t S d N := {u with degree := u.degree.adjust u.source eq}

theorem Stamp.unsplit (h : Interior g L) (a : Scene S P₀ L) (n : ¬Divides Y L) :
    Stamp Y L g s S 0 (proj (L ∩ Y)) := by
  obtain e|e := not_not.mp n
  · rw [Set.inter_eq_self_of_subset_left e]
    refine ⟨h,le_rfl,?_,proj_local _,a.safe,?_,by omega⟩
    · rw [Set.inter_eq_self_of_subset_left e,shift_proj h]
      exact degree_proj _ _
    intro _
    rw [Set.inter_eq_self_of_subset_left e,shift_proj h]
    exact ⟨rfl,rfl⟩
  have k := Set.disjoint_iff_inter_eq_empty.mp e
  rw [k,proj_empty]
  refine ⟨h,le_rfl,?_,Local.zero,fun _ _ => Guard.zero _,?_,by omega⟩
  · rw [k,proj_empty,shift_zero,← proj_empty]
    exact degree_proj _ _
  intro _
  rw [k,proj_empty,shift_zero]
  exact ⟨rfl,rfl⟩

end NR15.Radius
