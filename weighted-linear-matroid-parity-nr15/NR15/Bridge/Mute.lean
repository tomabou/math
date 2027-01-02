import NR15.Bridge.Height
import NR53.RestartEmbed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}
open NR53.Repair.Actual NR53.Phys NR53.Wedge.Spin.Crop
variable {m : ℕ} {e : Fin n ↪ Fin m} {a₀ : Layout p S m} {a₁ : Layout p T n}
  {α₀ : Spin.Structure (Fin m)} {π₀ ρ₀ q₀ s₀ : Fin m → ℤ}
  {B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M₀ N₀ : Matrix (Fin m) (Fin m) F} {H₀ : Form F (Fin m → F)}
  {Z₀ : List (Fin m)} {P₀ : FamilyOut F (Fin m)} {b₀ : Bool}
  {D : Matrix (Fin n) (Fin n) F}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {φ : (Fin n → F) →ₗ[F] (Fin m → F)}
variable {τ ν : Reprice.Task (Ordinary.Name p T) n}
  {v : Addr} {l : Ordinary.Answer} {d k : ℕ} {x : Tableau F}
  {z : Front.Cabinet F} {q' : Fin n → ℤ}
  {B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open NR53.Branched.Restart
open scoped Classical

def usable (F : Type) [Field F] (τ : Reprice.Task (Ordinary.Name p T) n) (e : Fin n ↪ Fin m) :=
  (incl F e).comp (Wedge.mask F (active τ))

theorem usable_lifts (F : Type) [Field F] [DecidableEq F] (τ : Reprice.Task (Ordinary.Name p T) n)
    (e : Fin n ↪ Fin m) : Lifts (usable F τ e) e (Branched.layout τ) := by
  intro i
  rw [usable,LinearMap.comp_apply,mask_hit (real_active τ ⟨i,rfl⟩),incl_axis]

theorem usable_narrow (d : Repair.Carries (maskFee τ (q₀ ∘ e)) q D) :
    Narrow ((usable F τ e).comp (colsMap D)) q q₀ := by
  rw [usable,LinearMap.comp_assoc]
  apply Narrow.up
  intro i j u
  by_cases a : j ∈ active τ
  · change (if j ∈ active τ then colsMap D (axis F i) j else 0) ≠ 0 at u
    rw [ite_eq_left a] at u
    have k := narrow d i j u
    rwa [maskFee,ite_eq_right (show ¬dummyRow τ j from a)] at k
  change (if j ∈ active τ then colsMap D (axis F i) j else 0) ≠ 0 at u
  exact (u (ite_eq_right a)).elim

theorem usable_eq (a : α.zone = realm τ) (b : Built true α π q s P B)
    (h : (mat B₀).comp (incl F e) = (incl F e).comp (mat B)) :
    (mat B₀).comp (usable F τ e) = (usable F τ e).comp (mat B) := by
  have t : (mat B).comp (Wedge.mask F (active τ)) =
      (Wedge.mask F (active τ)).comp (mat B) := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change mat B (Wedge.mask F (active τ) (axis F i)) = Wedge.mask F (active τ) (mat B (axis F i))
    by_cases u : i ∈ active τ
    · rw [ mask_hit u,mask_mat b.confined a u]
    have k : i ∉ α.zone := fun y => u (real_active τ (a ▸ y))
    rw [mask_axis,ite_eq_right u,map_zero,
      b.confined.axis k,mask_axis,ite_eq_right u]
  rw [usable,← LinearMap.comp_assoc,h,LinearMap.comp_assoc,t,LinearMap.comp_assoc]


end NR15.Bridge
