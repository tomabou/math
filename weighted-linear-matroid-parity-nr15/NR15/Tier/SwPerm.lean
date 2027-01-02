import NR15.Tier.SwThermal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
local notation "r₀" => Old.replay τ y H₀
local notation "u₀" => Route.columns r₀ o b
local notation "k₀" => onChildren (Route.owner r₀ (o+b)) (Route.contact r₀ o)

local notation "d₀" => Route.delay r₀ o b
local notation "J₀" => Uncut.change (adjusted s d₀ k₀ u₀) (Route.basis r₀ o)
open Skew.Hubs Phys.Reader.Collect Roll
variable {U H : Type} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}

variable {t : ℤ}
local notation "L₀" => Route.now r₀ o b
local notation "a₀" => Route.price r₀ o s
local notation "D₀" => exiting G s u₀
local notation "P₁" => Route.price r₀ (o+b)
local notation "Δ" => slack y.rows π init

local notation "q₀" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst z))))
local notation "Lx" => Route.zone r₀ o
local notation "old" => Route.owner r₀ o
local notation "P₀₀" => Route.price r₀ o
local notation "K₀" => adjusted s d₀ k₀ u₀
variable {w : Look A z P₀}

variable {h : During τ y π init H₀ o b s A z P₀ G t}

open Stages
variable {S : Finset (Fin n)} {Q : Fin n → ℤ}


theorem row_perm (u : IsUnit G)
    (z : ∀ i ∈ S, ∀ j, G i j ≠ 0 → j ∈ S) :
    ∃ e : Equiv.Perm (Fin n), (∀ i, G i (e i) ≠ 0) ∧ S.image e = S := by
  obtain ⟨f,g⟩ := perm_of_det (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp u))
  have h (i) : G i (f.symm i) ≠ 0 := by simpa using g (f.symm i)
  refine ⟨f.symm,h,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i r
    obtain ⟨j,v,rfl⟩ := mem_image.mp r
    exact z j v _ (h j)
  rw [card_image_of_injective _ f.symm.injective]

theorem carries_sum (u : IsUnit G)
    (z : Internal (fun i => i ∈ S) G) (h : Repair.Carries P Q G) :
    ∑ i ∈ S, P i ≤ ∑ i ∈ S, Q i := by
  obtain ⟨e,f,d⟩ := row_perm u (S:=S)
    (fun i m j a => Eq.mp (z i j a) m)
  calc
    _ = ∑ i ∈ S.image e, P i := by rw [d]
    _ = ∑ i ∈ S, P (e i) := sum_image e.injective.injOn
    _ ≤ _ := sum_le_sum (fun i _ => h i (e i) (f i))

end NR15.Radius
