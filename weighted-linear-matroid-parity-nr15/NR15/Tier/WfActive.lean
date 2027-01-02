import NR15.Tier.WfWitness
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

theorem active_local (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (g : Segment r₀ (rowBits n y.rows) o b s) (m : o+b ≤ y.count)
    (w : Footprint false κ γ (Recording.label τ) π' p' σ' J₀ D M)
    (x : ∀ i ∈ area n y.tape (o+(b-1)), init i = π i)
    (k : Pulls G M ((r₀).basis o))
    (fee : Tolls τ π')
    (u : IsUnit (D₀).det)
    (source : ∀ i, (D₀ *ᵥ axis F s) i ≠ 0 → a₀ + t ≤ p' i)
    (early : d₀ j < L₀) (ne : j ≠ s) (z : (D₀)⁻¹ j i ≠ 0) :
    p' i ≤ P₁ j + (L₀ - t) := by
  obtain ⟨β,T,A₀,h⟩ := take_prior a m H₀
  let v := (D₀)⁻¹ *ᵥ axis F i
  have e : D₀ *ᵥ v = axis F i := by dsimp only [v]; rw [mulVec_mulVec,mul_nonsing_inv _ u,one_mulVec]
  have f : v j ≠ 0 := by dsimp only [v];rw [Matrix.mulVec,dot_axis];exact z
  have b₀ := g.positive
  have last : (r₀).first o b j ≤ b-1 := by
    have p := (r₀).first_bound o b j
    have d : (r₀).first o b j ≠ b := fun r => early.ne (congrArg ((r₀).now o) r)
    omega
  have q := (g.in_zone (by omega : b-1 < b)).mpr last
  obtain ⟨_,_,_,_,a₁,a₂,a₃,Z,zz,eq,a₄⟩ := local_witness (κ:=y.tape) h.tape.taped
    (k:=o+(b-1)) (by rw [h.nodes];omega) (by omega) rfl (g.same _ (by omega)) x q ne f
  obtain ⟨_,B₀,_,h₁,t₁,r₁,_,_,e₁⟩ := w.saved
  have k₁ : Pulls D₀ (mat B₀) (mat A₀) := by
    rw [t₁,← h.basis,g.basis]
    exact k.comp (D:=changeAt s (summed u₀)) (fun _ => rfl)
  rw [← eq] at a₃
  have z₁ := compare_local h.tape.clean.built h.pairs a.toll h₁.clean.built w.pairs
    w.full fee k₁ ((h.correction a c g m).trans e₁.symm) r₁ source e zz (by rw [← a₄];exact a₂)
  have price : P₁ s = a₀ + L₀ := by rw [g.price,outerPrices,ite_eq_left rfl]
  omega

end NR15.Radius

