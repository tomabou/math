import NR15.Tier.SwBefore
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

theorem compare_window (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (g : Segment r₀ (rowBits n y.rows) o b s) (m : o+b ≤ y.count)
    (w : Footprint false κ γ (Recording.label τ) π' p' σ' J₀ D M)
    (x : ∀ i, init i ≤ π i + 8)
    (k : Pulls G M ((r₀).basis o))
    (fee : Tolls τ π') (e : 0 ≤ t) (u : t ≤ L₀)
    (v : Passage d₀ ((r₀).price o) a₀ (adjusted s d₀ k₀ u₀)
      (center s u₀) t p' G)
    (source : Above p' (G *ᵥ center s u₀) (a₀+t))
    (back : Rebound ((r₀).price o) p' d₀ t Δ G) :
    Window P₁ p' D₀ (L₀ - t + Δ) := by
  have b₀ := g.formation.joined
  obtain ⟨v₀,v₁⟩ := v.control b₀.separated b₀.initial
  have h : IsUnit D₀ := v₁.mul (change_unit b₀.zero)
  refine ⟨h,window_front g v₀ source u (slack_nonneg _ _ _),?_⟩
  intro j i z
  by_cases k₁ : j = s ∨ L₀ ≤ d₀ j
  · exact window_rest g back e u z k₁
  push Not at k₁
  exact active_back a c g m w x k fee ((Matrix.isUnit_iff_isUnit_det _).mp h)
    (by rw [exit_center];exact source) k₁.2 k₁.1 z

end NR15.Radius
