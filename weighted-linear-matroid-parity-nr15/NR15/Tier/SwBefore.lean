import NR15.Tier.SwColumn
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

theorem window_front (g : Segment r₀ color o b s)
    (d : Delayed d₀ ((r₀).price o) t p' G)
    (source : Above p' (G *ᵥ center s u₀) (a₀+t))
    (u : t ≤ L₀) (e : 0 ≤ l) :
    OneSide P₁ p' D₀ (L₀ - t + l) := by
  intro i j v
  rw [g.price,outerPrices]
  unfold exiting at v
  by_cases h : j = s
  · subst j
    rw [ite_eq_left rfl]
    rw [Repair.pivot_column] at v
    have z := source i v
    omega
  rw [ite_eq_right h]
  rw [unchanged_column _ _ h] at v
  have f := d.lower _ _ v
  have k := (r₀).delay_le o b j
  omega

theorem window_rest (g : Segment r₀ color o b s)
    (d : Rebound ((r₀).price o) p' d₀ t l G) (p : 0 ≤ t)
    (u : t ≤ L₀) (v : (D₀)⁻¹ j i ≠ 0) (e : j = s ∨ L₀ ≤ d₀ j) :
    p' i ≤ P₁ j + (L₀ - t + l) := by
  have a := g.formation.joined.zero
  have y : summed u₀ j = 0 := e.elim (fun r => r.symm ▸ a) (untouched g)
  rw [exiting,exit_same a y] at v
  have q := d i j v
  rw [g.price,outerPrices]
  split
  · subst j;split at q <;> omega
  rcases e with f|f
  · contradiction
  rw [ite_eq_left (u.trans f)] at q
  omega

end NR15.Radius
