import NR15.Tier.SwLeak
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


def block (u : Route F n Y) (o : ℕ) (s : Fin n) : Finset (Fin n) :=
  univ.filter (fun i => u.owner o s = u.owner o i)

theorem block_mem : i ∈ block u o s ↔ u.owner o s = u.owner o i := by
  simp [block]

theorem block_delay (v : Segment u color o b s) (h : i ∈ block u o s) :
    u.delay o b i = 0 :=
  (v.same_time (block_mem.mp h)).symm.trans v.root_zero

theorem During.growth (h : During τ y π init H₀ o b s A z P₀ G t)
    (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (m : o+b ≤ y.count) (x : ∀ i, init i ≤ π i + 8)
    (z₁ : Cold (block r₀ o s) s P₀₀ A z G)
    (full : 3 ≤ (block r₀ o s).card) : t ≤ 3*Δ := by
  have e := slack_nonneg y.rows π init
  by_cases g : Δ < t
  · have j : ∀ i ∈ block r₀ o s, A.ofAxis s = A.ofAxis i := by
      intro i v
      apply h.joined a c m x
      rw [block_delay h.leg v,zero_add];exact g
    obtain ⟨u₁,k⟩ := z₁.hold j (by omega)
    have y₁ := h.window a c m x
    have v := h.leg.formation.joined.zero
    have l : s ∈ block r₀ o s := block_mem.mpr rfl
    refine leak_rate l full e k (Matrix.isUnit_nonsing_inv_iff.mpr y₁.unit)
      (exit_local u₁ v l) ?_ h.nonneg
    intro i d j nz
    by_cases w : i = s
    · subst i
      rw [ite_eq_left (rfl : s = s)]
      rw [exiting,exit_same v v] at nz
      have g := h.backward j s nz
      split at g <;> omega
    rw [ite_eq_right w]
    have f := y₁.back i j nz
    rw [h.leg.price,outerPrices,ite_eq_right w,block_delay h.leg d] at f
    omega
  omega

end NR15.Radius
