import NR15.Tier.WgChild
import NR15.Tier.WgSpeed
import NR15.Tier.WfActive
import NR15.Tier.SwDuring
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

local notation "new" => Route.owner r₀ (o+b)
local notation "fine" => fun i => Route.price r₀ o i +
  (ite (Quiet (Route.owner r₀ o) π init i) 0 (slack y.rows π init))


theorem exact_begin (w : Window P₀₀ p' G Δ) (u : Exact old π init P₀₀ p' G) :
    Rebound (fine) p' d₀ 0 0 G := by
  intro i j t
  dsimp only
  have := w.back j i t
  by_cases h : Quiet old π init j
  · have := u j i h t;split_ifs <;> omega
  split_ifs <;> omega

theorem exact_end (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (g : Segment r₀ (rowBits n y.rows) o b s) (m : o+b ≤ y.count)
    (w : Footprint false κ γ (Recording.label τ) π' p' σ' J₀ D M)
    (k : Pulls G M ((r₀).basis o))
    (fee : Tolls τ π') (h : IsUnit D₀)
    (source : Above p' (G *ᵥ center s u₀) (a₀+L₀))
    (back : Rebound (fine) p' d₀ L₀ 0 G) :
    Exact new π init P₁ p' D₀ := by
  intro j i q z
  have e : Quiet old π init j := fun a t => q _ (g.together t le_rfl)
  have b₀ := g.positive
  by_cases k₁ : j = s ∨ L₀ ≤ d₀ j
  · have f := g.formation.joined.zero
    have yh : summed u₀ j = 0 := k₁.elim (fun r => r.symm ▸ f) (untouched g)
    rw [exiting,exit_same f yh] at z
    have r := back i j z
    dsimp only at r
    rw [ite_eq_left e] at r
    rw [g.price,outerPrices]
    have := (r₀).now_nonneg o b
    split
    · subst j;split at r <;> omega
    rcases k₁ with f|f
    · contradiction
    rw [ite_eq_left f] at r
    omega
  push Not at k₁
  have b₁ : (r₀).first o b j < b := by
    have d : (r₀).first o b j ≠ b := fun r => k₁.2.ne (congrArg ((r₀).now o) r)
    have := (r₀).first_bound o b j
    omega
  have x (i) (w : i ∈ area n y.tape (o+(b-1))) : init i = π i := by
    have m₀ := (g.in_zone (i:=i) (by omega : b-1 < b)).mp w
    exact q _ ((g.class_iff le_rfl).mpr (.inr ⟨by omega,b₁⟩))
  have y := active_local a c g m w x k fee ((Matrix.isUnit_iff_isUnit_det _).mp h)
    (by rw [exit_center];exact source) k₁.2 k₁.1 z
  simpa only [sub_self,add_zero] using y

end NR15.Radius
