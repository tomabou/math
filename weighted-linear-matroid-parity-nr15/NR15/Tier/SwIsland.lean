import NR15.Tier.SwGroup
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

theorem part_eq (w : Look A z P₀) (u : w.guide.stage.level i ≠ 2) :
    w.parts.ofAxis i = w.parts.ofAxis j ↔ A.ofAxis i = A.ofAxis j := by
  have z : ¬ w.res.full (A.ofAxis i) := mt (w.guide.hot i).mpr u
  constructor
  · intro h
    have p : w.guide.stage.pin i = w.guide.stage.pin j := congrArg Subtype.val h
    exact w.res.singleton (w.guide.group.mp (w.guide.joined.mp p)) z
  intro m
  apply Subtype.ext
  exact w.guide.joined.mpr (w.guide.group.mpr
    (show w.res.together (A.ofAxis i) (A.ofAxis j) from by rw [m];exact w.res.eqv.refl _))

theorem next_eq (w : Look A z P₀) (u : w.guide.stage.level i ≠ 2)
    (v : w.peel.hubs.ofAxis i = w.peel.hubs.ofAxis j) : A.ofAxis i = A.ofAxis j := by
  apply (part_eq w u).mp
  have h : w.peel.pin i = w.peel.pin j := congrArg Subtype.val v
  rw [← w.peel.parent i,← w.peel.parent j,h]

theorem tick_local (w : Look A z P₀) (u : w.guide.stage.level s ≠ 2) :
    Internal (fun i => A.ofAxis s = A.ofAxis i) (TickMatrix w) := by
  have q : Internal w.parts.ofAxis (slide w.guide) := by
    intro i j z
    rcases slide_cases w.guide z with rfl|⟨_,rfl,_⟩
    · rfl
    exact Subtype.ext (w.guide.stage.fixed i).symm
  have g := (unfold_internal (A:=w.parts) w.peel.coeff).comp q
  intro i j z
  dsimp only
  rw [← part_eq w u,← part_eq w u,g _ _ z]

end NR15.Radius
