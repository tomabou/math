import NR15.Tier.SwIsland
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


theorem cold_sum (w : Look A z P₀) (u : w.guide.stage.level s ≠ 2)
    (t : 2 ≤ S.card) (r : ∀ i ∈ S, A.ofAxis s = A.ofAxis i) :
    ∑ i ∈ S, q₀ i ≤ ∑ i ∈ S, evalAt n (hopBack z).1.1.1.2 i := by
  have l (i) (a : i ∈ S) :
      w.guide.stage.pin i = w.guide.stage.pin s ∧
      w.guide.stage.level i = w.guide.stage.level s := by
    have g : w.guide.stage.pin i = w.guide.stage.pin s :=
      congrArg Subtype.val ((part_eq w u).mpr (r i a)).symm
    exact ⟨g,by rw [← w.guide.stage.common i,g,w.guide.stage.common]⟩
  have y : 0 ≤ ∑ i ∈ S, w.guide.velocity i := by
    by_cases h₀ : w.guide.stage.level s = 0
    · apply sum_nonneg
      intro i k
      rw [w.guide.speed,(l i k).2,h₀,ite_eq_left rfl]
    let a := w.guide.stage.pin s
    have g : (∑ i ∈ S, w.guide.velocity i) =
        ∑ i ∈ S, ((1:ℤ) - if i = a then 2 else 0) := by
      refine sum_congr rfl fun i k => ?_
      rw [w.guide.speed,(l i k).2,(l i k).1,ite_eq_right h₀,ite_eq_right u]
      unfold a
      split_ifs <;> grind
    rw [g,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq']
    split <;> omega
  rw [peel_price w]
  simp only [Look.price,Guide.advance,sum_add_distrib,← Finset.mul_sum]
  exact le_add_of_nonneg_right (mul_nonneg (Int.ofNat_nonneg _) y)

end NR15.Radius
