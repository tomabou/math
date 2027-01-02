import NR15.Tier.IdLight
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

namespace March
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Light
variable {gate : Set (Fin n) → Bool → Prop}


def credit (κ : Replace.Packet F) (χ : Fin n → Bool) (gate : Set (Fin n) → Bool → Prop)
    (i : Fin n) (o b : ℕ) :=
  ∑ k ∈ Finset.range b, if i ∈ area n κ (o+k) ∧ gate (area n κ (o+k)) (χ (pin n κ (o+k)))
    then (κ.2.1.2 (o+k)).2.2.2.1.toNat else 0

theorem credit_add (κ : Replace.Packet F) (χ : Fin n → Bool) (gate : Set (Fin n) → Bool → Prop)
    (i : Fin n) (o b m : ℕ) :
    credit κ χ gate i o (b+m) = credit κ χ gate i o b + credit κ χ gate i (o+b) m := by
  simp only [credit,sum_range_add,Nat.add_assoc]

theorem current_set (v : Segment u color o b s) (e : k < b) (p : t < u.now o (k+1)) :
    before (u.delay o b) t ⊆ u.zone (o+k) := by
  intro i w
  apply (v.in_zone e).mpr
  exact le_of_not_gt fun g => p.not_ge ((u.now_mono o g).trans w)

theorem all_later (v : Segment r₀ (rowBits n y.rows) o b s)
    (e : k ≤ b) (p : Balanced (rowBits n y.rows) gate)
    (x : i ∈ before (d₀) t) (h : gate (before (d₀) t) (rowBits n y.rows s)) :
    (r₀).now o k ≤ t + credit y.tape (rowBits n y.rows) gate i o k := by
  induction k with
  | zero =>
    rw [Route.now_zero]
    have q : 0 ≤ t := ((r₀).now_nonneg o ((r₀).first o b i)).trans x
    exact le_add_of_le_of_nonneg q (Int.ofNat_nonneg _)
  | succ k ih =>
    have z := ih (Nat.le_of_succ_le e)
    by_cases r : t < (r₀).now o (k+1)
    swap
    · exact le_add_of_le_of_nonneg (le_of_not_gt r) (Int.ofNat_nonneg _)
    have u₁ : before (d₀) t ⊆ area n y.tape (o+k) := current_set v e r
    have y₁ : pin n y.tape (o+k) = s := v.same k e
    have w : gate (area n y.tape (o+k)) (rowBits n y.rows s) :=
      p _ _ u₁ (by intro g l;rw [g] at l;contradiction) h
    rw [Route.now_next,credit,sum_range_succ,y₁,ite_eq_left ⟨u₁ x,w⟩,Int.natCast_add,← add_assoc]
    exact add_le_add z le_rfl

end March
end NR15.Radius
