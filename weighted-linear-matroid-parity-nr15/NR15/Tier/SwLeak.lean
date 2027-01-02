import NR15.Tier.SwCold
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


theorem exit_local (z₀ : Internal (fun i => i ∈ S) G)
    (e : v s = 0) (a : s ∈ S) :
    ∀ i ∈ S, ∀ j, (G * changeAt s v)⁻¹ i j ≠ 0 → j ∈ S := by
  intro i u j k
  rw [Matrix.mul_inv_rev,invert_change e] at k
  obtain ⟨l,r,m⟩ := mul_trace k
  by_cases f : l = s
  · exact Eq.mp (internal_inverse z₀ l j m) (f ▸ a)
  have d : i = l := by
    by_contra w
    simp [changeAt,Matrix.vecMulVec_apply,Pi.single_eq_of_ne f,w] at r
  exact Eq.mp (internal_inverse z₀ l j m) (d ▸ u)

theorem leak_rate (u : s ∈ S) (m : 3 ≤ S.card) (l₀ : 0 ≤ l)
    (f : ∑ i ∈ S, P i ≤ ∑ i ∈ S, Q i) (z : IsUnit G)
    (r : ∀ i ∈ S, ∀ j, G i j ≠ 0 → j ∈ S)
    (k : ∀ i ∈ S, ∀ j, G i j ≠ 0 → Q j ≤ P i + l - t + if i = s then 2*t else 0)
    (t₀ : 0 ≤ t) : t ≤ 3*l := by
  obtain ⟨e,h,a⟩ := row_perm z r
  have cost : ∑ i ∈ S, P i ≤ ∑ i ∈ S, (P i + l - t + if i = s then 2*t else 0) := by
    apply f.trans
    calc
      _ = ∑ i ∈ S.image e, Q i := by rw [a]
      _ = ∑ i ∈ S, Q (e i) := sum_image e.injective.injOn
      _ ≤ _ := sum_le_sum (fun i y => k i y _ (h i))
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    sum_ite_eq',ite_eq_left u] at cost
  by_contra! y
  have p := mul_nonneg (by omega : 0 ≤ (S.card:ℤ)-3) (by omega : 0 ≤ t-l)
  nlinarith

end NR15.Radius
