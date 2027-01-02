import NR15.Tier.SwPairs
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

variable {Z Z' : List (Fin n)} {init : Fin n → ℤ}

theorem small (h : Z.Nodup) (u : -2 ≤ weight (tones n a) Z) :
    Z.toFinset.card ≤ 2*a+2 := by
  let X := Z.toFinset.filter fun i => i.val < a
  have e : X.card ≤ a := by
    rw [← Finset.card_range a]
    apply Finset.card_le_card_of_injOn Fin.val
    · exact fun i v => mem_range.mpr (mem_filter.mp v).2
    exact Fin.val_injective.injOn
  have t : weight (tones n a) Z = 2*X.card - (Z.toFinset.card:ℤ) := by
    rw [weight,← List.sum_toFinset _ h]
    have w (i : Fin n) : tones n a i = (if i.val < a then 2 else 0) - 1 := by
      by_cases z : i.val < a <;> simp [tones,Branched.signs,rowBits,z]
    simp_rw [w]
    rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm]
  omega

def widthDiff (π init : Fin n → ℤ) : ℕ :=
  (univ.filter fun i => π i ≠ init i).card

def slack (a : ℕ) (π init : Fin n → ℤ) : ℤ :=
  8 * (min (widthDiff π init) (2*a+2):ℕ)

theorem slack_nonneg (a : ℕ) (π init : Fin n → ℤ) : 0 ≤ slack a π init := by
  unfold slack;positivity

theorem slack_upper (u : ∀ i, init i ≤ π i + 8)
    (h : Z.Nodup) (w : -2 ≤ weight (tones n a) Z) :
    weight init Z ≤ weight π Z + slack a π init := by
  let X := Z.toFinset.filter fun i => π i ≠ init i
  have g : X.card ≤ widthDiff π init :=
    Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ _))
  have f : X.card ≤ 2*a+2 := (Finset.card_le_card (filter_subset _ _)).trans (small h w)
  have d : weight init Z - weight π Z ≤ (∑ _ ∈ X, (8:ℤ)) := by
    rw [weight,weight,← List.sum_toFinset _ h,← List.sum_toFinset _ h,← sum_sub_distrib]
    unfold X;rw [sum_filter]
    apply sum_le_sum
    intro i _
    have := u i
    split <;> omega
  rw [sum_const,nsmul_eq_mul] at d
  rw [slack];omega

end NR15.Radius
