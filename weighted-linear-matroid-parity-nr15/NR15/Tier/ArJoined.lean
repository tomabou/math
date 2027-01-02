import NR15.Tier.ArPlan
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P


open Splice

def hit (X : Strip F) (μ : Fin n → Prop) (i : Fin n) (k : ℕ) :=
  Reel.flagged X.1 μ (Runs.tip X.2.1 k) ∧ i ∈ Old.area n X.1 (Runs.tip X.2.1 k)

def depth (X : Strip F) (μ : Fin n → Prop) (i : Fin n) :=
  ∑ k ∈ range X.2.1.1, if hit X μ i k then 1 else 0

variable {X Y : Strip F}
theorem depth_le (X : Strip F) (μ : Fin n → Prop) (i : Fin n) :
    depth X μ i ≤ X.2.1.1 := by
  rw [depth,← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact (card_filter_le ..).trans (card_range _).le

theorem depth_zero (x₀ : ∀ k < X.2.1.1, ¬ hit X μ i k) :
    depth X μ i = 0 := by
  exact sum_eq_zero fun k v => ite_eq_right (x₀ _ (mem_range.mp v))

theorem depth_empty (n : ℕ) [NeZero n] (μ : Fin n → Prop) (i : Fin n) :
    depth (vacant F n) μ i = 0 := by
  exact Nat.eq_zero_of_le_zero (depth_le ..)

theorem hits_by_flag {κ' : Replace.Packet F}
    (u : κ.2.1.2 k = κ'.2.1.2 l) :
    (Reel.flagged κ μ k ∧ i ∈ zone k) ↔ (Reel.flagged κ' μ l ∧ i ∈ Old.area n κ' l) := by
  have v : zone k = Old.area n κ' l := by
    ext i
    change (κ.2.1.2 k).2.2.2.2 i.val = true ↔ (κ'.2.1.2 l).2.2.2.2 i.val = true
    rw [u]
  simp only [Reel.flagged,v]

theorem depth_join (x₀ : Sound n X) (y₀ : Sound n Y) (μ : Fin n → Prop) (i : Fin n) :
    depth (Splice.join X Y) μ i = depth X μ i + depth Y μ i := by
  have a (k : ℕ) (b : k < X.2.1.1) : hit (Splice.join X Y) μ i k ↔ hit X μ i k := by
    rw [hit,hit,tip_left _ b]
    exact hits_by_flag (flag_left Y (x₀.blocks.room b))
  have c (k : ℕ) (b : k < Y.2.1.1) :
      hit (Splice.join X Y) μ i (X.2.1.1+k) ↔ hit Y μ i k := by
    rw [hit,hit,tip_right x₀ y₀ b]
    exact hits_by_flag (flag_right X (y₀.blocks.room b))
  unfold depth
  change ∑ k ∈ range (X.2.1.1+Y.2.1.1), _ = _
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun k e => if_congr (a k (mem_range.mp e)) rfl rfl
  exact sum_congr rfl fun k e => if_congr (c k (mem_range.mp e)) rfl rfl

theorem heightBound (h : ∀ i, depth X μ i ≤ H) : HeightBound X.1 X.2.1 μ H := by
  intro i
  have r := h i
  rw [depth,← sum_filter,sum_const,smul_eq_mul,mul_one] at r
  refine le_trans (card_le_card ?_) r
  intro k e
  have q := mem_filter.mp e
  exact mem_filter.mpr ⟨q.1,q.2⟩


theorem HeightBound.mono {h : ℕ} (v : HeightBound κ D μ H) (b : H ≤ h) :
    HeightBound κ D μ h := fun i => (v i).trans b

end NR15.Hull
