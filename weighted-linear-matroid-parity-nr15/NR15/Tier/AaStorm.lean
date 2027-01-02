import NR15.Tier.YePath
import NR15.Exception.Solver
import NR15.Flag.RTSensed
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


variable {cell : Fin n → Fin n}

def routedHit (X : Strip F) (μ : Fin n → Prop) (cell : Fin n → Fin n) (i : Fin n) (k : ℕ) :=
  ∃ j ∈ Old.area n X.1 (Runs.tip X.2.1 k), μ j ∧ cell j = i
def routedDepth (X : Strip F) (μ : Fin n → Prop) (cell : Fin n → Fin n) (i : Fin n) :=
  ∑ k ∈ range X.2.1.1, if routedHit X μ cell i k then 1 else 0

variable {X Y : Strip F}
theorem routedDepth_le (X : Strip F) (μ : Fin n → Prop) (cell : Fin n → Fin n) (i : Fin n) :
    routedDepth X μ cell i ≤ X.2.1.1 := by
  rw [routedDepth,← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact (card_filter_le ..).trans (card_range _).le

theorem routedDepth_zero (x₀ : ∀ k < X.2.1.1, ¬ routedHit X μ cell i k) :
    routedDepth X μ cell i = 0 := by
  exact sum_eq_zero fun k v => ite_eq_right (x₀ _ (mem_range.mp v))

theorem routedDepth_empty (n : ℕ) [NeZero n] (μ : Fin n → Prop) (cell : Fin n → Fin n) (i : Fin n) :
    routedDepth (vacant F n) μ cell i = 0 := by
  exact Nat.eq_zero_of_le_zero (routedDepth_le ..)

theorem routedAgree {κ' : Replace.Packet F}
    (u : κ.2.1.2 k = κ'.2.1.2 l) :
    (∃ j ∈ zone k, μ j ∧ cell j = i) ↔ (∃ j ∈ Old.area n κ' l, μ j ∧ cell j = i) := by
  have v : zone k = Old.area n κ' l := by
    ext i
    change (κ.2.1.2 k).2.2.2.2 i.val = true ↔ (κ'.2.1.2 l).2.2.2.2 i.val = true
    rw [u]
  rw [v]

theorem routedDepth_join (x₀ : Sound n X) (y₀ : Sound n Y) (μ : Fin n → Prop) (cell : Fin n → Fin n) (i : Fin n) :
    routedDepth (Splice.join X Y) μ cell i = routedDepth X μ cell i + routedDepth Y μ cell i := by
  have a (k : ℕ) (b : k < X.2.1.1) : routedHit (Splice.join X Y) μ cell i k ↔ routedHit X μ cell i k := by
    rw [routedHit,routedHit,tip_left _ b]
    exact routedAgree (flag_left Y (x₀.blocks.room b))
  have c (k : ℕ) (b : k < Y.2.1.1) :
      routedHit (Splice.join X Y) μ cell i (X.2.1.1+k) ↔ routedHit Y μ cell i k := by
    rw [routedHit,routedHit,tip_right x₀ y₀ b]
    exact routedAgree (flag_right X (y₀.blocks.room b))
  unfold routedDepth
  change ∑ k ∈ range (X.2.1.1+Y.2.1.1), _ = _
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun k e => if_congr (a k (mem_range.mp e)) rfl rfl
  exact sum_congr rfl fun k e => if_congr (c k (mem_range.mp e)) rfl rfl


theorem routedDepth_bound (x₀ : Sound n X)
    (e : ∀ t < X.1.1, ∀ i ∈ Old.area n X.1 t, cell i = cell (Old.pin n X.1 t))
    (μ : Fin n → Prop) (i : Fin n) :
    ((range X.2.1.1).filter fun u => cell (Old.pin n X.1 (Runs.tip X.2.1 u)) = i ∧
      Reel.flagged X.1 μ (Runs.tip X.2.1 u)).card ≤ routedDepth X μ cell i := by
  rw [routedDepth,← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_card
  intro t h
  obtain ⟨m,g,j,v,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨m,j,v,b,(e _ (x₀.blocks.room (mem_range.mp m)) j v).trans g⟩

end NR15.Hull

