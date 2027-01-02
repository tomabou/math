import NR15.Exception.Ready

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {Z J : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "Γ" => orderTag n κ

open NR53.Skew NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Hull NR15.Root.Slice NR15.Flag.RT
variable {χ : Fin n → Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {L : Layers} {η : Replace.Packet F} {P : Fin n → ℤ} {v x y : ℕ}
local notation "tip" => Old.pin n κ
local notation "zone" => Old.area n κ
local notation "lo₀" => start L
local notation "hi₀" => stop L
local notation "φ" => compact n κ L p₀
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "loc" => address n L p₀
local notation "Δ" => Old.delta n (compact n κ L p₀)


theorem fibres {α β : Type*} [DecidableEq β] {S : Finset α} {T : Finset β}
    (f : α → β) (k : ℕ) (h : ∀ t ∈ S, f t ∈ T)
    (r : ∀ j ∈ T, (S.filter (fun i => f i = j)).card ≤ k) :
    S.card ≤ T.card*k := by
  have e : S.filter (fun i => f i ∈ T) = S := filter_true_of_mem h
  rw [← e,← sum_card_fiberwise_eq_card_filter S T f]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum r

def marks (κ : Replace.Packet F) (Z : Finset (Fin n)) (t : ℕ) :=
  Z.filter ((orderTag n κ).zone t)

def visits (n : ℕ) [NeZero n] (κ : Replace.Packet F) (i : Fin n) (t : ℕ) :=
  (range t).filter (fun k => Old.pin n κ k = i)

theorem visit_le (κ : Replace.Packet F) (i : Fin n) (v : k ≤ l) :
    visits n κ i k ⊆ visits n κ i l :=
  filter_subset_filter _ (range_mono v)

theorem visit_lt (u : k ≤ t) (v : t < l) (a : tip t = i) :
    (visits n κ i k).card < (visits n κ i l).card := by
  refine card_lt_card ⟨visit_le _ _ (u.trans v.le),fun r => ?_⟩
  have s := r (show t ∈ visits n κ i l from mem_filter.mpr ⟨mem_range.mpr v,a⟩)
  exact u.not_gt (mem_range.mp (mem_filter.mp s).1)

def gaps (L : Layers) (bad : Finset ℕ) : Finset ℕ :=
  (range L.1).filter (fun t => ∃ k ∈ bad, start L t ≤ k ∧ k ≤ stop L t)

def remainder (n : ℕ) [NeZero n] (κ : Replace.Packet F) (bad : Finset ℕ) (i : Fin n) :=
  (range κ.1 \ bad).filter (fun t => Old.delta n κ t i ≠ 0)


end NR15.Exception
