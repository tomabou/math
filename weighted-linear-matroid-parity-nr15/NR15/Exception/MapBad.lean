import NR15.Exception.Dimensions

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w


def localBad (D : Directory) (bad : Finset ℕ) :=
  (range (count D)).filter (fun j => row D j ∈ bad)

theorem time_inj (x₀ : x < count (ts)) (y₀ : y < count (ts)) (c₀ : row (ts) x = row (ts) y) :
    x = y := by
  have e := times_ok a v κ w
  rw [← e.left _ x₀,← e.left _ y₀,c₀]

variable (p : Profile n d N H b Q κ m w Z g)
include p

theorem bad_cap (h : ∀ i, (bad.filter (fun j => g (tip j) = i)).card ≤
    2000 * quantity Z g i ^ 3) (a : ℕ) (i : Fin n) :
    (localBad (timesId a κ w i.val) bad).card ≤ 2000 * quantity Z g i ^ 3 := by
  apply le_trans _ (h i)
  apply card_le_card_of_injOn (row (timesId a κ w i.val))
  · intro j r
    obtain ⟨t,b⟩ := mem_filter.mp r
    obtain ⟨z,c,_⟩ := time_valid (mem_range.mp t)
    rw [Config.label p z] at c
    exact mem_filter.mpr ⟨b,Fin.ext c⟩
  exact fun _ r _ q => time_inj (mem_range.mp (mem_filter.mp r).1)
    (mem_range.mp (mem_filter.mp q).1)

theorem row_bound (x₀ : x < count (ars)) (x₁ : row (ars) x = i.val) (bad : Finset ℕ) :
    ((range (count (ts)) \ localBad (ts) bad).filter
      (fun t => coeff κ (ars) (ts) t x ≠ 0)).card ≤ (remainder n κ bad i).card := by
  apply card_le_card_of_injOn (row (ts))
  · intro j r
    obtain ⟨z,u⟩ := mem_filter.mp r
    obtain ⟨e,l₀⟩ := mem_sdiff.mp z
    have e₀ := mem_range.mp e
    have y := (time_valid e₀).1
    rw [coeff,rectangle_in _ e₀ x₀,x₁,Config.value p y,neg_ne_zero] at u
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr y,fun t => l₀ (mem_filter.mpr ⟨e,t⟩)⟩,u⟩
  intro j r k w₀
  exact time_inj (mem_range.mp (mem_sdiff.mp (mem_filter.mp r).1).1)
    (mem_range.mp (mem_sdiff.mp (mem_filter.mp w₀).1).1)


end NR15.Exception.Crew
