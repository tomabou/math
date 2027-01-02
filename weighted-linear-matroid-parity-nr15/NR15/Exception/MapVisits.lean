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


def locally (s : ℕ) (f : Mem ℕ) (x : ℕ) := ((range s).filter (fun j => f j = x)).card

theorem sum_local (s r : ℕ) (f : Mem ℕ) :
    ∑ x ∈ range r, locally s f x ≤ s := by
  simp only [locally,sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le ..).trans_eq (card_range _)

theorem visit_bound (p : Profile n d N H b Q κ m w Z g) (x₀ : x < count (ars))
    (x₁ : row (ars) x = i.val) :
    (visits n κ i κ.1).card ≤ locally (count (ts)) (pivots κ (ars) (ts)) x := by
  have e (j : ℕ) (w₁ : j ∈ visits n κ i κ.1) :
      whereIs (ts) j < count (ts) ∧ row (ts) (whereIs (ts) j) = j := by
    obtain ⟨u,w₀⟩ := mem_filter.mp w₁
    have r := mem_range.mp u
    refine (times_ok _ _ _ _).right _ r ((time_hit r).mpr ?_)
    rw [group,Config.address p r,w₀,← x₁]
    exact ⟨(axis_valid x₀).2,(axis_valid x₀).1⟩
  apply card_le_card_of_injOn (whereIs (ts))
  · intro j t
    obtain ⟨f,u⟩ := e j t
    obtain ⟨v₀,h⟩ := mem_filter.mp t
    refine mem_filter.mpr ⟨mem_range.mpr f,?_⟩
    rw [pivots,tab_in _ _ f,u,Config.address p (mem_range.mp v₀),h,← x₁]
    exact (axes_ok ..).left _ x₀
  intro t h u h₁ c
  rw [← (e t h).2,← (e u h₁).2,c]


end NR15.Exception.Crew
