import NR15.Flag.RTPath
import Mathlib.Data.Int.Interval

/-! Aggregate the endpoint potential over any finite set of levels.
Although each level counts both endpoints, a unit change only affects
two levels, so the discounted price is still monotone. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Skew NR15.Height NR15.Tier.Track Module
open Finset
open scoped Classical
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Wedge.Ext F (I → F)
variable {θ η : Option ℤ} {a b l w u d : ℤ}
  {p q s π ρ : I → ℤ} {X Y Z : List I}
variable [DecidableEq I] [Fintype I]
variable {x y z : Wedge.Ext F (I → F)} {A : Form F (I → F)} {L : Set I}
  {α β : Spin.Structure I} {H : Form F (I → F)}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {P : FamilyOut F I} {r : Bool}

variable {S : Finset ℤ} {i j k : I} {v : I → F} {h : v j = 1}

def rebate (S : Finset ℤ) (a u : ℤ) := ∑ t ∈ S, level (some (t-a)) u

def marks (S : Finset ℤ) (a u l : ℤ) := ∑ t ∈ S, meet (some (t-a)) u l

theorem rebate_bounds (S : Finset ℤ) (a u : ℤ) :
    0 ≤ rebate S a u ∧ rebate S a u ≤ 2*(S.card:ℤ) := by
  refine ⟨sum_nonneg (fun _ _ => (level_bound ..).1),?_⟩
  have v := sum_le_sum (s:=S) fun t _ => (level_bound (some (t-a)) u).2
  simpa [rebate,mul_comm] using v

theorem rebate_step (S : Finset ℤ) (a u : ℤ) :
    rebate S a (u+1) ≤ rebate S a u + 2 := by
  have e (t : ℤ) :
      level (some (t-a)) (u+1) - level (some (t-a)) u =
        (if t = a+u then (1:ℤ) else 0) + (if t = a+u+1 then 1 else 0) := by
    simp only [Height.level]
    omega
  have y : rebate S a (u+1) - rebate S a u ≤ 2 := by
    unfold rebate
    rw [←sum_sub_distrib]
    simp only [e,sum_add_distrib,sum_ite_eq']
    omega
  omega

theorem rebate_mono (S : Finset ℤ) (a : ℤ) (v : u ≤ b) :
    5*u - rebate S a u ≤ 5*b - rebate S a b := by
  induction b, v using Int.leInduction with
  | base => exact le_rfl
  | succ b s ih =>
    have := rebate_step S a b
    omega

theorem stays (S : Finset ℤ) (a u l : ℤ) :
    rebate S (a+l) (u-l) = rebate S a u := by
  apply sum_congr rfl
  intro t _
  rw [show some (t-(a+l)) = lower (some (t-a)) l by simp [Height.lower];omega,same]

theorem rises (S : Finset ℤ) (a u : ℤ) (h : 0 < l) :
    rebate S a u + marks S a u l ≤ rebate S (a+l) (u+l) := by
  unfold rebate marks
  rw [←sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [show some (t-(a+l)) = lower (some (t-a)) l by simp [Height.lower];omega]
  exact gain _ _ h

theorem mark_limit (S : Finset ℤ) (a u : ℤ) (h : 0 < l) :
    marks S a u l ≤ 2*l+1 := by
  have e (t : ℤ) : meet (some (t-a)) u l =
      if t ∈ Icc (a+u) (a+u+2*l) then 1 else 0 := by
    simp only [meet,mem_Icc]
    omega
  unfold marks
  simp only [e,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have y := card_le_card (show S.filter (· ∈ Icc (a+u) (a+u+2*l)) ⊆
      Icc (a+u) (a+u+2*l) from fun _ g => (mem_filter.mp g).2)
  rw [Int.card_Icc] at y
  omega

end NR15.Flag.RT
