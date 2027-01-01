import FastLDMI.Blocking.Pipe.Series.Prepared

/-! The local record pays for two refreshes and a period after scaling their rational charges to ℕ. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

structure Consumption (x : Curve.Schedule) (C : ℕ) (m m' : State d K)
    (cost columns orders successes labels : ℕ) : Prop where
  charged : ∃ check work,
    cost + Wall.capital C d.capacity d.globalRank m'.cache ≤
      Wall.capital C d.capacity d.globalRank m.cache + check + work +
        2000*C*(d.levels*supportCost d)*successes +
        4400*C*(d.capacity*d.globalRank*labels) ∧
    check*meterScale d + Screen.total (checkCost x C) d.successes m'.pages ≤
      refreshBudget d (checkCost x C) 4 columns +
        Screen.total (checkCost x C) d.successes m.pages ∧
    work*d.bulk ≤ 50000000000000*Fuel.tariff d x C*(orders+d.trail)

theorem funds (a : Numeric.Rates x C d) {work check tally : ℕ}
    (g : work*d.bulk ≤ check*d.bulk + fees d x C tally) :
    (work-check+10000*d.capacity)*d.bulk +
      227000*Fuel.tariff d x C*(0+d.trail) ≤
        50000000000000*Fuel.tariff d x C*(tally+d.trail) := by
  have u : (work-check)*d.bulk ≤ fees d x C tally := by rw [Nat.sub_mul];omega
  have r := Fuel.levy a
  have z := Nat.le_mul_of_pos_right (Fuel.tariff d x C) (positive_trail a.shape)
  unfold fees at u
  rw [add_mul]
  ring_nf at u r z ⊢
  omega

theorem allowance (d : Curve.Sizes) (t k u : ℕ) (m : k ≤ u) :
    refreshBudget d t 2 k + refreshBudget d t 2 0 ≤ refreshBudget d t 4 u := by
  have := Nat.mul_le_mul_left (marking d t) m
  simp only [refreshBudget]
  ring_nf at this ⊢
  omega

end Archive

end
end FastLDMI.Blocking.Tree
