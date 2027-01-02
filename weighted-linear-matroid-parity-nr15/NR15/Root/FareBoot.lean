import NR15.Root.FareJump

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}
variable (e : Band.Setup N Q G H z η ε)

variable {p' q' j' i' Z' n' t' l : ℕ}
local notation "kit₀" => Band.kit N Q G H
local notation "fee" => tally N Q G H m ε η
local notation "token" => ticket N Q G H m ε η
local notation "cost" => score N Q G H m ε η


variable {u a₀ a₁ : ℝ} {ur f r b : ℕ}

include e

theorem startup :
    Gate.Track.initialCost (plan N Q G H) (Band.rate Q H ε η) +
    ↑(16*N*Q+8:ℕ) + 1 ≤ fee 0 (10*(N*Q)) 0 := by
  have z := e.coins (N*Q)
  have t : (1:ℝ) ≤ (N:ℝ)*Q := by exact_mod_cast Nat.mul_pos e.positive (Nat.zero_lt_of_lt e.pos)
  push_cast at z
  refine le_trans ?_ (show budget N Q G H ε η 0 (10*(N*Q)) 0 ≤ fee 0 (10*(N*Q)) 0 from
    le_mul_of_one_le_left (e.budget_pos ..) (by exact_mod_cast show 0 < markup N Q G H m by unfold markup;positivity))
  unfold budget
  push_cast
  linarith only [e.initial,t,z]

theorem posted (room : m ≤ N) (g : p ≤ N) (h : q ≤ Q) {a₁ : ℝ}
    (pos : 0 ≤ a₁)
    (time : a₁ + potential kit₀ (Fare.level N Q G H ε η) c D a ≤
       Gate.Track.initialCost (plan N Q G H) (Fare.level N Q G H ε η).τ) :
    (↑(⌈a₁⌉₊ + Cargo.tariff m (allot Q H ε η) p q + (16*N*Q+8):ℕ):ℝ) +
      potential kit₀ (Fare.level N Q G H ε η) c D a ≤ cost 2 (10*(N*Q)) 0 := by
  have u := Haul.cost_step kit₀ g h
  have b : Haul.cost kit₀ p q ≤ 5*(N*Q) := by
    refine u.trans ?_
    change 4*Q*N+N*Q ≤ _
    exact le_of_eq (by ring)
  have bound : fee 0 (10*(N*Q)) 0 + token p q 0 ≤ cost 2 (10*(N*Q)) 0 := by
    change fee 0 (10*(N*Q)) 0 + fee 1 (1+8*Haul.cost kit₀ p q) 0 ≤ _
    unfold score
    rw [←tally_add]
    exact tally_mono e (by omega) (by omega) (by omega)
  rw [Fare.time] at time
  rw [Nat.cast_add,Nat.cast_add]
  refine le_trans ?_ bound
  linarith only [startup (m:=m) e,time,Nat.ceil_lt_add_one pos,
    Fare.extra (p:=p) (q:=q) e room]

theorem post_expand (e' : Band.Setup N Q G H z' η' ε) (inc : η ≤ η')
    (x : (n:ℝ) + potential kit₀ (Fare.level N Q G H ε η) c D a ≤ cost t Z i) :
    (n:ℝ) + potential kit₀ (Fare.level N Q G H ε η') c D a ≤ score N Q G H m ε η' t Z i := by
  rw [Fare.balance_expand e e']
  unfold score tally
  rw [Fare.budget_expand e e',mul_left_comm]
  exact le_trans (add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg n) (Fare.lift e inc)) le_rfl)
    (by rw [←mul_add];exact mul_le_mul_of_nonneg_left x (zero_le_one.trans (Fare.lift e inc)))

end NR15.Root.Fare
