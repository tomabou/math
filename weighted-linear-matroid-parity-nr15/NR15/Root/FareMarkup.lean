import NR15.Root.FareBid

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

variable (e' : Band.Setup N Q G H z' η' ε) (inc : η ≤ η')
local notation "λ₁" => ratio Q H ε η η'
local notation "a₁" => level N Q G H ε η
local notation "a₂" => level N Q G H ε η'
local notation "v" => kit N Q G H

variable {g₀ : Cargo.Desk F} {a' : Cache F} {c' : Gate.Board}
local notation "cost" => Haul.cost v p q
local notation "request" => (1+8*cost)
local notation "charge" => budget N Q G H ε η 1 request P.card
local notation "bird" => Band.rate Q H ε η
local notation "X" => allot Q H ε η

def markup (N Q G H m : ℕ) := (Haul.rounds (kit N Q G H)+2)*(TF.scale m+3)
include e
theorem bound_amount (f : Fits Q z g₀.1.1.1) (d : g₀.1.2 ≤ N) :
    (Haul.rounds v +1:ℝ)*Haul.amount v a₁ g₀ X p q P + 1 ≤
      markup N Q G H g₀.1.2 * charge := by
  have a : (8*N+8:ℝ) ≤ charge := low e
  have b : 0 ≤ charge := e.budget_pos _ _ _
  have y : Haul.amount v a₁ g₀ X p q P ≤ (TF.scale g₀.1.2 + 2:ℝ)*charge := by
    have t := e.attempt f P request
    have s := Fare.work (p:=p) (q:=q) (i:=P.card) e d
    unfold Haul.amount
    rw [time]
    change ((4*N + Stroll.work _ _ _ _ + 4:ℕ):ℝ) +
      Gate.Track.search (plan N Q G H) _ _ _ _ ≤ _
    push_cast
    linarith only [a,s,t]
  unfold markup
  push_cast
  linarith only [mul_le_mul_of_nonneg_left y
      (show 0 ≤ (Haul.rounds v +1:ℝ) by positivity),
    a,show (0:ℝ) ≤ N by positivity,
    show 0 ≤ (Haul.rounds v:ℝ)*charge by positivity,
    show 0 ≤ (TF.scale g₀.1.2:ℝ)*charge by positivity]

theorem bound_update (f : Fits Q z D) (f' : Fits Q z D') (m : ℕ) :
    Gate.Track.succeeding v a₁ D D' P request + (3*N + 4:ℝ) ≤
      markup N Q G H m * charge := by
  have s := Fare.success e f f' P request
  have t := search_nonneg (P:=P) (n:=request) e f
  have a : (8*N+8:ℝ) ≤ charge := low e
  have b : 0 ≤ charge := e.budget_pos _ _ _
  have q : 2 ≤ markup N Q G H m :=
    le_trans (Nat.le_add_left ..) (Nat.le_mul_of_pos_right _ (by omega))
  have y := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ markup N Q G H m by exact_mod_cast q) b
  linarith only [a,s,t,y,show (0:ℝ) ≤ N by positivity]

end NR15.Root.Fare
